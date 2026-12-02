import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125071__k13_aux.Restriction
open Classical
open PEqualNP.CircuitLowerBounds

abbrev Col (T : Type) := T → Bool
def meet {T : Type} (a b : Col T) : Col T := fun t => a t && b t
def join {T : Type} (a b : Col T) : Col T := fun t => a t || b t
def inv {T : Type} (a : Col T) : Col T := fun t => !(a t)

variable {T : Type} [Fintype T]
abbrev Bank (T : Type) := Finset (Col T)
def relates (s : Bank T) (x y : T) : Prop := ∀ w∈s, w x=true → w y=true
def stableOn (s : Bank T) (w : Col T) : Prop := ∀x y, relates s x y → w x=true → w y=true

inductive Builds (A : Bank T) : ℕ → Bank T → Prop where
  | start : Builds A 0 A
  | both {k : ℕ} {S : Bank T} {a b : Col T} (h : Builds A k S) (ha : a∈S) (hb : b∈S)
      (fresh : meet a b∉S) : Builds A k (insert (meet a b) S)
  | either {k : ℕ} {S : Bank T} {a b : Col T} (h : Builds A k S) (ha : a∈S) (hb : b∈S)
      (fresh : join a b∉S) : Builds A k (insert (join a b) S)
  | invert {k : ℕ} {S : Bank T} {a : Col T} (h : Builds A k S) (ha : a∈S)
      (fresh : inv a∉S) : Builds A (k+1) (insert (inv a) S)

def readCol (ws : List (Col T)) (i : ℕ) : Col T := ws.getD i (fun _ => false)
def evalGate (ws : List (Col T)) (g : Gate) : Col T :=
  fun t => g.op.eval (g.inputs.map (fun i => readCol ws i t))
def pushCol (ws : List (Col T)) (g : Gate) := ws++[evalGate ws g]
def atRow (ws : List (Col T)) (t : T) : List Bool := ws.map (fun w => w t)
def pushBool (vs : List Bool) (g : Gate) := vs++[g.op.eval (g.inputs.map fun i => vs.getD i false)]
def legal (g : Gate) : Prop := (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length≤2
def cost (g : Gate) : ℕ := match g.op with | .not => 1 | _ => 0
def tally (gs : List Gate) : ℕ := (gs.map cost).sum
def back (n : ℕ) (gs : List Gate) : Prop :=
  ∀ i, ∀h:i<gs.length, ∀j∈gs[i].inputs,j<n+i

theorem index_witness (ws : List (Col T)) {a : Col T} (mem : a∈ws) :
    ∃i<ws.length,readCol ws i=a := by
  obtain ⟨i,hi,eq⟩:=List.getElem_of_mem mem
  exact ⟨i,hi,by rwa [readCol,List.getD_eq_getElem _ _ hi]⟩

theorem back_append (n : ℕ) (gs : List Gate) (g : Gate) (prev : back n gs)
    (ok : ∀i∈g.inputs,i<n+gs.length) : back n (gs++[g]) := by
  intro i hi j hj
  by_cases lt : i<gs.length
  · rw [List.getElem_append_left lt] at hj
    exact prev i lt j hj
  · have bound : i < gs.length+1 := by simpa using hi
    have e : i=gs.length := by omega
    subst i
    apply ok j
    simpa using hj

theorem run_length (gs : List Gate) (ws : List (Col T)) : (gs.foldl pushCol ws).length=ws.length+gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons,ih,List.length_cons,pushCol,List.length_append,List.length_singleton,List.length_nil];omega

theorem run_semantics (gs : List Gate) (ws : List (Col T)) (t : T) :
    atRow (gs.foldl pushCol ws) t=gs.foldl pushBool (atRow ws t) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons,ih]
    congr 1
    have rd (i : ℕ) : readCol ws i t = (atRow ws t).getD i false :=
      (List.getD_map ws (fun _ => false) (n:=i) (fun w : Col T => w t)).symm
    simp only [atRow,pushCol,List.map_append,List.map_cons,List.map_nil,evalGate,pushBool]
    congr 2
    exact congrArg g.op.eval (List.map_congr_left fun i _ => rd i)

def Compiled (ins : List (Col T)) (k : ℕ) (S : Bank T) : Prop :=
  ∃gs : List Gate, (∀g∈gs,legal g) ∧ back ins.length gs ∧ tally gs=k ∧
    ins.toFinset.card+gs.length=S.card ∧ (gs.foldl pushCol ins).toFinset=S

theorem add_gate (ins : List (Col T)) (S : Bank T) (a : Col T) (k d : ℕ)
    (old : Compiled ins k S) (fresh : a∉S)
    (make : ∀ws : List (Col T), ws.toFinset=S → ∃g : Gate,
      legal g ∧ (∀i∈g.inputs,i<ws.length) ∧ cost g=d ∧ evalGate ws g=a) :
    Compiled ins (k+d) (insert a S) := by
  obtain ⟨gs,leg,backG,used,size,mem⟩:=old
  obtain ⟨g,lg,indices,how,val⟩:=make _ mem
  refine ⟨gs++[g],?_,back_append _ _ g backG (fun i hi => by simpa only [run_length] using indices i hi),?_,?_,?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with z|z
    · exact leg v z
    · exact List.mem_singleton.mp z ▸ lg
  · simpa [tally,how] using congrArg (fun n => n+d) used
  · rw [Finset.card_insert_of_notMem fresh]
    simp;omega
  · simp [List.foldl_append,pushCol,val,mem]

theorem compile {ins : List (Col T)} {S : Bank T} {k : ℕ} (h : Builds ins.toFinset k S) : Compiled ins k S := by
  induction h with
  | start =>
    exact ⟨[],by simp,by simp [back],rfl,by simp,rfl⟩
  | @both k S a b _ ha hb fresh ih =>
    apply add_gate ins S (meet a b) k 0 ih fresh
    intro ws eq
    obtain ⟨i,hi,ai⟩:=index_witness ws (List.mem_toFinset.mp (eq ▸ ha))
    obtain ⟨j,hj,bj⟩:=index_witness ws (List.mem_toFinset.mp (eq ▸ hb))
    exact ⟨⟨.and,[i,j]⟩,by simp [legal],by simpa using And.intro hi hj,rfl,
      by funext t;simp [evalGate,GateOp.eval,ai,bj,meet]⟩
  | @either k S a b _ ha hb fresh ih =>
    apply add_gate ins S (join a b) k 0 ih fresh
    intro ws eq
    obtain ⟨i,hi,ai⟩:=index_witness ws (List.mem_toFinset.mp (eq ▸ ha))
    obtain ⟨j,hj,bj⟩:=index_witness ws (List.mem_toFinset.mp (eq ▸ hb))
    exact ⟨⟨.or,[i,j]⟩,by simp [legal],by simpa using And.intro hi hj,rfl,
      by funext t;simp [evalGate,GateOp.eval,ai,bj,join]⟩
  | @invert k S a _ ha fresh ih =>
    apply add_gate ins S (inv a) k 1 ih fresh
    intro ws eq
    obtain ⟨i,hi,ai⟩:=index_witness ws (List.mem_toFinset.mp (eq ▸ ha))
    exact ⟨⟨.not,[i]⟩,by simp [legal],by simpa using hi,rfl,
      by funext t;simp [evalGate,GateOp.eval,ai,inv]⟩

theorem tally_eq (D : Circuit) : tally D.gates=PEqualNP.NotBracket.notCount D := by
  unfold tally PEqualNP.NotBracket.notCount
  induction D.gates with
  | nil => rfl
  | cons g gs ih => cases e:g.op <;> simp [cost,ih,e] <;> omega

def Displays (ins : List (Col T)) (D : Circuit) (S : Bank T) : Prop :=
  ∀w∈S, ∃i : Fin (ins.length+D.size), ∀t : T, (D.wires (atRow ins t)).getD i.val false=w t

theorem display_iff (ins : List (Col T)) (D : Circuit) (S : Bank T) :
    Displays ins D S ↔ S⊆(D.gates.foldl pushCol ins).toFinset := by
  let ws:=D.gates.foldl pushCol ins
  have len : ws.length=ins.length+D.size := run_length _ _
  have atIndex (i : ℕ) (t : T) : readCol ws i t=(D.wires (atRow ins t)).getD i false := by
    have rd := (List.getD_map ws (fun _ => false) (n:=i) (fun w : Col T => w t)).symm
    change readCol ws i t=(atRow ws t).getD i false at rd
    have eq : atRow ws t=D.wires (atRow ins t) := run_semantics _ _ _
    rwa [eq] at rd
  constructor
  · intro shown w hw
    obtain ⟨i,hi⟩:=shown w hw
    have eq : readCol ws i.val=w := funext (fun t => (atIndex _ t).trans (hi t))
    have small : i.val<ws.length := by rw [len];exact i.isLt
    apply List.mem_toFinset.mpr
    rw [←eq,readCol,List.getD_eq_getElem _ _ small]
    exact List.getElem_mem _
  · intro sub w hw
    obtain ⟨i,hi,eq⟩:=index_witness ws (List.mem_toFinset.mp (sub hw))
    refine ⟨⟨i,len ▸ hi⟩,?_⟩
    intro t
    exact (atIndex i t).symm.trans (congrFun eq t)

theorem gates_lower (ins : List (Col T)) (D : Circuit) (S : Bank T) (shown : Displays ins D S) :
    S.card ≤ ins.toFinset.card+D.size := by
  have inc := (display_iff _ _ _).mp shown
  have bound (gs : List Gate) (ws : List (Col T)) :
      (gs.foldl pushCol ws).toFinset.card≤ws.toFinset.card+gs.length := by
    induction gs generalizing ws with
    | nil => simp
    | cons g gs ih =>
      have h:=ih (pushCol ws g)
      have one : (pushCol ws g).toFinset.card≤ws.toFinset.card+1 := by
        change (ws++[evalGate ws g]).toFinset.card≤_
        simp only [List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,
          Finset.union_singleton]
        exact Finset.card_insert_le _ _
      simp only [List.foldl_cons,List.length_cons]
      omega
  exact (Finset.card_le_card inc).trans (bound _ _)

open PEqualNP.CircuitLowerBounds

def argsOf (g : Gate) : List ℕ := match g.op with | .not => g.inputs.take 1 | _ => g.inputs
def fee (g : Gate) : ℕ := match g.op with | .not => 0 | _ => 1
def binaryCount (C : Circuit) : ℕ := (C.gates.map fee).sum

def before (n : ℕ) (g : Gate) (w : Finset ℕ) : Finset ℕ :=
  if n∈w then w.erase n ∪ (argsOf g).toFinset else w
def backwards : ℕ → List Gate → Finset ℕ → Finset ℕ
  | _,[],w => w
  | n,g::gs,w => before n g (backwards (n+1) gs w)
def support (n : ℕ) (C : Circuit) := backwards n C.gates {C.output}

theorem args_count (g : Gate) (h : g.inputs.length≤2) : (argsOf g).length≤fee g+1 := by
  cases op:g.op <;> simp [argsOf,fee,op,h]

theorem before_card (n : ℕ) (g : Gate) (w : Finset ℕ) (h : g.inputs.length≤2) :
    (before n g w).card ≤ w.card+fee g := by
  by_cases hn : n∈w
  · rw [before,ite_eq_left hn]
    have a:=Finset.card_union_le (w.erase n) (argsOf g).toFinset
    rw [Finset.card_erase_of_mem hn] at a
    have b:=(List.toFinset_card_le (argsOf g)).trans (args_count g h)
    have positive:=Finset.card_pos.mpr ⟨n,hn⟩
    omega
  · simp [before,hn]

theorem support_bound (n : ℕ) (C : Circuit) (h : ∀g∈C.gates, g.inputs.length≤2) :
    (support n C).card ≤ binaryCount C+1 := by
  have all (gs : List Gate) (w : Finset ℕ) (k : ℕ) (lg : ∀g∈gs,g.inputs.length≤2) :
      (backwards k gs w).card ≤ w.card+(gs.map fee).sum := by
    induction gs generalizing k with
    | nil => simp [backwards]
    | cons g gs ih =>
      have rem:=ih (k+1) (fun t ht => lg t (by simp [ht]))
      have drop:=before_card k g (backwards (k+1) gs w) (lg g (by simp))
      simp only [backwards,List.map_cons,List.sum_cons]
      omega
  simpa [support,binaryCount,Nat.add_comm] using all C.gates {C.output} n h

theorem fee_tally (C : Circuit) : binaryCount C+PEqualNP.NotBracket.notCount C=C.size := by
  rw [←tally_eq]
  unfold binaryCount tally Circuit.size
  induction C.gates with
  | nil => rfl
  | cons g gs ih => cases hg:g.op <;> simp [fee,cost,hg] <;> omega

theorem snoc_other {α : Type} (l : List α) (x d : α) {j : ℕ} (h : j≠l.length) :
    (l++[x]).getD j d=l.getD j d := by
  by_cases lt : j < l.length
  · exact List.getD_append _ _ _ _ lt
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by omega)]

def Preserves (R : Bool → Bool → Prop) (g : Gate) : Prop :=
  ∀f h : ℕ→Bool, (∀i∈argsOf g,R (f i) (h i)) → R (g.op.eval (g.inputs.map f)) (g.op.eval (g.inputs.map h))

theorem preserves_eq (g : Gate) : Preserves Eq g := by
  intro f h yes
  by_cases hn:g.op=.not
  · cases hi:g.inputs with
    | nil => simp [hi]
    | cons a l =>
      have e:=yes a (by simp [argsOf,hn,hi])
      simp [hn,hi,GateOp.eval,e]
  · have eq : g.inputs.map f=g.inputs.map h := List.map_congr_left (fun i hi => yes i (by
        cases op:g.op <;> simp_all [argsOf]))
    rw [eq]

def rises (x y : Bool) : Prop := x=true → y=true
theorem preserves_rises (g : Gate) (lg : g.op=.and ∨ g.op=.or) : Preserves rises g := by
  intro f h yes hit
  rcases lg with op|op
  · have hg : ∀i∈g.inputs,f i=true := by simpa [op,GateOp.eval] using hit
    simp only [op,GateOp.eval,List.all_map,List.all_eq_true]
    intro i hi
    exact yes i (by simpa [argsOf,op] using hi) (hg i hi)
  · have hg : ∃i∈g.inputs,f i=true := by simpa [op,GateOp.eval] using hit
    obtain ⟨i,hi,ok⟩:=hg
    simp only [op,GateOp.eval,List.any_map,List.any_eq_true]
    exact ⟨i,hi,yes i (by simpa [argsOf,op] using hi) ok⟩

theorem step_compare (R : Bool→Bool→Prop) (g : Gate) (w : Finset ℕ) (u v : List Bool)
    (same : u.length=v.length) (rule : Preserves R g)
    (rel : ∀i∈before u.length g w,R (u.getD i false) (v.getD i false)) :
    ∀i∈w,R ((pushBool u g).getD i false) ((pushBool v g).getD i false) := by
  intro i hi
  by_cases isNew:i=u.length
  · subst i
    have hv : v.length∈w := same ▸ hi
    have a : (pushBool u g).getD u.length false=g.op.eval (g.inputs.map fun i => u.getD i false) := by simp [pushBool]
    have b : (pushBool v g).getD u.length false=g.op.eval (g.inputs.map fun i => v.getD i false) := by rw [same];simp [pushBool]
    rw [a,b]
    apply rule
    intro j hj
    exact rel j (by simp only [before,ite_eq_left hi];exact Finset.mem_union_right _ (List.mem_toFinset.mpr hj))
  · have ne : i≠v.length := fun e => isNew (e.trans same.symm)
    change R ((_++[_]).getD i false) ((_++[_]).getD i false)
    rw [snoc_other _ _ _ isNew,snoc_other _ _ _ ne]
    apply rel
    by_cases hit:u.length∈w
    · exact (by rw [before,ite_eq_left hit];exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨isNew,hi⟩))
    · simpa [before,hit] using hi

theorem cone_compare (R : Bool→Bool→Prop) (gs : List Gate) (w : Finset ℕ) (u v : List Bool)
    (sz : u.length=v.length) (rules : ∀g∈gs,Preserves R g)
    (rel : ∀i∈backwards u.length gs w,R (u.getD i false) (v.getD i false)) :
    ∀i∈w,R ((gs.foldl pushBool u).getD i false) ((gs.foldl pushBool v).getD i false) := by
  induction gs generalizing u v with
  | nil => exact rel
  | cons g gs ih =>
    have next : (pushBool u g).length=u.length+1 := by simp [pushBool]
    apply ih (pushBool u g) (pushBool v g) (by simp [pushBool,sz]) (fun t ht => rules t (by simp [ht]))
    rw [next]
    exact step_compare R g _ u v sz (rules g (by simp)) rel

theorem eval_compare (R : Bool→Bool→Prop) (C : Circuit) (n : ℕ) (u v : List Bool)
    (hu : u.length=n) (hv : v.length=n) (rules : ∀g∈C.gates,Preserves R g)
    (rel : ∀i∈support n C,R (u.getD i false) (v.getD i false)) : R (C.eval u) (C.eval v) := by
  exact cone_compare R C.gates {C.output} u v (hu.trans hv.symm) rules (hu.symm ▸ rel) _ (by simp)

open PEqualNP.MetaComplexity PEqualNP.Represents
theorem lit_length {n m : ℕ} (i : Fin n) (j : Fin m) : (oneEach i j).length=n+m := by simp [oneEach]

theorem lit_bit {n m : ℕ} (i : Fin n) (j : Fin m) (k : ℕ) :
    (oneEach i j).getD k false=true ↔ k=i.val ∨ k=n+j.val := by
  by_cases lt : k < n
  · have eq : (oneEach i j).getD k false=decide (k=i.val) := by
      unfold oneEach
      rw [List.getD_append _ _ _ _ (by simpa using lt),List.getD_eq_getElem _ _ (by simpa using lt)]
      simp [Fin.ext_iff]
    rw [eq,decide_eq_true_eq]
    omega
  · unfold oneEach
    rw [List.getD_append_right _ _ _ _ (by simp;omega)]
    simp only [List.length_ofFn]
    by_cases valid : k-n<m
    · rw [List.getD_eq_getElem _ _ (by simpa using valid)]
      simp only [List.getElem_ofFn,Fin.ext_iff,decide_eq_true_eq]
      have hi:=i.isLt
      omega
    · rw [List.getD_eq_default _ _ (by simp;omega)]
      have hi:=i.isLt
      have hj:=j.isLt
      simp;omega

def act {T : Type} (isOr : Bool) (a b : Col T) : Col T := if isOr then join a b else meet a b
def flipCol {T : Type} (f : Bool) (a : Col T) : Col T := if f then inv a else a
def Stage (A : Bank T) (b t : ℕ) (S : Bank T) : Prop :=
  ∃j≤t, Builds A j S ∧ S.card≤A.card+b+j

theorem initial_stage (A : Bank T) : Stage A 0 0 A := ⟨0,le_rfl,.start,by simp⟩
theorem widen {A S : Bank T} {b t c k : ℕ} (st : Stage A b t S) (bb : b≤c) (tt : t≤k) : Stage A c k S := by
  obtain ⟨j,hj,build,sz⟩:=st
  exact ⟨j,hj.trans tt,build,by omega⟩

theorem add_op {A S : Bank T} {b t : ℕ} (run : Stage A b t S) (isOr : Bool) (x y : Col T)
    (hx : x∈S) (hy : y∈S) :
    ∃U : Bank T, Stage A (b+1) t U ∧ S⊆U ∧ act isOr x y∈U := by
  classical
  let w:=act isOr x y
  refine ⟨insert w S,?_,Finset.subset_insert _ _,Finset.mem_insert_self _ _⟩
  obtain ⟨j,hj,prev,sz⟩:=run
  refine ⟨j,hj,?_,?_⟩
  · by_cases has:w∈S
    · rwa [Finset.insert_eq_of_mem has]
    · cases isOr with
      | false => exact .both prev hx hy has
      | true => exact .either prev hx hy has
  · have le:=Finset.card_insert_le w S
    omega

theorem add_inv {A S : Bank T} {b t : ℕ} (run : Stage A b t S) (x : Col T) (hx : x∈S) :
    ∃U : Bank T, Stage A b (t+1) U ∧ S⊆U ∧ inv x∈U := by
  classical
  refine ⟨insert (inv x) S,?_,Finset.subset_insert _ _,Finset.mem_insert_self _ _⟩
  by_cases has:inv x∈S
  · rw [Finset.insert_eq_of_mem has]
    exact widen run le_rfl (by omega)
  · obtain ⟨j,hj,prev,sz⟩:=run
    refine ⟨j+1,by omega,.invert prev hx has,?_⟩
    rw [Finset.card_insert_of_notMem has]
    omega

def disjoin (l : List (Col T)) : Col T := fun x => l.any (fun u => u x)
theorem join_list {A S : Bank T} {b t : ℕ} (run : Stage A b t S) (l : List (Col T))
    (nonempty : l≠[]) (allIn : ∀a∈l,a∈S) :
    ∃U : Bank T, Stage A (b+(l.length-1)) t U ∧ S⊆U ∧ disjoin l∈U := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    have hx:=allIn x (by simp)
    by_cases empty:l=[]
    · subst l
      have eq : disjoin [x]=x := by funext i;simp [disjoin]
      exact ⟨S,by simpa using run,fun _ h => h,eq.symm ▸ hx⟩
    · obtain ⟨V,st,add,vy⟩:=ih empty (fun u hu => allIn u (by simp [hu]))
      obtain ⟨U,ok,more,final⟩:=add_op st true x (disjoin l) (add hx) vy
      have eq : disjoin (x::l)=act true x (disjoin l) := by funext i;simp [disjoin,act,join]
      have pos : 0 < l.length := List.length_pos_iff.mpr empty
      exact ⟨U,by simpa only [List.length_cons,Nat.add_one_sub_one,
        show b+(l.length-1)+1=b+l.length from by omega] using ok,add.trans more,eq.symm ▸ final⟩

abbrev Cells (n m : ℕ) := Fin n × Fin m
def rowCol {n m : ℕ} (i : Fin n) : Col (Cells n m) := fun z => decide (i=z.1)
def colCol {n m : ℕ} (j : Fin m) : Col (Cells n m) := fun z => decide (j=z.2)
def matrixInputs (n m : ℕ) : List (Col (Cells n m)) := List.ofFn (@rowCol n m) ++ List.ofFn (@colCol n m)
def rowGroup {n : ℕ} (m : ℕ) (X : Finset (Fin n)) : Col (Cells n m) := fun p => decide (p.1∈X)
def colGroup (n : ℕ) {m : ℕ} (Y : Finset (Fin m)) : Col (Cells n m) := fun p => decide (p.2∈Y)

theorem matrix_row {n m : ℕ} (i : Fin n) (j : Fin m) : atRow (matrixInputs n m) (i,j)=oneEach i j := by
  simp [matrixInputs,rowCol,colCol,atRow,oneEach,List.map_ofFn,Function.comp_def]
theorem row_mem {n m : ℕ} (i : Fin n) : rowCol i∈(matrixInputs n m).toFinset :=
  List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
theorem col_mem {n m : ℕ} (j : Fin m) : colCol j∈(matrixInputs n m).toFinset :=
  List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))

theorem make_group {α : Type} [Fintype α] [DecidableEq α] {A S : Bank T} {b t : ℕ} (run : Stage A b t S)
    (proj : T→α) (X : Finset α) (hn : X.Nonempty)
    (raw : ∀i∈X,(fun r => decide (i=proj r))∈S) :
    ∃U : Bank T, Stage A (b+(X.card-1)) t U ∧ S⊆U ∧ (fun r => decide (proj r∈X))∈U := by
  classical
  let l:=X.toList.map (fun i => fun r : T => decide (i=proj r))
  have nonempty : l≠[] := by
    have lsz : l.length=X.card := by simp [l]
    have pos:=Finset.card_pos.mpr hn
    intro e
    simp [e] at lsz
    omega
  obtain ⟨U,ok,inc,hit⟩:=join_list run l nonempty (by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    exact raw i (Finset.mem_toList.mp hi))
  have eq : disjoin l=(fun r => decide (proj r∈X)) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp [disjoin,l]
  exact ⟨U,by simpa [l] using ok,inc,eq ▸ hit⟩

theorem count_parts {n m : ℕ} (S : Finset ℕ) (X : Finset (Fin n)) (Y : Finset (Fin m))
    (L : ∀i∈X,i.val∈S) (R : ∀j∈Y,n+j.val∈S) : X.card+Y.card≤S.card := by
  classical
  let left:=X.image (fun i => i.val)
  let right:=Y.image (fun j => n+j.val)
  have dis : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro v u w
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp u
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp w
    change i.val=v at hi
    change n+j.val=v at hj
    have own:=i.isLt
    omega
  have includes : left∪right⊆S := by
    intro x h
    rcases Finset.mem_union.mp h with l|r
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp l
      exact L i hi
    · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp r
      exact R j hj
  have cl : left.card=X.card := Finset.card_image_of_injective _ Fin.val_injective
  have cr : right.card=Y.card := Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Nat.add_left_cancel h))
  have count:=Finset.card_le_card includes
  rwa [Finset.card_union_of_disjoint dis,cl,cr] at count

def Fixed {Q : Type} (f : Col Q) : Prop := ∃b:Bool,∀x,f x=b
noncomputable def wt {Q : Type} (f : Col Q) : ℕ := if Fixed f then 1 else 0

theorem fixed_const {Q : Type} (b : Bool) : Fixed (fun _ : Q => b) := ⟨b,fun _ => rfl⟩
theorem fixed_inv {Q : Type} (f : Col Q) : Fixed (inv f) ↔ Fixed f := by
  constructor <;> rintro ⟨b,h⟩
  · refine ⟨!b,?_⟩
    intro x
    have eq:=h x
    change (!(f x))=b at eq
    cases b <;> cases hv:f x <;> simp_all
  · exact ⟨!b,fun x => by simp [inv,h x]⟩
theorem fixed_act {Q : Type} (op : Bool) {f g : Col Q} (a:Fixed f) (b:Fixed g) : Fixed (act op f g) := by
  obtain ⟨u,hu⟩:=a
  obtain ⟨v,hv⟩:=b
  exact ⟨if op then u || v else u && v,fun x => by cases op <;> simp [act,join,meet,hu x,hv x]⟩

noncomputable def pairCharge {Q : Type} (f g : Col Q) : ℕ := if Fixed f ∨ Fixed g then 0 else 1
noncomputable def charged (ws : List (Col T)) (g : Gate) : ℕ :=
  match g.op,g.inputs with
  | .and,[i,j] | .or,[i,j] => pairCharge (readCol ws i) (readCol ws j)
  | _,_ => 0
noncomputable def pay : List Gate → List (Col T) → ℕ
  | [],_ => 0
  | g::gs,ws => charged ws g+pay gs (pushCol ws g)
noncomputable def constWires (ws : List (Col T)) (S : Finset ℕ) := S.filter (fun i => Fixed (readCol ws i))
noncomputable def mass (ws : List (Col T)) (S : Finset ℕ) := (constWires ws S).card

theorem mass_union (ws : List (Col T)) (U V : Finset ℕ) : mass ws (U∪V)≤mass ws U+mass ws V := by
  simp only [mass,constWires,Finset.filter_union]
  exact Finset.card_union_le _ _
theorem mass_single (ws : List (Col T)) (i : ℕ) : mass ws {i}=wt (readCol ws i) := by
  by_cases h:Fixed (readCol ws i) <;> simp [mass,constWires,Finset.filter_singleton,wt,h]
theorem mass_two (ws : List (Col T)) (i j : ℕ) : mass ws {i,j}≤wt (readCol ws i)+wt (readCol ws j) := by
  simpa only [Finset.singleton_union,mass_single] using mass_union ws {i} {j}

theorem gate_shapes (g : Gate) (lg : legal g) :
    g.inputs=[] ∨ (∃i,g.inputs=[i]) ∨ ∃i j,g.inputs=[i,j] := by
  obtain ⟨_,size⟩:=lg
  cases e:g.inputs with
  | nil => simp
  | cons i l => cases l with
    | nil => simp
    | cons j rest => cases rest with
      | nil => simp
      | cons k rest => simp [e] at size

theorem pair_bound (op : Bool) (a b : Col T) :
    wt a+wt b+pairCharge a b≤wt (act op a b)+1 := by
  by_cases ha:Fixed a <;> by_cases hb:Fixed b
  · simp [wt,pairCharge,ha,hb,fixed_act op ha hb]
  all_goals simp [wt,pairCharge,ha,hb]

theorem eval_empty (ws : List (Col T)) (op : GateOp) :
    evalGate ws ⟨op,[]⟩=(fun _ => op.eval []) := rfl
theorem eval_single (ws : List (Col T)) (op : GateOp) (i : ℕ) (h : op=.and ∨ op=.or) :
    evalGate ws ⟨op,[i]⟩=readCol ws i := by
  rcases h with rfl|rfl <;> funext t <;> simp [evalGate,GateOp.eval]
theorem eval_pair_and (ws : List (Col T)) (i j : ℕ) :
    evalGate ws ⟨.and,[i,j]⟩=act false (readCol ws i) (readCol ws j) := by
  funext t;simp [evalGate,GateOp.eval,act,meet]
theorem eval_pair_or (ws : List (Col T)) (i j : ℕ) :
    evalGate ws ⟨.or,[i,j]⟩=act true (readCol ws i) (readCol ws j) := by
  funext t;simp [evalGate,GateOp.eval,act,join]
theorem eval_not (ws : List (Col T)) (i : ℕ) (l : List ℕ) :
    evalGate ws ⟨.not,i::l⟩=inv (readCol ws i) := by funext t;simp [evalGate,GateOp.eval,inv]

theorem local_inequality (ws : List (Col T)) (g : Gate) (lg : legal g) :
    mass ws (argsOf g).toFinset+charged ws g≤wt (evalGate ws g)+fee g := by
  have shapes:=gate_shapes g lg
  obtain ⟨op,l⟩:=g
  obtain ⟨ops,sz⟩:=lg
  change op=.and ∨ op=.or ∨ op=.not at ops
  change l=[] ∨ (∃i,l=[i]) ∨ ∃i j,l=[i,j] at shapes
  rcases ops with rfl|rfl|rfl <;> rcases shapes with rfl|⟨i,rfl⟩|⟨i,j,rfl⟩
  · simp [mass,constWires,argsOf,charged,fee]
  · rw [eval_single _ _ _ (.inl rfl)];simp [argsOf,charged,mass_single,fee]
  · rw [eval_pair_and]
    have bound:=pair_bound false (readCol ws i) (readCol ws j)
    have add:=mass_two ws i j
    simp only [argsOf,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,charged,fee]
    omega
  · simp [mass,constWires,argsOf,charged,fee]
  · rw [eval_single _ _ _ (.inr rfl)];simp [argsOf,charged,mass_single,fee]
  · rw [eval_pair_or]
    have bound:=pair_bound true (readCol ws i) (readCol ws j)
    have add:=mass_two ws i j
    simp only [argsOf,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,charged,fee]
    omega
  · simp [mass,constWires,argsOf,charged,fee]
  · simp [argsOf,charged,fee,mass_single,eval_not,wt,fixed_inv]
  · simp [argsOf,charged,fee,mass_single,eval_not,wt,fixed_inv]

theorem charged_le (ws : List (Col T)) (g : Gate) : charged ws g≤fee g := by
  obtain ⟨op,l⟩:=g
  cases op <;> cases l with
  | nil => simp [charged,fee]
  | cons i tail => cases tail with
    | nil => simp [charged,fee]
    | cons j tail => cases tail <;> simp [charged,fee,pairCharge] <;> split <;> omega

theorem mass_unchanged (ws : List (Col T)) (g : Gate) (S : Finset ℕ) (absent : ws.length∉S) :
    mass (pushCol ws g) S=mass ws S := by
  apply congrArg Finset.card
  ext i
  simp only [constWires,Finset.mem_filter]
  by_cases hi:i∈S
  · have ne:i≠ws.length:=fun e=>absent (e ▸ hi)
    simp only [readCol,pushCol,snoc_other _ _ _ ne]
  · simp [hi]

theorem mass_at (ws : List (Col T)) (g : Gate) (S : Finset ℕ) (has : ws.length∈S) :
    mass (pushCol ws g) S=mass ws (S.erase ws.length)+wt (evalGate ws g) := by
  have old:=mass_unchanged ws g (S.erase ws.length) (Finset.notMem_erase _ _)
  have eq : readCol (pushCol ws g) ws.length=evalGate ws g := by simp [readCol,pushCol]
  conv_lhs => rw [←Finset.insert_erase has]
  simp only [mass,constWires,Finset.filter_insert,eq] at *
  by_cases h:Fixed (evalGate ws g)
  · rw [ite_eq_left h,Finset.card_insert_of_notMem (fun hi => (Finset.notMem_erase _ _) (Finset.mem_filter.mp hi).1)]
    simp [old,wt,h]
  · simp [old,wt,h]

theorem mass_advance (ws : List (Col T)) (g : Gate) (S : Finset ℕ) (law : legal g) :
    mass ws (before ws.length g S)+charged ws g ≤ mass (pushCol ws g) S+fee g := by
  by_cases has:ws.length∈S
  · rw [before,ite_eq_left has,mass_at _ _ _ has]
    have h1:=mass_union ws (S.erase ws.length) (argsOf g).toFinset
    have h2:=local_inequality ws g law
    omega
  · rw [before,ite_eq_right has,mass_unchanged _ _ _ has]
    have le:=charged_le ws g
    omega

theorem contraction_count (gs : List Gate) (ws : List (Col T)) (S : Finset ℕ) (law : ∀g∈gs,legal g) :
    mass ws (backwards ws.length gs S)+pay gs ws ≤ mass (gs.foldl pushCol ws) S+(gs.map fee).sum := by
  induction gs generalizing ws with
  | nil => simp [backwards,pay]
  | cons g gs ih =>
    have len : (pushCol ws g).length=ws.length+1 := by simp [pushCol]
    have tail:=ih (pushCol ws g) (fun v hv => law v (by simp [hv]))
    rw [len] at tail
    have head:=mass_advance ws g (backwards (ws.length+1) gs S) (law g (by simp))
    simp only [backwards,pay,List.foldl_cons,List.map_cons,List.sum_cons]
    omega

theorem total_pay (gs : List Gate) (ws : List (Col T)) : pay gs ws≤(gs.map fee).sum := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [pay,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (charged_le _ _) (ih _)

def Supplied {Q : Type} (S : Bank Q) (w : Col Q) := Fixed w ∨ w∈S
theorem supply_mono {A B : Bank T} {w : Col T} (inc:A⊆B) (h:Supplied A w) : Supplied B w :=
  h.imp id (fun u => inc u)
theorem supplied_read (ws : List (Col T)) (S : Bank T) (inc : ∀w∈ws,Supplied S w) (i : ℕ) :
    Supplied S (readCol ws i) := by
  by_cases h:i < ws.length
  · rw [readCol,List.getD_eq_getElem _ _ h]
    exact inc _ (List.getElem_mem _)
  · rw [readCol,List.getD_eq_default _ _ (by omega)]
    exact .inl (fixed_const _)

theorem act_constant_left {Q : Type} (op : Bool) (f g : Col Q) (h:Fixed f) :
    Fixed (act op f g) ∨ act op f g=g := by
  obtain ⟨v,values⟩:=h
  cases op <;> cases v
  · exact .inl ⟨false,fun x => by simp [act,meet,values x]⟩
  · exact .inr (funext (fun x => by simp [act,meet,values x]))
  · exact .inr (funext (fun x => by simp [act,join,values x]))
  · exact .inl ⟨true,fun x => by simp [act,join,values x]⟩

theorem act_commutes {Q : Type} (op : Bool) (f g : Col Q) : act op f g=act op g f := by
  funext x
  cases op <;> simp [act,meet,join,Bool.and_comm,Bool.or_comm]

theorem simulate_pair {A S : Bank T} {b t : ℕ} (st : Stage A b t S) (op : Bool) (x y : Col T)
    (hx : Supplied S x) (hy : Supplied S y) :
    ∃U : Bank T, Stage A (b+pairCharge x y) t U ∧ S⊆U ∧ Supplied U (act op x y) := by
  by_cases cx:Fixed x
  · rw [pairCharge,ite_eq_left (Or.inl cx)]
    refine ⟨S,st,fun _ h => h,?_⟩
    rcases act_constant_left op x y cx with fixed|eq
    · exact .inl fixed
    · rwa [eq]
  by_cases cy:Fixed y
  · rw [pairCharge,ite_eq_left (Or.inr cy)]
    refine ⟨S,st,fun _ h => h,?_⟩
    rw [act_commutes]
    rcases act_constant_left op y x cy with fixed|eq
    · exact .inl fixed
    · rwa [eq]
  · obtain ⟨U,ex,inc,hit⟩:=add_op st op x y (hx.resolve_left cx) (hy.resolve_left cy)
    exact ⟨U,by simpa [pairCharge,cx,cy] using ex,inc,.inr hit⟩

theorem simulate_inverse {A S : Bank T} {b t : ℕ} (st : Stage A b t S) (x : Col T) (hx : Supplied S x) :
    ∃U : Bank T, Stage A b (t+1) U ∧ S⊆U ∧ Supplied U (inv x) := by
  rcases hx with h|h
  · exact ⟨S,widen st le_rfl (by omega),fun _ hx=>hx,.inl ((fixed_inv x).mpr h)⟩
  · obtain ⟨U,ex,inc,hit⟩:=add_inv st x h
    exact ⟨U,ex,inc,.inr hit⟩

theorem simulate_gate {A S : Bank T} {b t : ℕ} (st : Stage A b t S) (ws : List (Col T)) (g : Gate)
    (law : legal g) (supply : ∀w∈ws,Supplied S w) :
    ∃U : Bank T, Stage A (b+charged ws g) (t+cost g) U ∧ S⊆U ∧ Supplied U (evalGate ws g) := by
  have form:=gate_shapes g law
  obtain ⟨op,l⟩:=g
  obtain ⟨ops,_⟩:=law
  change op=.and ∨ op=.or ∨ op=.not at ops
  change l=[] ∨ (∃i,l=[i]) ∨ ∃i j,l=[i,j] at form
  have old (i : ℕ) := supplied_read ws S supply i
  rcases ops with rfl|rfl|rfl <;> rcases form with rfl|⟨i,rfl⟩|⟨i,j,rfl⟩
  · exact ⟨S,st,fun _ h=>h,.inl (fixed_const _)⟩
  · rw [eval_single _ _ _ (.inl rfl)]
    exact ⟨S,st,fun _ h=>h,old i⟩
  · rw [eval_pair_and]
    exact simulate_pair st false _ _ (old i) (old j)
  · exact ⟨S,st,fun _ h=>h,.inl (fixed_const _)⟩
  · rw [eval_single _ _ _ (.inr rfl)]
    exact ⟨S,st,fun _ h=>h,old i⟩
  · rw [eval_pair_or]
    exact simulate_pair st true _ _ (old i) (old j)
  · exact ⟨S,widen st le_rfl (by change t≤t+1;omega),fun _ h=>h,.inl (fixed_const _)⟩
  · rw [eval_not]
    exact simulate_inverse st _ (old i)
  · rw [eval_not]
    exact simulate_inverse st _ (old i)

theorem simulate {A S : Bank T} (gs : List Gate) (ws : List (Col T)) {b t : ℕ} (st : Stage A b t S)
    (lg : ∀g∈gs,legal g) (sup : ∀w∈ws,Supplied S w) :
    ∃U : Bank T, Stage A (b+pay gs ws) (t+tally gs) U ∧
      ∀v∈gs.foldl pushCol ws,Supplied U v := by
  induction gs generalizing ws b t S with
  | nil => exact ⟨S,st,sup⟩
  | cons g gs ih =>
    obtain ⟨V,next,inc,out⟩:=simulate_gate st ws g (lg g (by simp)) sup
    have good : ∀w∈pushCol ws g,Supplied V w := by
      intro w hw
      rcases List.mem_append.mp hw with pre|last
      · exact supply_mono inc (sup w pre)
      · rwa [List.mem_singleton.mp last]
    obtain ⟨U,run,covers⟩:=ih (pushCol ws g) next (fun u hu => lg u (by simp [hu])) good
    refine ⟨U,?_,covers⟩
    simpa only [pay,tally,List.map_cons,List.sum_cons,Nat.add_assoc] using run

def Computes (ins : List (Col T)) (w : Col T) (C : Circuit) : Prop :=
  ∀s : T,C.eval (atRow ins s)=w s

theorem runs_as (ws : List (Col T)) (C : Circuit) (w : Col T) :
    Computes ws w C ↔ readCol (C.gates.foldl pushCol ws) C.output=w := by
  have get (x : T) : readCol (C.gates.foldl pushCol ws) C.output x=C.eval (atRow ws x) := by
    have rd:=(List.getD_map (C.gates.foldl pushCol ws) (fun _ => false) (n:=C.output) (fun v : Col T=>v x)).symm
    change readCol (C.gates.foldl pushCol ws) C.output x=(atRow (C.gates.foldl pushCol ws) x).getD C.output false at rd
    rw [run_semantics] at rd
    exact rd
  exact ⟨fun done => funext (fun x => (get x).trans (done x)),fun eq x=> (get x).symm.trans (congrFun eq x)⟩

theorem compiles_stage (ins : List (Col T)) {S : Bank T} {b k : ℕ} (st : Stage ins.toFinset b k S) (w : Col T) (hw:w∈S) :
    ∃C : Circuit,FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack ins.length C ∧ binaryCount C≤b ∧ PEqualNP.NotBracket.notCount C≤k ∧ Computes ins w C := by
  obtain ⟨j,jk,trace,sz⟩:=st
  obtain ⟨gs,lg,ordered,tallyG,len,mem⟩:=compile trace
  obtain ⟨i,_,wire⟩:=index_witness (gs.foldl pushCol ins) (List.mem_toFinset.mp (mem ▸ hw))
  let C : Circuit:=⟨gs,i⟩
  have ft:=fee_tally C
  change binaryCount C+PEqualNP.NotBracket.notCount C=gs.length at ft
  have nc:tally gs=PEqualNP.NotBracket.notCount C:=tally_eq C
  have earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack ins.length C := by
    intro j hj v hv
    apply ordered j hj v
    change v∈(gs.getD j ⟨GateOp.or,[]⟩).inputs at hv
    rwa [List.getD_eq_getElem _ _ hj] at hv
  refine ⟨C,?_,earlier,by omega,by omega,(runs_as _ _ _).mpr wire⟩
  intro g hg
  obtain ⟨ops,size⟩:=lg g hg
  exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ops,size⟩

theorem simulate_output (roots ws : List (Col T)) (C : Circuit) (goal : Col T) {S : Bank T} {b t : ℕ}
    (st : Stage roots.toFinset b t S) (fan : FanInTwo C) (e : Computes ws goal C) (nc : ¬Fixed goal)
    (raw : ∀x∈ws,Supplied S x) :
    ∃D : Circuit,FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack roots.length D ∧ binaryCount D≤b+pay C.gates ws ∧
      PEqualNP.NotBracket.notCount D≤t+PEqualNP.NotBracket.notCount C ∧ Computes roots goal D := by
  have ok:∀g∈C.gates,legal g := by
    intro g hg
    obtain ⟨ops,ar⟩:=fan g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ops,ar⟩
  obtain ⟨U,run,all⟩:=simulate C.gates ws st ok raw
  have out:=supplied_read _ U all C.output
  rw [(runs_as _ _ _).mp e] at out
  obtain ⟨D,lg,db,bb,nn,cc⟩:=compiles_stage roots run goal (out.resolve_left nc)
  exact ⟨D,lg,db,bb,(tally_eq C) ▸ nn,cc⟩

theorem contract_output (roots ws : List (Col T)) (C : Circuit) (goal : Col T)
    (fan : FanInTwo C) (e : Computes ws goal C) (nc : ¬Fixed goal)
    (pool : ∀x∈ws,Supplied roots.toFinset x) :
    ∃D : Circuit,FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack roots.length D ∧ binaryCount D+mass ws (support ws.length C)≤binaryCount C ∧
      PEqualNP.NotBracket.notCount D≤PEqualNP.NotBracket.notCount C ∧ Computes roots goal D := by
  obtain ⟨D,lg,ordered,b,notB,cc⟩:=simulate_output roots ws C goal (initial_stage _) fan e nc pool
  have bounds:=contraction_count C.gates ws {C.output} (by
    intro g hg
    obtain ⟨ops,sz⟩:=fan g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ops,sz⟩)
  rw [mass_single,(runs_as _ _ _).mp e] at bounds
  simp only [wt,ite_eq_right nc,Nat.zero_add] at bounds
  change mass ws (support ws.length C)+pay C.gates ws≤binaryCount C at bounds
  exact ⟨D,lg,ordered,by omega,by simpa using notB,cc⟩

end PEqualNP.Outside.V_meta_125071__k13_aux.Restriction

namespace PEqualNP.Outside.V_meta_125071__k13_aux.Arithmetic

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)
end Live

abbrev W := BitVec 62
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def goal : W := (-1 : BitVec 31) ++ (0 : BitVec 31)
abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 62 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 62)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

def bit (k : Fin 62) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 62) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 62) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (BitVec.ofNat 62 0)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

section Fast

def nP : ℕ := 31
def fullM : ℕ := 2 ^ nP - 1
def hiM : ℕ := Nat.shiftLeft (2 ^ nP - 1) nP
def allM : ℕ := 2 ^ (nP + nP) - 1
def sp (x : ℕ) : ℕ := Nat.xor (Nat.shiftRight x nP) x
noncomputable def cutN (l : List ℕ) : ℕ := List.rec 0 (fun w _ ih => Nat.lor (Nat.xor (Nat.shiftRight w nP) w) ih) l
noncomputable def memN (z : ℕ) (l : List ℕ) : Bool := List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l
noncomputable def app (l r : List ℕ) : List ℕ := List.rec r (fun w _ ih => w :: ih) l
noncomputable def isGoal (ws : List ℕ) : Bool :=
  List.rec false (fun w t _ => List.rec (Bool.rec (Nat.beq w fullM) true (Nat.beq w hiM)) (fun _ _ _ => false) t) ws
noncomputable def anyK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) : Bool :=
  List.rec false (fun c _ ih => Bool.rec ih true (f c.1 c.2)) l
noncomputable def hdK (l : List (ℕ × List ℕ)) : ℕ × List ℕ := List.rec (0, []) (fun c _ _ => c) l
noncomputable def dz (base z : ℕ) : ℕ := Nat.sub allM (Nat.lor (Nat.xor (Nat.shiftRight z nP) z) base)
noncomputable def keep2 (e1 a b : ℕ) (r : List ℕ) (z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec tail (fun e2 _ => (e2, z :: a :: b :: r) :: tail) e1
noncomputable def keepB (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec (keep2 e1 a b r z tail) ((e1, z :: b :: r) :: keep2 e1 a b r z tail)
    (Nat.beq (dz (Nat.lor base (sp b)) z) 0)
noncomputable def keepA (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec (keepB e1 a b r base z tail) ((e1, z :: a :: r) :: keepB e1 a b r base z tail)
    (Nat.beq (dz (Nat.lor base (sp a)) z) 0)
noncomputable def keeps (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec tail (fun e1 _ => keepA e1 a b r base z tail) e
noncomputable def cand0 (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec (keeps e a b r base z tail) ((e, z :: r) :: keeps e a b r base z tail) (Nat.beq (dz base z) 0)
noncomputable def cand (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec tail (Bool.rec (cand0 e a b r base z tail) tail (memN z ws)) (Nat.ble thr z)
noncomputable def opsN (a b : ℕ) : List ℕ := [Nat.land a b, Nat.lor a b, Nat.xor a (Nat.land a b), Nat.xor b (Nat.land a b)]
noncomputable def pairKS (e thr a b : ℕ) (ws r : List ℕ) (base : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  cand e thr a b ws r base (Nat.land a b) (cand e thr a b ws r base (Nat.lor a b)
    (cand e thr a b ws r base (Nat.xor a (Nat.land a b)) (cand e thr a b ws r base (Nat.xor b (Nat.land a b)) tail)))
noncomputable def forceN (z : ℕ) (k : ℕ → List (ℕ × List ℕ)) : List (ℕ × List ℕ) := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
noncomputable def revK (pre acc : List ℕ) (k : List ℕ → List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  List.rec (fun acc => k acc) (fun p _ ih acc => ih (p :: acc)) pre acc
noncomputable def insK (x : ℕ) (l : List ℕ) (k : List ℕ → List (ℕ × List ℕ)) : List ℕ → List (ℕ × List ℕ) :=
  List.rec (fun pre => revK pre [x] k)
    (fun y ys ih pre => Bool.rec (ih (y :: pre)) (revK pre (x :: y :: ys) k) (Nat.ble x y)) l
noncomputable def mkR (thr : ℕ) (sk rest : List ℕ) (k : List ℕ → List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec (revK sk rest k) (fun _ _ => revK sk rest (fun L => List.rec (k []) (fun h t _ => insK h t k []) L)) thr
noncomputable def sortK (l : List ℕ) : (List ℕ → List (ℕ × List ℕ)) → List (ℕ × List ℕ) :=
  List.rec (fun k => k []) (fun x _ ih k => ih (fun s => forceN x (fun x' => insK x' s k []))) l
noncomputable def canonMap (l : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  List.rec [] (fun c _ ih => Nat.rec
    (List.rec ih (fun z t _ => sortK t (fun s => forceN z (fun z' => (Nat.zero, z' :: s) :: ih))) c.2)
    (fun _ _ => c :: ih) c.1) l
noncomputable def prodN (z : ℕ) (l : List ℕ) : ℕ := List.rec 1 (fun w _ ih => Nat.mul ih (Nat.xor z w)) l
noncomputable def candZ (thr : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec tail (Bool.rec (forceN z (fun z' => (Nat.zero, z' :: r) :: tail)) tail (Nat.beq (prodN z ws) 0))
    (Nat.beq (Nat.add (dz base z) (Nat.sub thr z)) 0)
noncomputable def pairZ (thr a b : ℕ) (ws r : List ℕ) (base : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  candZ thr ws r base (Nat.land a b) (candZ thr ws r base (Nat.lor a b)
    (candZ thr ws r base (Nat.xor a (Nat.land a b)) (candZ thr ws r base (Nat.xor b (Nat.land a b)) tail)))
noncomputable def pairK (e thr a b : ℕ) (ws r : List ℕ) (base : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec (pairZ thr a b ws r base tail) (fun _ _ => pairKS e thr a b ws r base tail) e
noncomputable def flt0 (a b base : ℕ) : Bool :=
  Nat.beq (Nat.mul
    (Nat.mul (Nat.sub allM (Nat.lor (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b)) base))
      (Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.xor (Nat.shiftRight a nP) a) (Nat.xor (Nat.shiftRight b nP) b))
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base)))
    (Nat.mul
      (Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.shiftRight a nP) a)
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base))
      (Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.shiftRight b nP) b)
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base)))) 0
noncomputable def fltT (_ _ _ : ℕ) : Bool := true
noncomputable def innerK (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) (post : List ℕ) :
    ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ) :=
  List.rec (fun _ _ tail => tail)
    (fun b rest ih acc sk tail =>
      Bool.rec (ih (Nat.lor acc (Nat.xor (Nat.shiftRight b nP) b)) (b :: sk) tail)
        (mkR thr sk rest (fun r => pairK e thr a b ws r (Nat.lor acc (cutN rest))
          (ih (Nat.lor acc (Nat.xor (Nat.shiftRight b nP) b)) (b :: sk) tail)))
        (flt a b (Nat.lor acc (cutN rest))))
    post
noncomputable def outerK (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) (post : List ℕ) :
    ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ) :=
  List.rec (fun _ _ tail => tail)
    (fun a post ih acc pre tail =>
      innerK flt e thr ws a post acc pre (ih (Nat.lor acc (Nat.xor (Nat.shiftRight a nP) a)) (a :: pre) tail))
    post
noncomputable def kidsG (flt : ℕ → ℕ → ℕ → Bool) (e h : ℕ) (t ws : List ℕ) : List (ℕ × List ℕ) :=
  innerK flt e 0 ws h t hiM []
    (outerK flt e h ws t (Nat.lor hiM (Nat.xor (Nat.shiftRight h nP) h)) [h] [])
noncomputable def kids (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  List.rec [] (fun h t _ => Nat.rec (kidsG flt0 e h t ws) (fun _ _ => canonMap (kidsG fltT e h t ws)) e) ws
noncomputable def kidsRoot (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  canonMap (Nat.rec (outerK flt0 e 0 ws ws hiM [] []) (fun _ _ => outerK fltT e 0 ws ws hiM [] []) e)
noncomputable def crossC (l : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (fun p q => Bool.rec (Bool.rec true false (Nat.beq q 0)) false (Nat.beq p 0))
    (fun w _ ih p q =>
      Bool.rec (Bool.rec (Bool.rec (ih (Nat.xor p (Nat.land p w)) (Nat.xor q (Nat.land q (Nat.shiftRight w nP))))
        true (ih (Nat.land p w) (Nat.land q (Nat.shiftRight w nP)))) false (Nat.beq q 0)) false (Nat.beq p 0))
    l
noncomputable def collOK (c : ℕ) (ws : List ℕ) : Bool := Nat.rec true (fun _ _ => Bool.rec true false (crossC ws fullM fullM)) c
noncomputable def node (c k : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (fun _ ws => isGoal ws)
    (fun _ ih e ws => Bool.rec (Bool.rec false (anyK ih (kids e ws)) (collOK c ws)) true (isGoal ws)) k
noncomputable def root (c k e : ℕ) (ws : List ℕ) : Bool := Bool.rec (anyK (node c k) (kidsRoot e ws)) true (isGoal ws)
noncomputable def cutFull (ws : List ℕ) : Bool := Nat.beq (Nat.sub allM (Nat.lor (cutN ws) hiM)) 0
noncomputable def searchN (c k : ℕ) (inputs : List ℕ) : Bool :=
  inputs.sublists.any fun ws => decide (ws.length ≤ k + 2) && cutFull ws && root c k (k + 2 - ws.length) ws

set_option maxRecDepth 100000 in
theorem brec_eq {α : Type} (x y : α) (c : Bool) : (Bool.rec x y c : α) = if c = true then y else x := by
  cases c <;> rfl

set_option maxRecDepth 100000 in
theorem sp_bit (x i : ℕ) : (sp x).testBit i = Bool.xor (x.testBit (nP + i)) (x.testBit i) := by
  rw [show sp x = (x >>> nP) ^^^ x from rfl, Nat.testBit_xor, Nat.testBit_shiftRight]

set_option maxRecDepth 100000 in
theorem cutN_bit (l : List ℕ) (i : ℕ) : (cutN l).testBit i = true ↔ ∃ w ∈ l, (sp w).testBit i = true := by
  induction l with
  | nil => simp [show cutN [] = 0 from rfl]
  | cons w l ih =>
    rw [show cutN (w :: l) = sp w ||| cutN l from rfl, Nat.testBit_or, Bool.or_eq_true, ih]
    simp

set_option maxRecDepth 100000 in
theorem ge_of_bits (m x : ℕ) (h : ∀ i < m, x.testBit i = true) : 2 ^ m - 1 ≤ x := by
  have e : x % 2 ^ m = 2 ^ m - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < m
    · simp [hi, h i hi]
    · simp [hi]
  rw [← e]
  exact Nat.mod_le _ _

set_option maxRecDepth 100000 in
theorem hiM_bit (i : ℕ) (h1 : nP ≤ i) (h2 : i < nP + nP) : hiM.testBit i = true := by
  rw [show hiM = (2 ^ nP - 1) <<< nP from rfl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

set_option maxRecDepth 100000 in
theorem pass_of (base z : ℕ) (hlo : ∀ i < nP, (sp z).testBit i = true ∨ base.testBit i = true)
    (hhi : ∀ i, nP ≤ i → i < nP + nP → base.testBit i = true) : Nat.beq (dz base z) 0 = true := by
  have le : allM ≤ sp z ||| base := by
    apply ge_of_bits
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases c : i < nP
    · exact hlo i c
    · exact Or.inr (hhi i (by omega) hi)
  have z0 : dz base z = 0 := Nat.sub_eq_zero_of_le le
  rw [z0]
  rfl

def accOK (acc : ℕ) (sk : List ℕ) : Prop :=
  (∀ i, nP ≤ i → i < nP + nP → acc.testBit i = true) ∧
  (∀ w ∈ sk, ∀ i, (sp w).testBit i = true → acc.testBit i = true)

set_option maxRecDepth 100000 in
theorem accOK_nil : accOK hiM [] := ⟨hiM_bit, by simp⟩

set_option maxRecDepth 100000 in
theorem accOK_cons {acc : ℕ} {sk : List ℕ} (h : accOK acc sk) (b : ℕ) :
    accOK (Nat.lor acc (Nat.xor (Nat.shiftRight b nP) b)) (b :: sk) := by
  change accOK (acc ||| sp b) (b :: sk)
  refine ⟨fun i h1 h2 => ?_, fun w hw i hi => ?_⟩
  · rw [Nat.testBit_or, h.1 i h1 h2]; rfl
  · rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr hi
    · exact Or.inl (h.2 w hw i hi)

set_option maxRecDepth 100000 in
theorem app_eq (l r : List ℕ) : app l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w l ih => change w :: app l r = w :: (l ++ r); rw [ih]

set_option maxRecDepth 100000 in
theorem forceN_eq (z : ℕ) (k : ℕ → List (ℕ × List ℕ)) : forceN z k = k z := by
  cases z <;> rfl

set_option maxRecDepth 100000 in
theorem revK_eq (k : List ℕ → List (ℕ × List ℕ)) : ∀ (pre acc : List ℕ), revK pre acc k = k (pre.reverse ++ acc) := by
  intro pre
  induction pre with
  | nil => intro acc; rfl
  | cons p pre ih =>
    intro acc
    change revK pre (p :: acc) k = k ((p :: pre).reverse ++ acc)
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

set_option maxRecDepth 100000 in
theorem insK_eq (x : ℕ) : ∀ l : List ℕ, ∃ r : List ℕ, r.Perm (x :: l) ∧
    ∀ (k : List ℕ → List (ℕ × List ℕ)) (pre : List ℕ), insK x l k pre = k (pre.reverse ++ r) := by
  intro l
  induction l with
  | nil => exact ⟨[x], List.Perm.refl _, fun k pre => revK_eq k pre [x]⟩
  | cons y ys ih =>
    obtain ⟨r, hr, hk⟩ := ih
    cases hb : Nat.ble x y
    · refine ⟨y :: r, (hr.cons y).trans (List.Perm.swap x y ys), fun k pre => ?_⟩
      change (Bool.rec (insK x ys k (y :: pre)) (revK pre (x :: y :: ys) k) (Nat.ble x y) : List (ℕ × List ℕ)) = _
      rw [hb]
      change insK x ys k (y :: pre) = _
      rw [hk, List.reverse_cons, List.append_assoc]
      rfl
    · refine ⟨x :: y :: ys, List.Perm.refl _, fun k pre => ?_⟩
      change (Bool.rec (insK x ys k (y :: pre)) (revK pre (x :: y :: ys) k) (Nat.ble x y) : List (ℕ × List ℕ)) = _
      rw [hb]
      exact revK_eq k pre _

set_option maxRecDepth 100000 in
theorem mkR_eq (thr : ℕ) (sk rest : List ℕ) : ∃ r : List ℕ, r.Perm (sk ++ rest) ∧
    ∀ k : List ℕ → List (ℕ × List ℕ), mkR thr sk rest k = k r := by
  have p0 : (sk.reverse ++ rest).Perm (sk ++ rest) := (List.reverse_perm sk).append_right rest
  cases thr with
  | zero => exact ⟨sk.reverse ++ rest, p0, fun k => revK_eq k sk rest⟩
  | succ t =>
    cases hL : sk.reverse ++ rest with
    | nil =>
      rw [hL] at p0
      refine ⟨[], p0, fun k => ?_⟩
      change revK sk rest (fun L => List.rec (k []) (fun h t _ => insK h t k []) L) = k []
      rw [revK_eq, hL]
    | cons h tl =>
      rw [hL] at p0
      obtain ⟨r, hr, hk⟩ := insK_eq h tl
      refine ⟨r, hr.trans p0, fun k => ?_⟩
      change revK sk rest (fun L => List.rec (k []) (fun h t _ => insK h t k []) L) = k r
      rw [revK_eq, hL]
      exact hk k []

set_option maxRecDepth 100000 in
theorem sortK_eq : ∀ l : List ℕ, ∃ s : List ℕ, s.Perm l ∧
    ∀ k : List ℕ → List (ℕ × List ℕ), sortK l k = k s := by
  intro l
  induction l with
  | nil => exact ⟨[], List.Perm.refl _, fun k => rfl⟩
  | cons x xs ih =>
    obtain ⟨s, hs, hk⟩ := ih
    obtain ⟨r, hr, hi⟩ := insK_eq x s
    refine ⟨r, hr.trans (hs.cons x), fun k => ?_⟩
    change sortK xs (fun s => forceN x (fun x' => insK x' s k [])) = k r
    rw [hk, forceN_eq]
    exact hi k []

set_option maxRecDepth 100000 in
theorem canonMap_hit : ∀ (l : List (ℕ × List ℕ)) (e' z : ℕ) (kept : List ℕ), (e', z :: kept) ∈ l →
    ∃ kept' : List ℕ, kept'.Perm kept ∧ (e', z :: kept') ∈ canonMap l := by
  intro l
  induction l with
  | nil => intro e' z kept h; simp at h
  | cons c l ih =>
    intro e' z kept h
    have unf : canonMap (c :: l) = (Nat.rec
        (List.rec (canonMap l) (fun z t _ => sortK t (fun s => forceN z (fun z' => (Nat.zero, z' :: s) :: canonMap l))) c.2)
        (fun _ _ => c :: canonMap l) c.1 : List (ℕ × List ℕ)) := rfl
    have mono : ∀ c', c' ∈ canonMap l → c' ∈ canonMap (c :: l) := by
      intro c' hc'
      rw [unf]
      obtain ⟨e0, ws0⟩ := c
      cases e0 with
      | zero =>
        cases ws0 with
        | nil => exact hc'
        | cons z0 t0 =>
          obtain ⟨s, _, hk⟩ := sortK_eq t0
          change c' ∈ sortK t0 (fun s => forceN z0 (fun z' => (Nat.zero, z' :: s) :: canonMap l))
          rw [hk, forceN_eq]
          exact List.mem_cons_of_mem _ hc'
      | succ e1 => exact List.mem_cons_of_mem _ hc'
    rcases List.mem_cons.mp h with hc | h
    · subst hc
      cases e' with
      | zero =>
        obtain ⟨s, hs, hk⟩ := sortK_eq kept
        refine ⟨s, hs, ?_⟩
        rw [unf]
        change (0, z :: s) ∈ sortK kept (fun s => forceN z (fun z' => (Nat.zero, z' :: s) :: canonMap l))
        rw [hk, forceN_eq]
        exact List.mem_cons_self
      | succ e1 =>
        refine ⟨kept, List.Perm.refl _, ?_⟩
        rw [unf]
        exact List.mem_cons_self
    · obtain ⟨kept', hp, hm⟩ := ih e' z kept h
      exact ⟨kept', hp, mono _ hm⟩

set_option maxRecDepth 100000 in
theorem memN_false (z : ℕ) (l : List ℕ) (h : z ∉ l) : memN z l = false := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change (Bool.rec (memN z l) true (Nat.beq z w) : Bool) = false
    cases hb : Nat.beq z w
    · exact ih (fun hm => h (List.mem_cons_of_mem _ hm))
    · exact absurd (Nat.eq_of_beq_eq_true hb) (fun e => h (e ▸ List.mem_cons_self))

set_option maxRecDepth 100000 in
theorem keep2_mono {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keep2 e1 a b r z tail := by
  cases e1 with
  | zero => exact h
  | succ e2 => exact List.mem_cons_of_mem _ h

set_option maxRecDepth 100000 in
theorem keepB_mono {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keepB e1 a b r base z tail := by
  unfold keepB
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ (keep2_mono e1 a b r z h)
  · exact keep2_mono e1 a b r z h

set_option maxRecDepth 100000 in
theorem keepA_mono {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keepA e1 a b r base z tail := by
  unfold keepA
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ (keepB_mono e1 a b r base z h)
  · exact keepB_mono e1 a b r base z h

set_option maxRecDepth 100000 in
theorem keeps_mono {c : ℕ × List ℕ} (e a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keeps e a b r base z tail := by
  cases e with
  | zero => exact h
  | succ e1 => exact keepA_mono e1 a b r base z h

set_option maxRecDepth 100000 in
theorem cand0_mono {c : ℕ × List ℕ} (e a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ cand0 e a b r base z tail := by
  unfold cand0
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ (keeps_mono e a b r base z h)
  · exact keeps_mono e a b r base z h

set_option maxRecDepth 100000 in
theorem cand_mono {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ cand e thr a b ws r base z tail := by
  unfold cand
  rw [brec_eq, brec_eq]
  split
  · split
    · exact h
    · exact cand0_mono e a b r base z h
  · exact h

set_option maxRecDepth 100000 in
theorem cand_eq (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hthr : thr ≤ z) (hfresh : z ∉ ws) :
    cand e thr a b ws r base z tail = cand0 e a b r base z tail := by
  unfold cand
  rw [Nat.ble_eq_true_of_le hthr, memN_false z ws hfresh]

set_option maxRecDepth 100000 in
theorem cand0_none (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hp : Nat.beq (dz base z) 0 = true) : (e, z :: r) ∈ cand0 e a b r base z tail := by
  unfold cand0
  rw [hp]
  exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem cand0_of_keeps {c : ℕ × List ℕ} (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (h : c ∈ keeps e a b r base z tail) : c ∈ cand0 e a b r base z tail := by
  unfold cand0
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

set_option maxRecDepth 100000 in
theorem keepA_of_keepB {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (h : c ∈ keepB e1 a b r base z tail) : c ∈ keepA e1 a b r base z tail := by
  unfold keepA
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

set_option maxRecDepth 100000 in
theorem keepB_of_keep2 {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (h : c ∈ keep2 e1 a b r z tail) : c ∈ keepB e1 a b r base z tail := by
  unfold keepB
  rw [brec_eq]
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

set_option maxRecDepth 100000 in
theorem cand0_a (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hp : Nat.beq (dz (Nat.lor base (sp a)) z) 0 = true) :
    (e1, z :: a :: r) ∈ cand0 (e1 + 1) a b r base z tail := by
  apply cand0_of_keeps
  change (e1, z :: a :: r) ∈ keepA e1 a b r base z tail
  unfold keepA
  rw [hp]
  exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem cand0_b (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hp : Nat.beq (dz (Nat.lor base (sp b)) z) 0 = true) :
    (e1, z :: b :: r) ∈ cand0 (e1 + 1) a b r base z tail := by
  apply cand0_of_keeps
  change (e1, z :: b :: r) ∈ keepA e1 a b r base z tail
  apply keepA_of_keepB
  unfold keepB
  rw [hp]
  exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem cand0_ab (e2 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) :
    (e2, z :: a :: b :: r) ∈ cand0 (e2 + 2) a b r base z tail := by
  apply cand0_of_keeps
  change (e2, z :: a :: b :: r) ∈ keepA (e2 + 1) a b r base z tail
  apply keepA_of_keepB
  apply keepB_of_keep2
  exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem pairKS_hit {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hz : z ∈ opsN a b) (h : ∀ tail', c ∈ cand e thr a b ws r base z tail') :
    c ∈ pairKS e thr a b ws r base tail := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold pairKS
  rcases hz with rfl | rfl | rfl | rfl
  · exact h _
  · exact cand_mono _ _ _ _ _ _ _ _ (h _)
  · exact cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ (h _))
  · exact cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ (h _)))

set_option maxRecDepth 100000 in
theorem pairKS_mono {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ pairKS e thr a b ws r base tail :=
  cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ h)))

set_option maxRecDepth 100000 in
theorem xor_zero_eq (z w : ℕ) (h : Nat.xor z w = 0) : z = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun y => Nat.testBit y i) h
  change (z ^^^ w).testBit i = (0 : ℕ).testBit i at e
  rw [Nat.testBit_xor, Nat.zero_testBit] at e
  revert e
  cases z.testBit i <;> cases w.testBit i <;> decide

set_option maxRecDepth 100000 in
theorem prodN_ne (z : ℕ) (l : List ℕ) (h : z ∉ l) : prodN z l ≠ 0 := by
  induction l with
  | nil => exact Nat.one_ne_zero
  | cons w l ih =>
    change Nat.mul (prodN z l) (Nat.xor z w) ≠ 0
    exact Nat.mul_ne_zero (ih (fun hm => h (List.mem_cons_of_mem _ hm)))
      (fun e0 => h (xor_zero_eq z w e0 ▸ List.mem_cons_self))

set_option maxRecDepth 100000 in
theorem candZ_mono {c : ℕ × List ℕ} (thr : ℕ) (ws r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ candZ thr ws r base z tail := by
  unfold candZ
  cases Nat.beq (Nat.add (dz base z) (Nat.sub thr z)) 0
  · exact h
  · cases Nat.beq (prodN z ws) 0
    · rw [forceN_eq]
      exact List.mem_cons_of_mem _ h
    · exact h

set_option maxRecDepth 100000 in
theorem candZ_hit (thr : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) (hthr : thr ≤ z)
    (hfresh : z ∉ ws) (hp : Nat.beq (dz base z) 0 = true) : (0, z :: r) ∈ candZ thr ws r base z tail := by
  have e0 : Nat.add (dz base z) (Nat.sub thr z) = 0 := by
    rw [Nat.eq_of_beq_eq_true hp]
    change 0 + (thr - z) = 0
    rw [Nat.sub_eq_zero_of_le hthr]
  have e1 : Nat.beq (prodN z ws) 0 = false := by
    cases hb : Nat.beq (prodN z ws) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) (prodN_ne z ws hfresh)
  unfold candZ
  rw [e0, e1, forceN_eq]
  exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem pairZ_mono {c : ℕ × List ℕ} (thr a b : ℕ) (ws r : List ℕ) (base : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ pairZ thr a b ws r base tail :=
  candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ h)))

set_option maxRecDepth 100000 in
theorem pairZ_hit (thr a b z : ℕ) (ws r : List ℕ) (base : ℕ) (tail : List (ℕ × List ℕ)) (hz : z ∈ opsN a b)
    (hthr : thr ≤ z) (hfresh : z ∉ ws) (hp : Nat.beq (dz base z) 0 = true) :
    (0, z :: r) ∈ pairZ thr a b ws r base tail := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold pairZ
  rcases hz with rfl | rfl | rfl | rfl
  · exact candZ_hit _ _ _ _ _ _ hthr hfresh hp
  · exact candZ_mono _ _ _ _ _ (candZ_hit _ _ _ _ _ _ hthr hfresh hp)
  · exact candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ (candZ_hit _ _ _ _ _ _ hthr hfresh hp))
  · exact candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ (candZ_mono _ _ _ _ _ (candZ_hit _ _ _ _ _ _ hthr hfresh hp)))

set_option maxRecDepth 100000 in
theorem pairK_mono {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ pairK e thr a b ws r base tail := by
  cases e with
  | zero => exact pairZ_mono thr a b ws r base h
  | succ e1 => exact pairKS_mono (e1 + 1) thr a b ws r base h

set_option maxRecDepth 100000 in
theorem opsN_swap {a b z : ℕ} (h : z ∈ opsN a b) : z ∈ opsN b a := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  have c1 : Nat.land b a = Nat.land a b := Nat.land_comm b a
  have c2 : Nat.lor b a = Nat.lor a b := Nat.lor_comm b a
  rw [c1, c2]
  tauto

set_option maxRecDepth 100000 in
theorem sp_xor (a b : ℕ) : sp (Nat.xor a b) = Nat.xor (sp a) (sp b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (sp (a ^^^ b)).testBit i = (sp a ^^^ sp b).testBit i
  rw [sp_bit, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, sp_bit, sp_bit]
  cases a.testBit (nP + i) <;> cases a.testBit i <;> cases b.testBit (nP + i) <;> cases b.testBit i <;> rfl

set_option maxRecDepth 100000 in
theorem lor_eq (a b : ℕ) : Nat.lor a b = Nat.xor (Nat.xor a b) (Nat.land a b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (a ||| b).testBit i = ((a ^^^ b) ^^^ (a &&& b)).testBit i
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

set_option maxRecDepth 100000 in
theorem flt0_ok (a b base z : ℕ) (hz : z ∈ opsN a b) (hp : Nat.beq (dz base z) 0 = true) :
    flt0 a b base = true := by
  have hd : dz base z = 0 := Nat.eq_of_beq_eq_true hp
  have e1 : dz base (Nat.land a b) =
      Nat.sub allM (Nat.lor (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b)) base) := rfl
  have e2 : dz base (Nat.lor a b) =
      Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.xor (Nat.shiftRight a nP) a) (Nat.xor (Nat.shiftRight b nP) b))
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base) := by
    change Nat.sub allM (Nat.lor (sp (Nat.lor a b)) base) = Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (sp a) (sp b)) (sp (Nat.land a b))) base)
    rw [show Nat.lor a b = Nat.xor (Nat.xor a b) (Nat.land a b) from lor_eq a b, sp_xor, sp_xor]
  have e3 : dz base (Nat.xor a (Nat.land a b)) =
      Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.shiftRight a nP) a)
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base) := by
    change Nat.sub allM (Nat.lor (sp (Nat.xor a (Nat.land a b))) base) = Nat.sub allM (Nat.lor (Nat.xor (sp a) (sp (Nat.land a b))) base)
    rw [sp_xor]
  have e4 : dz base (Nat.xor b (Nat.land a b)) =
      Nat.sub allM (Nat.lor (Nat.xor (Nat.xor (Nat.shiftRight b nP) b)
        (Nat.xor (Nat.shiftRight (Nat.land a b) nP) (Nat.land a b))) base) := by
    change Nat.sub allM (Nat.lor (sp (Nat.xor b (Nat.land a b))) base) = Nat.sub allM (Nat.lor (Nat.xor (sp b) (sp (Nat.land a b))) base)
    rw [sp_xor]
  unfold flt0
  rw [← e1, ← e2, ← e3, ← e4]
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  have prod : Nat.mul (Nat.mul (dz base (Nat.land a b)) (dz base (Nat.lor a b)))
      (Nat.mul (dz base (Nat.xor a (Nat.land a b))) (dz base (Nat.xor b (Nat.land a b)))) = 0 := by
    change dz base (Nat.land a b) * dz base (Nat.lor a b) *
      (dz base (Nat.xor a (Nat.land a b)) * dz base (Nat.xor b (Nat.land a b))) = 0
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hd, Nat.zero_mul, Nat.zero_mul]
    · rw [hd, Nat.mul_zero, Nat.zero_mul]
    · rw [hd, Nat.zero_mul, Nat.mul_zero]
    · rw [hd, Nat.mul_zero, Nat.mul_zero]
  rw [prod]
  rfl

def fltOK (flt : ℕ → ℕ → ℕ → Bool) (e : ℕ) : Prop :=
  ∀ a b base z, z ∈ opsN a b → (Nat.beq (dz base z) 0 = true ∨ 0 < e) → flt a b base = true

set_option maxRecDepth 100000 in
theorem innerK_mono {c : ℕ × List ℕ} (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) :
    ∀ (post : List ℕ) (acc : ℕ) (sk : List ℕ) (tail : List (ℕ × List ℕ)), c ∈ tail →
      c ∈ innerK flt e thr ws a post acc sk tail := by
  intro post
  induction post with
  | nil => intro acc sk tail h; exact h
  | cons b rest ih =>
    intro acc sk tail h
    change c ∈ (Bool.rec (innerK flt e thr ws a rest (Nat.lor acc (Nat.xor (Nat.shiftRight b nP) b)) (b :: sk) tail)
      (mkR thr sk rest (fun r => pairK e thr a b ws r (Nat.lor acc (cutN rest))
        (innerK flt e thr ws a rest (Nat.lor acc (Nat.xor (Nat.shiftRight b nP) b)) (b :: sk) tail)))
      (flt a b (Nat.lor acc (cutN rest))) : List (ℕ × List ℕ))
    rw [brec_eq]
    split
    · obtain ⟨r, _, hk⟩ := mkR_eq thr sk rest
      rw [hk]
      exact pairK_mono _ _ _ _ _ _ _ (ih _ _ _ h)
    · exact ih _ _ _ h

set_option maxRecDepth 100000 in
theorem inner_hit (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) (a b : ℕ) (Q : ℕ × List ℕ → Prop) :
    ∀ (post : List ℕ) (acc : ℕ) (sk : List ℕ) (tail : List (ℕ × List ℕ)), b ∈ post → accOK acc sk →
      (∀ sk' rest' acc', (b :: (sk' ++ rest')).Perm (sk ++ post) → accOK acc' sk' →
        flt a b (Nat.lor acc' (cutN rest')) = true ∧
        ∀ r : List ℕ, r.Perm (sk' ++ rest') →
          ∃ c, Q c ∧ ∀ tail', c ∈ pairK e thr a b ws r (Nat.lor acc' (cutN rest')) tail') →
      ∃ c, Q c ∧ c ∈ innerK flt e thr ws a post acc sk tail := by
  intro post
  induction post with
  | nil => intro acc sk tail hb; simp at hb
  | cons b0 rest ih =>
    intro acc sk tail hb hacc cb
    have unf : innerK flt e thr ws a (b0 :: rest) acc sk tail =
        (Bool.rec (innerK flt e thr ws a rest (Nat.lor acc (Nat.xor (Nat.shiftRight b0 nP) b0)) (b0 :: sk) tail)
          (mkR thr sk rest (fun r => pairK e thr a b0 ws r (Nat.lor acc (cutN rest))
            (innerK flt e thr ws a rest (Nat.lor acc (Nat.xor (Nat.shiftRight b0 nP) b0)) (b0 :: sk) tail)))
          (flt a b0 (Nat.lor acc (cutN rest))) : List (ℕ × List ℕ)) := rfl
    by_cases hbb : b = b0
    · subst hbb
      obtain ⟨hf, hall⟩ := cb sk rest acc List.perm_middle.symm hacc
      obtain ⟨r, hr, hk⟩ := mkR_eq thr sk rest
      obtain ⟨c, hq, hc⟩ := hall r hr
      refine ⟨c, hq, ?_⟩
      rw [unf, hf, hk]
      exact hc _
    · have hb' : b ∈ rest := (List.mem_cons.mp hb).resolve_left hbb
      obtain ⟨c, hq, hc⟩ := ih (Nat.lor acc (Nat.xor (Nat.shiftRight b0 nP) b0)) (b0 :: sk) tail hb'
        (accOK_cons hacc b0) (fun sk' rest' acc' hp ha => cb sk' rest' acc'
          (hp.trans (by simpa using (List.perm_middle (a := b0) (l₁ := sk) (l₂ := rest)).symm)) ha)
      refine ⟨c, hq, ?_⟩
      rw [unf, brec_eq]
      split
      · obtain ⟨r, _, hk⟩ := mkR_eq thr sk rest
        rw [hk]
        exact pairK_mono _ _ _ _ _ _ _ hc
      · exact hc

set_option maxRecDepth 100000 in
theorem outerK_mono {c : ℕ × List ℕ} (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) :
    ∀ (post : List ℕ) (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)), c ∈ tail →
      c ∈ outerK flt e thr ws post acc pre tail := by
  intro post
  induction post with
  | nil => intro acc pre tail h; exact h
  | cons a post ih =>
    intro acc pre tail h
    exact innerK_mono flt e thr ws a post acc pre _ (ih _ _ _ h)

set_option maxRecDepth 100000 in
theorem outer_hit (flt : ℕ → ℕ → ℕ → Bool) (e thr : ℕ) (ws : List ℕ) (a b : ℕ) (Q : ℕ × List ℕ → Prop) :
    ∀ (post : List ℕ) (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)), a ∈ post → b ∈ post → a ≠ b →
      accOK acc pre →
      (∀ x y sk' rest' acc', ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → (x :: y :: (sk' ++ rest')).Perm (pre ++ post) →
        accOK acc' sk' →
        flt x y (Nat.lor acc' (cutN rest')) = true ∧
        ∀ r : List ℕ, r.Perm (sk' ++ rest') →
          ∃ c, Q c ∧ ∀ tail', c ∈ pairK e thr x y ws r (Nat.lor acc' (cutN rest')) tail') →
      ∃ c, Q c ∧ c ∈ outerK flt e thr ws post acc pre tail := by
  intro post
  induction post with
  | nil => intro acc pre tail ha; simp at ha
  | cons x0 post ih =>
    intro acc pre tail ha hb hab hacc cb
    have unf : outerK flt e thr ws (x0 :: post) acc pre tail =
        innerK flt e thr ws x0 post acc pre
          (outerK flt e thr ws post (Nat.lor acc (Nat.xor (Nat.shiftRight x0 nP) x0)) (x0 :: pre) tail) := rfl
    rw [unf]
    have pm : ∀ (y : ℕ) (l : List ℕ), (y :: l).Perm (pre ++ post) → (x0 :: y :: l).Perm (pre ++ x0 :: post) :=
      fun y l hp => (hp.cons x0).trans List.perm_middle.symm
    by_cases hax : a = x0
    · subst hax
      have hb' : b ∈ post := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      exact inner_hit flt e thr ws a b Q post acc pre _ hb' hacc
        (fun sk' rest' acc' hp hk => cb a b sk' rest' acc' (Or.inl ⟨rfl, rfl⟩) (pm b _ hp) hk)
    · by_cases hbx : b = x0
      · subst hbx
        have ha' : a ∈ post := (List.mem_cons.mp ha).resolve_left hax
        exact inner_hit flt e thr ws b a Q post acc pre _ ha' hacc
          (fun sk' rest' acc' hp hk => cb b a sk' rest' acc' (Or.inr ⟨rfl, rfl⟩) (pm a _ hp) hk)
      · have ha' : a ∈ post := (List.mem_cons.mp ha).resolve_left hax
        have hb' : b ∈ post := (List.mem_cons.mp hb).resolve_left hbx
        obtain ⟨c, hq, hc⟩ := ih (Nat.lor acc (Nat.xor (Nat.shiftRight x0 nP) x0)) (x0 :: pre) tail ha' hb' hab
          (accOK_cons hacc x0) (fun x y sk' rest' acc' hxy hp hk => cb x y sk' rest' acc' hxy
            (hp.trans (by simpa using (List.perm_middle (a := x0) (l₁ := pre) (l₂ := post)).symm)) hk)
        exact ⟨c, hq, innerK_mono flt e thr ws x0 post acc pre _ hc⟩

def goodKid (e z x y : ℕ) (ws : List ℕ) (kx ky : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ, c = (e - kx.toNat - ky.toNat, z :: kept) ∧ kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) ∧
    kept.length + 2 = ws.length + kx.toNat + ky.toNat

set_option maxRecDepth 100000 in
theorem pair_hit (e thr x y z : ℕ) (ws sk rest : List ℕ) (acc : ℕ) (kx ky : Bool)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hfresh : z ∉ ws) (hnd : ws.Nodup)
    (hperm : (x :: y :: (sk ++ rest)).Perm ws) (hacc : accOK acc sk)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true)
    (r : List ℕ) (hr : r.Perm (sk ++ rest)) :
    (Nat.beq (dz (Nat.lor acc (cutN rest)) z) 0 = true ∨ 0 < e) ∧
    ∃ c, goodKid e z x y ws kx ky c ∧
      ∀ tail', c ∈ pairK e thr x y ws r (Nat.lor acc (cutN rest)) tail' := by
  have hperm' : (x :: y :: r).Perm ws := ((hr.cons y).cons x).trans hperm
  have nd := hperm'.nodup_iff.mpr hnd
  have mem : ∀ v, v ∈ ws ↔ v = x ∨ v = y ∨ v ∈ r := by
    intro v; rw [← hperm'.mem_iff]; simp
  have hxy : x ≠ y := by
    intro h; subst h; simp at nd
  have hxr : x ∉ r := by
    intro h; simp only [List.nodup_cons, List.mem_cons, not_or] at nd; exact nd.1.2 h
  have hyr : y ∉ r := by
    intro h; simp only [List.nodup_cons, List.mem_cons, not_or] at nd; exact nd.2.1 h
  have ndr : r.Nodup := by
    simp only [List.nodup_cons] at nd; exact nd.2.2
  have len : ws.length = r.length + 2 := by
    rw [← hperm'.length_eq]; simp
  have rmem : ∀ v, v ∈ r ↔ v ∈ ws ∧ v ≠ x ∧ v ≠ y := by
    intro v
    rw [mem]
    constructor
    · intro h; exact ⟨Or.inr (Or.inr h), fun e => hxr (e ▸ h), fun e => hyr (e ▸ h)⟩
    · rintro ⟨h | h | h, h1, h2⟩
      · exact absurd h h1
      · exact absurd h h2
      · exact h
  have basebit : ∀ (extra : ℕ) (kept : List ℕ),
      (∀ v ∈ kept, v ∈ r ∨ ∀ i, (sp v).testBit i = true → extra.testBit i = true) →
      (∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) →
      Nat.beq (dz (Nat.lor (Nat.lor acc (cutN rest)) extra) z) 0 = true := by
    intro extra kept hk hc
    apply pass_of
    · intro i hi
      obtain ⟨w, hw, hb⟩ := hc i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl hb
      · right
        change ((acc ||| cutN rest) ||| extra).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true]
        rcases hk w hw with h | h
        · rcases List.mem_append.mp (hr.mem_iff.mp h) with h | h
          · exact Or.inl (Or.inl (hacc.2 w h i hb))
          · exact Or.inl (Or.inr ((cutN_bit rest i).mpr ⟨w, h, hb⟩))
        · exact Or.inr (h i hb)
    · intro i h1 h2
      change ((acc ||| cutN rest) ||| extra).testBit i = true
      rw [Nat.testBit_or, Nat.testBit_or, hacc.1 i h1 h2]
      rfl
  have base0 : ∀ kept : List ℕ, (∀ v ∈ kept, v ∈ r) →
      (∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) →
      Nat.beq (dz (Nat.lor acc (cutN rest)) z) 0 = true := by
    intro kept hk hc
    have h := basebit 0 kept (fun v hv => Or.inl (hk v hv)) hc
    have e0 : Nat.lor (Nat.lor acc (cutN rest)) 0 = Nat.lor acc (cutN rest) := Nat.or_zero _
    rw [e0] at h
    exact h
  cases kx <;> cases ky
  · have kmem : ∀ v, v ∈ r ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ false = true) ∨ (v = y ∧ false = true) := by
      intro v; rw [rmem]; simp
    have hp := base0 r (fun v hv => hv) (cut _ kmem)
    refine ⟨Or.inl hp, (e, z :: r), ⟨r, rfl, ndr, kmem, by simp [len]⟩, fun tail' => ?_⟩
    cases e with
    | zero => exact pairZ_hit thr x y z ws r _ tail' hz hthr hfresh hp
    | succ e1 =>
      change _ ∈ pairKS _ thr x y ws r (Nat.lor acc (cutN rest)) tail'
      apply pairKS_hit _ _ _ _ _ _ _ _ _ hz
      intro t
      rw [cand_eq _ _ _ _ _ _ _ _ _ hthr hfresh]
      exact cand0_none _ _ _ _ _ _ _ hp
  · obtain ⟨e1, rfl⟩ : ∃ e1, e = e1 + 1 := ⟨e - 1, by simp at slack; omega⟩
    have kmem : ∀ v, v ∈ y :: r ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ false = true) ∨ (v = y ∧ true = true) := by
      intro v; rw [List.mem_cons, rmem]; simp; tauto
    have hp := basebit (sp y) (y :: r)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inr (fun i h => h)
        · exact Or.inl hv) (cut _ kmem)
    refine ⟨Or.inr (by omega), (e1, z :: y :: r),
      ⟨y :: r, by simp, List.nodup_cons.mpr ⟨hyr, ndr⟩, kmem, by simp [len]⟩, fun tail' => ?_⟩
    change _ ∈ pairKS _ thr x y ws r (Nat.lor acc (cutN rest)) tail'
    apply pairKS_hit _ _ _ _ _ _ _ _ _ hz
    intro t
    rw [cand_eq _ _ _ _ _ _ _ _ _ hthr hfresh]
    exact cand0_b _ _ _ _ _ _ _ hp
  · obtain ⟨e1, rfl⟩ : ∃ e1, e = e1 + 1 := ⟨e - 1, by simp at slack; omega⟩
    have kmem : ∀ v, v ∈ x :: r ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ true = true) ∨ (v = y ∧ false = true) := by
      intro v; rw [List.mem_cons, rmem]; simp; tauto
    have hp := basebit (sp x) (x :: r)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inr (fun i h => h)
        · exact Or.inl hv) (cut _ kmem)
    refine ⟨Or.inr (by omega), (e1, z :: x :: r),
      ⟨x :: r, by simp, List.nodup_cons.mpr ⟨hxr, ndr⟩, kmem, by simp [len]⟩, fun tail' => ?_⟩
    change _ ∈ pairKS _ thr x y ws r (Nat.lor acc (cutN rest)) tail'
    apply pairKS_hit _ _ _ _ _ _ _ _ _ hz
    intro t
    rw [cand_eq _ _ _ _ _ _ _ _ _ hthr hfresh]
    exact cand0_a _ _ _ _ _ _ _ hp
  · obtain ⟨e2, rfl⟩ : ∃ e2, e = e2 + 2 := ⟨e - 2, by simp at slack; omega⟩
    have kmem : ∀ v, v ∈ x :: y :: r ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ true = true) ∨ (v = y ∧ true = true) := by
      intro v; rw [List.mem_cons, List.mem_cons, rmem]; simp; tauto
    refine ⟨Or.inr (by omega), (e2, z :: x :: y :: r),
      ⟨x :: y :: r, by simp, nd, kmem, by simp [len]⟩, fun tail' => ?_⟩
    change _ ∈ pairKS _ thr x y ws r (Nat.lor acc (cutN rest)) tail'
    apply pairKS_hit _ _ _ _ _ _ _ _ _ hz
    intro t
    rw [cand_eq _ _ _ _ _ _ _ _ _ hthr hfresh]
    exact cand0_ab _ _ _ _ _ _ _

def run (t : ℕ) : Finset ℕ → List (ℕ × ℕ × ℕ) → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.1 ∈ av ∧ g.2.1 ∈ av ∧ g.1 ≠ g.2.1 ∧ g.2.2 ∈ opsN g.1 g.2.1 ∧ run t (insert g.2.2 av) L

def used (t : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Prop
  | [], v => v = t
  | g :: L, v => v = g.1 ∨ v = g.2.1 ∨ used t L v

def normal : Finset ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, [] => True
  | av, g :: L => (∀ g2 ∈ L.head?, ¬(g2.1 ∈ av ∧ g2.2.1 ∈ av ∧ g2.2.2 < g.2.2)) ∧ normal (insert g.2.2 av) L

def tight (t : ℕ) (av : Finset ℕ) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  run t av L ∧ ∀ L', run t av L' → L.length ≤ L'.length

set_option maxRecDepth 100000 in
theorem run_drop (t z : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ), run t (insert z av) L → ¬ used t L z →
    run t av L := by
  intro L
  induction L with
  | nil =>
    intro av h hu
    exact (Finset.mem_insert.mp h).resolve_left (fun e => hu e.symm)
  | cons g L ih =>
    intro av h hu
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have u1 : z ≠ g.1 := fun e => hu (Or.inl e)
    have u2 : z ≠ g.2.1 := fun e => hu (Or.inr (Or.inl e))
    refine ⟨(Finset.mem_insert.mp h1).resolve_left (Ne.symm u1), (Finset.mem_insert.mp h2).resolve_left (Ne.symm u2),
      h3, h4, ih _ ?_ (fun u => hu (Or.inr (Or.inr u)))⟩
    rw [Finset.insert_comm]
    exact h5

set_option maxRecDepth 100000 in
theorem tight_tail {t : ℕ} {av : Finset ℕ} {g : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)} (h : tight t av (g :: L)) :
    tight t (insert g.2.2 av) L := by
  refine ⟨h.1.2.2.2.2, fun L' h' => ?_⟩
  have := h.2 (g :: L') ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h'⟩
  simpa using this

set_option maxRecDepth 100000 in
theorem tight_fresh {t : ℕ} {av : Finset ℕ} {g : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)} (h : tight t av (g :: L)) :
    g.2.2 ∉ av := by
  intro hm
  have hr : run t av L := by
    have := h.1.2.2.2.2
    rwa [Finset.insert_eq_of_mem hm] at this
  have := h.2 L hr
  simp at this

set_option maxRecDepth 100000 in
theorem tight_used {t : ℕ} {av : Finset ℕ} {g : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)} (h : tight t av (g :: L)) :
    used t L g.2.2 := by
  by_contra hu
  have := h.2 L (run_drop t g.2.2 L av h.1.2.2.2.2 hu)
  simp at this

set_option maxRecDepth 100000 in
theorem exists_tight {t : ℕ} {av : Finset ℕ} {L : List (ℕ × ℕ × ℕ)} (h : run t av L) :
    ∃ L0, tight t av L0 ∧ L0.length ≤ L.length := by
  classical
  have ex : ∃ n, ∃ L' : List (ℕ × ℕ × ℕ), L'.length = n ∧ run t av L' := ⟨_, L, rfl, h⟩
  obtain ⟨L0, hl, hr⟩ := Nat.find_spec ex
  refine ⟨L0, ⟨hr, fun L' h' => ?_⟩, ?_⟩
  · rw [hl]; exact Nat.find_min' ex ⟨L', rfl, h'⟩
  · rw [hl]; exact Nat.find_min' ex ⟨L, rfl, h⟩

set_option maxRecDepth 100000 in
theorem ins_normal (t : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (g : ℕ × ℕ × ℕ), g.1 ∈ av → g.2.1 ∈ av →
    g.1 ≠ g.2.1 → g.2.2 ∈ opsN g.1 g.2.1 → run t (insert g.2.2 av) L → normal (insert g.2.2 av) L →
    ∃ L' : List (ℕ × ℕ × ℕ), L'.length = L.length + 1 ∧ run t av L' ∧ normal av L' ∧
      (L'.head? = some g ∨ L'.head? = L.head?) := by
  intro L
  induction L with
  | nil =>
    intro av g h1 h2 h3 h4 hr hn
    exact ⟨[g], rfl, ⟨h1, h2, h3, h4, hr⟩, ⟨by simp, trivial⟩, Or.inl rfl⟩
  | cons g2 Lt ih =>
    intro av g h1 h2 h3 h4 hr hn
    obtain ⟨r1, r2, r3, r4, r5⟩ := hr
    obtain ⟨n1, n2⟩ := hn
    by_cases c : g2.1 ∈ av ∧ g2.2.1 ∈ av ∧ g2.2.2 < g.2.2
    · have r5' : run t (insert g.2.2 (insert g2.2.2 av)) Lt := by rw [Finset.insert_comm]; exact r5
      have n2' : normal (insert g.2.2 (insert g2.2.2 av)) Lt := by rw [Finset.insert_comm]; exact n2
      obtain ⟨L'', hl, hr'', hn'', hh⟩ := ih (insert g2.2.2 av) g (Finset.mem_insert_of_mem h1)
        (Finset.mem_insert_of_mem h2) h3 h4 r5' n2'
      refine ⟨g2 :: L'', by simp [hl], ⟨c.1, c.2.1, r3, r4, hr''⟩, ⟨?_, hn''⟩, Or.inr rfl⟩
      intro g3 hg3
      rcases hh with hh | hh
      · rw [hh] at hg3
        simp only [Option.mem_def, Option.some.injEq] at hg3
        subst hg3
        exact fun hx => absurd hx.2.2 (Nat.lt_asymm c.2.2)
      · rw [hh] at hg3
        have := n1 g3 hg3
        exact fun hx => this ⟨Finset.mem_insert_of_mem hx.1, Finset.mem_insert_of_mem hx.2.1, hx.2.2⟩
    · refine ⟨g :: g2 :: Lt, rfl, ⟨h1, h2, h3, h4, r1, r2, r3, r4, r5⟩, ⟨?_, n1, n2⟩, Or.inl rfl⟩
      intro g3 hg3
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg3
      subst hg3
      exact c

set_option maxRecDepth 100000 in
theorem sort_normal (t : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ), run t av L →
    ∃ L' : List (ℕ × ℕ × ℕ), L'.length = L.length ∧ run t av L' ∧ normal av L' := by
  intro L
  induction L with
  | nil => intro av h; exact ⟨[], rfl, h, trivial⟩
  | cons g L ih =>
    intro av h
    obtain ⟨L1, l1, r1, n1⟩ := ih _ h.2.2.2.2
    obtain ⟨L', l', r', n', _⟩ := ins_normal t L1 av g h.1 h.2.1 h.2.2.1 h.2.2.2.1 r1 n1
    exact ⟨L', by simp [l', l1], r', n'⟩

set_option maxRecDepth 100000 in
theorem run_sep (t : ℕ) (D : ℕ → Prop) (hd : D t) (hops : ∀ a b z, z ∈ opsN a b → D z → D a ∨ D b) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ), run t av L → ∃ w ∈ av, used t L w ∧ D w := by
  intro L
  induction L with
  | nil => intro av h; exact ⟨t, h, rfl, hd⟩
  | cons g L ih =>
    intro av h
    obtain ⟨w, hw, hu, hD⟩ := ih _ h.2.2.2.2
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hops _ _ _ h.2.2.2.1 hD with d | d
      · exact ⟨g.1, h.1, Or.inl rfl, d⟩
      · exact ⟨g.2.1, h.2.1, Or.inr (Or.inl rfl), d⟩
    · exact ⟨w, hw, Or.inr (Or.inr hu), hD⟩

set_option maxRecDepth 100000 in
theorem ops_sep (i a b z : ℕ) (hz : z ∈ opsN a b) (h : (sp z).testBit i = true) :
    (sp a).testBit i = true ∨ (sp b).testBit i = true := by
  have e1 : ∀ x y : ℕ, Nat.land x y = x &&& y := fun _ _ => rfl
  have e2 : ∀ x y : ℕ, Nat.lor x y = x ||| y := fun _ _ => rfl
  have e3 : ∀ x y : ℕ, Nat.xor x y = x ^^^ y := fun _ _ => rfl
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> revert h <;>
    simp only [sp_bit, e1, e2, e3, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit (nP + i) <;> cases a.testBit i <;> cases b.testBit (nP + i) <;> cases b.testBit i <;> decide

set_option maxRecDepth 100000 in
theorem single_of {t : ℕ} {ws : List ℕ} (hn : ws.Nodup) (ht : t ∈ ws) (h : ∀ v ∈ ws, v = t) : ws = [t] := by
  have sub : ws.toFinset ⊆ {t} := by
    intro v hv
    exact Finset.mem_singleton.mpr (h v (List.mem_toFinset.mp hv))
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn, Finset.card_singleton] at c
  match ws, ht, h, c with
  | [w], _, h, _ => rw [h w (by simp)]
  | w :: w2 :: l, _, _, c => simp at c

set_option maxRecDepth 100000 in
theorem short_of {a b : ℕ} {ws : List ℕ} (ka kb : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, (v = a ∧ ka = false) ∨ (v = b ∧ kb = false)) : ws.length + ka.toNat + kb.toNat ≤ 2 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) ∪ (if kb = false then {b} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  have u := Finset.card_union_le (if ka = false then ({a} : Finset ℕ) else ∅) (if kb = false then {b} else ∅)
  cases ka <;> cases kb <;> simp at c u ⊢ <;> omega

set_option maxRecDepth 100000 in
theorem frontier_card (t : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (ws : List ℕ), tight t av L → ws.Nodup →
    (∀ v ∈ ws, v ∈ av ∧ used t L v) → ws.length ≤ L.length + 1 := by
  intro L
  induction L with
  | nil =>
    intro av ws _ hn hm
    cases ws with
    | nil => simp
    | cons w l =>
      have e := single_of hn ((hm w (by simp)).2 ▸ List.mem_cons_self) (fun v hv => (hm v hv).2)
      rw [e]; simp
  | cons g L ih =>
    intro av ws ht hn hm
    classical
    have hz : g.2.2 ∉ ws := fun h => tight_fresh ht (hm _ h).1
    have c1 := ih (insert g.2.2 av) (g.2.2 :: ws.filter (fun v => decide (used t L v))) (tight_tail ht)
      (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, tight_used ht⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem (hm v this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of (a := g.1) (b := g.2.1) false false
      (hn.filter (fun v => !decide (used t L v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used t L v := by simpa using hv'.2
        rcases (hm v hv'.1).2 with e | e | e
        · exact Or.inl ⟨e, rfl⟩
        · exact Or.inr ⟨e, rfl⟩
        · exact absurd e nu)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used t L v))
    simp only [List.length_cons, Bool.toNat_false] at c1 c2 ⊢
    omega

set_option maxRecDepth 100000 in
theorem step_child (t : ℕ) (hD : ∀ i < nP, (sp t).testBit i = true) (av : Finset ℕ) (g : ℕ × ℕ × ℕ)
    (L' : List (ℕ × ℕ × ℕ)) (ws : List ℕ) (e k : ℕ) (ht : tight t av (g :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used t (g :: L') v) (he : e + ws.length = k + 2) :
    ∃ ka kb : Bool, ka.toNat + kb.toNat ≤ e ∧ g.1 ∈ ws ∧ g.2.1 ∈ ws ∧ g.2.2 ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ g.1 ∧ v ≠ g.2.1) ∨ (v = g.1 ∧ ka = true) ∨ (v = g.2.1 ∧ kb = true)) →
        (∀ i < nP, ∃ w ∈ g.2.2 :: kept, (sp w).testBit i = true) ∧
        (kept.Nodup → (g.2.2 :: kept).Nodup) ∧
        (∀ v, v ∈ g.2.2 :: kept ↔ v ∈ insert g.2.2 av ∧ used t L' v) := by
  classical
  have ha : g.1 ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl rfl⟩
  have hb : g.2.1 ∈ ws := (hm _).mpr ⟨ht.1.2.1, Or.inr (Or.inl rfl)⟩
  have hz : g.2.2 ∉ ws := fun h => tight_fresh ht ((hm _).mp h).1
  refine ⟨decide (used t L' g.1), decide (used t L' g.2.1), ?_, ha, hb, hz, ?_⟩
  · have c1 := frontier_card t L' (insert g.2.2 av) (g.2.2 :: ws.filter (fun v => decide (used t L' v)))
      (tight_tail ht) (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, tight_used ht⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of (a := g.1) (b := g.2.1) (decide (used t L' g.1)) (decide (used t L' g.2.1))
      (hn.filter (fun v => !decide (used t L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used t L' v := by simpa using hv'.2
        rcases ((hm v).mp hv'.1).2 with e | e | e
        · exact Or.inl ⟨e, by rw [← e]; simpa using nu⟩
        · exact Or.inr ⟨e, by rw [← e]; simpa using nu⟩
        · exact absurd e nu)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used t L' v))
    simp only [List.length_cons] at c1
    omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used t L' v := by
      intro v
      rw [hk v]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with e | e | e
          · exact absurd e h2
          · exact absurd e h3
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
        · exact ⟨ht.1.2.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = g.1
        · exact Or.inr (Or.inl ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩)
        · by_cases e2 : v = g.2.1
          · exact Or.inr (Or.inr ⟨e2, by rw [← e2]; exact decide_eq_true h2⟩)
          · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr (Or.inr h2)⟩, e1, e2⟩
    have mem : ∀ v, v ∈ g.2.2 :: kept ↔ v ∈ insert g.2.2 av ∧ used t L' v := by
      intro v
      rw [List.mem_cons, key v, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, tight_used ht⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => tight_fresh ht ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep t (fun w => (sp w).testBit i = true) (hD i hi)
      (fun a b z hz h => ops_sep i a b z hz h) L' _ ht.1.2.2.2.2
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩

set_option maxRecDepth 100000 in
theorem goodKid_swap {e z x y : ℕ} {ws : List ℕ} {kx ky : Bool} {c : ℕ × List ℕ}
    (h : goodKid e z y x ws ky kx c) : goodKid e z x y ws kx ky c := by
  obtain ⟨kept, rfl, h1, h2, h3⟩ := h
  refine ⟨kept, by rw [Nat.sub_right_comm], h1, fun v => (h2 v).trans (by tauto), by omega⟩

set_option maxRecDepth 100000 in
theorem cut_swap {z x y : ℕ} {ws : List ℕ} {kx ky : Bool}
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true :=
  fun kept hk => cut kept (fun v => (hk v).trans (by tauto))

set_option maxRecDepth 100000 in
theorem flt0_OK : fltOK flt0 0 := fun a b base z hz hp => flt0_ok a b base z hz (hp.resolve_right (by simp))

set_option maxRecDepth 100000 in
theorem fltT_OK (e : ℕ) : fltOK fltT e := fun _ _ _ _ _ _ => rfl

set_option maxRecDepth 100000 in
theorem pair_cb {e : ℕ} (flt : ℕ → ℕ → ℕ → Bool) (hflt : fltOK flt e) (thr x y z : ℕ) (ws sk rest : List ℕ) (acc : ℕ)
    (kx ky : Bool) (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hfresh : z ∉ ws) (hnd : ws.Nodup)
    (hperm : (x :: y :: (sk ++ rest)).Perm ws) (hacc : accOK acc sk) (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    flt x y (Nat.lor acc (cutN rest)) = true ∧
    ∀ r : List ℕ, r.Perm (sk ++ rest) →
      ∃ c, goodKid e z x y ws kx ky c ∧
        ∀ tail', c ∈ pairK e thr x y ws r (Nat.lor acc (cutN rest)) tail' :=
  ⟨hflt x y _ z hz (pair_hit e thr x y z ws sk rest acc kx ky hz hthr hfresh hnd hperm hacc slack cut (sk ++ rest)
      (List.Perm.refl _)).1,
    fun r hr => (pair_hit e thr x y z ws sk rest acc kx ky hz hthr hfresh hnd hperm hacc slack cut r hr).2⟩

set_option maxRecDepth 100000 in
theorem bit_of_ne (p : ℕ) (hp : p ≠ 0) : ∃ i, p.testBit i = true := by
  by_contra hn
  apply hp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  cases hb : p.testBit i
  · rfl
  · exact absurd ⟨i, hb⟩ hn

set_option maxRecDepth 100000 in
theorem crossC_wit : ∀ (ws : List ℕ) (p q : ℕ), crossC ws p q = true →
    ∃ i j, p.testBit i = true ∧ q.testBit j = true ∧ ∀ w ∈ ws, w.testBit i = w.testBit (nP + j) := by
  intro ws
  induction ws with
  | nil =>
    intro p q h
    change (Bool.rec (Bool.rec true false (Nat.beq q 0)) false (Nat.beq p 0) : Bool) = true at h
    have hp : p ≠ 0 := by
      intro e
      subst e
      exact Bool.noConfusion (show false = true from h)
    have hq : q ≠ 0 := by
      intro e
      subst e
      cases hb : Nat.beq p 0
      · rw [hb] at h
        exact Bool.noConfusion (show false = true from h)
      · rw [hb] at h
        exact Bool.noConfusion (show false = true from h)
    obtain ⟨i, hi⟩ := bit_of_ne p hp
    obtain ⟨j, hj⟩ := bit_of_ne q hq
    exact ⟨i, j, hi, hj, by simp⟩
  | cons w ws ih =>
    intro p q h
    change (Bool.rec (Bool.rec (Bool.rec (crossC ws (Nat.xor p (Nat.land p w))
      (Nat.xor q (Nat.land q (Nat.shiftRight w nP)))) true (crossC ws (Nat.land p w) (Nat.land q (Nat.shiftRight w nP))))
      false (Nat.beq q 0)) false (Nat.beq p 0) : Bool) = true at h
    cases hp : Nat.beq p 0
    · rw [hp] at h
      cases hq : Nat.beq q 0
      · rw [hq] at h
        cases h1 : crossC ws (Nat.land p w) (Nat.land q (Nat.shiftRight w nP))
        · rw [h1] at h
          have h0 : crossC ws (Nat.xor p (Nat.land p w)) (Nat.xor q (Nat.land q (Nat.shiftRight w nP))) = true := h
          obtain ⟨i, j, pi, qj, hall⟩ := ih _ _ h0
          change (p ^^^ (p &&& w)).testBit i = true at pi
          change (q ^^^ (q &&& (w >>> nP))).testBit j = true at qj
          rw [Nat.testBit_xor, Nat.testBit_and] at pi
          rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight] at qj
          have pi' : p.testBit i = true ∧ w.testBit i = false := by
            revert pi; cases p.testBit i <;> cases w.testBit i <;> decide
          have qj' : q.testBit j = true ∧ w.testBit (nP + j) = false := by
            revert qj; cases q.testBit j <;> cases w.testBit (nP + j) <;> decide
          refine ⟨i, j, pi'.1, qj'.1, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with ev | hv
          · rw [ev, pi'.2, qj'.2]
          · exact hall v hv
        · obtain ⟨i, j, pi, qj, hall⟩ := ih _ _ h1
          change (p &&& w).testBit i = true at pi
          change (q &&& (w >>> nP)).testBit j = true at qj
          rw [Nat.testBit_and, Bool.and_eq_true] at pi
          rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at qj
          refine ⟨i, j, pi.1, qj.1, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with ev | hv
          · rw [ev, pi.2, qj.2]
          · exact hall v hv
      · rw [hq] at h
        exact Bool.noConfusion (show false = true from h)
    · rw [hp] at h
      exact Bool.noConfusion (show false = true from h)

set_option maxRecDepth 100000 in
theorem ops_diff (i j a b z : ℕ) (hz : z ∈ opsN a b) (h : z.testBit i ≠ z.testBit j) :
    a.testBit i ≠ a.testBit j ∨ b.testBit i ≠ b.testBit j := by
  have e1 : ∀ x y : ℕ, Nat.land x y = x &&& y := fun _ _ => rfl
  have e2 : ∀ x y : ℕ, Nat.lor x y = x ||| y := fun _ _ => rfl
  have e3 : ∀ x y : ℕ, Nat.xor x y = x ^^^ y := fun _ _ => rfl
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> revert h <;>
    simp only [e1, e2, e3, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit i <;> cases a.testBit j <;> cases b.testBit i <;> cases b.testBit j <;> decide

set_option maxRecDepth 100000 in
theorem coll_ok (c t : ℕ) (ht : t = hiM ∨ t = fullM) (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (ws : List ℕ)
    (hr : run t av L) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used t L v) : collOK c ws = true := by
  cases c with
  | zero => rfl
  | succ c =>
    change (Bool.rec true false (crossC ws fullM fullM) : Bool) = true
    cases hc : crossC ws fullM fullM
    · rfl
    · exfalso
      obtain ⟨i, j, pi, qj, hall⟩ := crossC_wit ws fullM fullM hc
      have hi : i < nP := by
        rw [show fullM = 2 ^ nP - 1 from rfl, Nat.testBit_two_pow_sub_one] at pi
        exact of_decide_eq_true pi
      have hj : j < nP := by
        rw [show fullM = 2 ^ nP - 1 from rfl, Nat.testBit_two_pow_sub_one] at qj
        exact of_decide_eq_true qj
      have hd : t.testBit i ≠ t.testBit (nP + j) := by
        rcases ht with rfl | rfl
        · rw [hiM_bit (nP + j) (Nat.le_add_right _ _) (by omega),
            show hiM = (2 ^ nP - 1) <<< nP from rfl, Nat.testBit_shiftLeft]
          have : ¬ (i ≥ nP) := by omega
          simp [this]
        · rw [show fullM = 2 ^ nP - 1 from rfl, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
          have : ¬ (nP + j < nP) := by omega
          simp [hi, this]
      obtain ⟨w, hw, hu, hD⟩ := run_sep t (fun w => w.testBit i ≠ w.testBit (nP + j)) hd
        (fun a b z hz h => ops_diff i (nP + j) a b z hz h) L av hr
      exact hD (hall w ((hm w).mpr ⟨hw, hu⟩))

set_option maxRecDepth 100000 in
theorem kidsG_hit (flt : ℕ → ℕ → ℕ → Bool) (e : ℕ) (hflt : fltOK flt e) (h : ℕ) (tl : List ℕ) (a b z : ℕ)
    (ka kb : Bool) (hn : (h :: tl).Nodup)
    (ha : a ∈ h :: tl) (hb : b ∈ h :: tl) (hab : a ≠ b) (hz : z ∈ opsN a b)
    (ord : a = h ∨ b = h ∨ h ≤ z) (fresh : z ∉ h :: tl) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∃ c, goodKid e z a b (h :: tl) ka kb c ∧ c ∈ kidsG flt e h tl (h :: tl) := by
  unfold kidsG
  by_cases hah : a = h
  · subst hah
    have hb' : b ∈ tl := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
    exact inner_hit flt e 0 (a :: tl) a b _ tl hiM [] _ hb' accOK_nil
      (fun sk' rest' acc' hp hk => pair_cb flt hflt 0 a b z (a :: tl) sk' rest' acc' ka kb hz (Nat.zero_le _)
        fresh hn (by simpa using hp.cons a) hk slack cut)
  · by_cases hbh : b = h
    · subst hbh
      have ha' : a ∈ tl := (List.mem_cons.mp ha).resolve_left hah
      obtain ⟨c, hq, hc⟩ := inner_hit flt e 0 (b :: tl) b a (goodKid e z b a (b :: tl) kb ka) tl hiM [] _ ha'
        accOK_nil
        (fun sk' rest' acc' hp hk => pair_cb flt hflt 0 b a z (b :: tl) sk' rest' acc' kb ka (opsN_swap hz)
          (Nat.zero_le _) fresh hn (by simpa using hp.cons b) hk (by omega) (cut_swap cut))
      exact ⟨c, goodKid_swap hq, hc⟩
    · have ha' : a ∈ tl := (List.mem_cons.mp ha).resolve_left hah
      have hb' : b ∈ tl := (List.mem_cons.mp hb).resolve_left hbh
      have hz' : h ≤ z := by
        rcases ord with o | o | o
        · exact absurd o hah
        · exact absurd o hbh
        · exact o
      obtain ⟨c, hq, hc⟩ := outer_hit flt e h (h :: tl) a b (goodKid e z a b (h :: tl) ka kb) tl
        (Nat.lor hiM (Nat.xor (Nat.shiftRight h nP) h)) [h] [] ha' hb' hab (accOK_cons accOK_nil h)
        (fun x y sk' rest' acc' hxy hp hk => by
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact pair_cb flt hflt h x y z (h :: tl) sk' rest' acc' ka kb hz hz' fresh hn (by simpa using hp) hk
              slack cut
          · obtain ⟨f1, hall⟩ := pair_cb flt hflt h x y z (h :: tl) sk' rest' acc' kb ka (opsN_swap hz) hz'
              fresh hn (by simpa using hp) hk (by omega) (cut_swap cut)
            exact ⟨f1, fun r hr => by
              obtain ⟨c, hq, hc⟩ := hall r hr
              exact ⟨c, goodKid_swap hq, hc⟩⟩)
      exact ⟨c, hq, innerK_mono flt e 0 (h :: tl) h tl hiM [] _ hc⟩

set_option maxRecDepth 100000 in
theorem kids_hit (e h : ℕ) (tl : List ℕ) (a b z : ℕ) (ka kb : Bool) (hn : (h :: tl).Nodup)
    (ha : a ∈ h :: tl) (hb : b ∈ h :: tl) (hab : a ≠ b) (hz : z ∈ opsN a b)
    (ord : a = h ∨ b = h ∨ h ≤ z) (fresh : z ∉ h :: tl) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∃ c, goodKid e z a b (h :: tl) ka kb c ∧ c ∈ kids e (h :: tl) := by
  cases e with
  | zero => exact kidsG_hit flt0 0 flt0_OK h tl a b z ka kb hn ha hb hab hz ord fresh slack cut
  | succ e1 =>
    obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ :=
      kidsG_hit fltT (e1 + 1) (fltT_OK _) h tl a b z ka kb hn ha hb hab hz ord fresh slack cut
    obtain ⟨kept', hp, hm⟩ := canonMap_hit _ _ _ _ hc
    exact ⟨_, ⟨kept', rfl, hp.nodup_iff.mpr hkn, fun v => hp.mem_iff.trans (hkm v), by rw [hp.length_eq]; exact hkl⟩, hm⟩

set_option maxRecDepth 100000 in
theorem rootRaw_hit (flt : ℕ → ℕ → ℕ → Bool) (e : ℕ) (hflt : fltOK flt e) (ws : List ℕ) (a b z : ℕ) (ka kb : Bool)
    (hn : ws.Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) (hz : z ∈ opsN a b)
    (fresh : z ∉ ws) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∃ c, goodKid e z a b ws ka kb c ∧ c ∈ outerK flt e 0 ws ws hiM [] [] := by
  exact outer_hit flt e 0 ws a b (goodKid e z a b ws ka kb) ws hiM [] [] ha hb hab accOK_nil
    (fun x y sk' rest' acc' hxy hp hk => by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact pair_cb flt hflt 0 x y z ws sk' rest' acc' ka kb hz (Nat.zero_le _) fresh hn (by simpa using hp) hk
          slack cut
      · obtain ⟨f1, hall⟩ := pair_cb flt hflt 0 x y z ws sk' rest' acc' kb ka (opsN_swap hz) (Nat.zero_le _)
          fresh hn (by simpa using hp) hk (by omega) (cut_swap cut)
        exact ⟨f1, fun r hr => by
          obtain ⟨c, hq, hc⟩ := hall r hr
          exact ⟨c, goodKid_swap hq, hc⟩⟩)

set_option maxRecDepth 100000 in
theorem kidsRoot_hit (e : ℕ) (ws : List ℕ) (a b z : ℕ) (ka kb : Bool) (hn : ws.Nodup)
    (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) (hz : z ∈ opsN a b)
    (fresh : z ∉ ws) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∃ c, goodKid e z a b ws ka kb c ∧ c ∈ kidsRoot e ws := by
  have key : ∃ flt : ℕ → ℕ → ℕ → Bool, fltOK flt e ∧ kidsRoot e ws = canonMap (outerK flt e 0 ws ws hiM [] []) := by
    cases e with
    | zero => exact ⟨flt0, flt0_OK, rfl⟩
    | succ e1 => exact ⟨fltT, fltT_OK _, rfl⟩
  obtain ⟨flt, hflt, hk⟩ := key
  rw [hk]
  obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := rootRaw_hit flt e hflt ws a b z ka kb hn ha hb hab hz fresh slack cut
  obtain ⟨kept', hp, hm⟩ := canonMap_hit _ _ _ _ hc
  exact ⟨_, ⟨kept', rfl, hp.nodup_iff.mpr hkn, fun v => hp.mem_iff.trans (hkm v), by rw [hp.length_eq]; exact hkl⟩, hm⟩

set_option maxRecDepth 100000 in
theorem isGoal_single (t : ℕ) (h : t = hiM ∨ t = fullM) : isGoal [t] = true := by
  change (Bool.rec (Nat.beq t fullM) true (Nat.beq t hiM) : Bool) = true
  rcases h with rfl | rfl
  · rw [Nat.beq_refl]
  · rw [Nat.beq_refl]; cases Nat.beq fullM hiM <;> rfl

set_option maxRecDepth 100000 in
theorem anyK_of_mem (f : ℕ → List ℕ → Bool) : ∀ (l : List (ℕ × List ℕ)) (c : ℕ × List ℕ), c ∈ l →
    f c.1 c.2 = true → anyK f l = true := by
  intro l
  induction l with
  | nil => intro c hc; simp at hc
  | cons d l ih =>
    intro c hc h
    change (Bool.rec (anyK f l) true (f d.1 d.2) : Bool) = true
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [h]
    · cases f d.1 d.2
      · exact ih c hc h
      · rfl

set_option maxRecDepth 100000 in
theorem node_complete (c t : ℕ) (ht : t = hiM ∨ t = fullM) (hD : ∀ i < nP, (sp t).testBit i = true) :
    ∀ (k : ℕ) (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (h : ℕ) (tl : List ℕ) (e : ℕ), tight t av L → normal av L →
      L.length ≤ k → (h :: tl).Nodup → (∀ v, v ∈ h :: tl ↔ v ∈ av ∧ used t L v) → e + (tl.length + 1) = k + 1 →
      (∀ g ∈ L.head?, g.1 = h ∨ g.2.1 = h ∨ h ≤ g.2.2) → node c k e (h :: tl) = true := by
  intro k
  induction k with
  | zero =>
    intro L av h tl e hti _ hl hn hm _ _
    have hL : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst hL
    have e1 := single_of hn ((hm t).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
    rw [e1]
    exact isGoal_single t ht
  | succ k ih =>
    intro L av h tl e hti hno hl hn hm he ho
    change (Bool.rec (Bool.rec false (anyK (node c k) (kids e (h :: tl))) (collOK c (h :: tl))) true
      (isGoal (h :: tl)) : Bool) = true
    cases hg : isGoal (h :: tl)
    · rw [coll_ok c t ht L av (h :: tl) hti.1 hm]
      change anyK (node c k) (kids e (h :: tl)) = true
      cases L with
      | nil =>
        have e1 := single_of hn ((hm t).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
        rw [e1, isGoal_single t ht] at hg
        exact absurd hg (by simp)
      | cons g L' =>
        obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child t hD av g L' (h :: tl) e k hti
          (by simpa using hl) hn hm (by simp only [List.length_cons]; omega)
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kids_hit e h tl g.1 g.2.1 g.2.2 ka kb hn ha hb hti.1.2.2.1
          hti.1.2.2.2.1 (ho g (by simp)) hz slack (fun kept hk => (hkept kept hk).1)
        apply anyK_of_mem _ _ _ hc
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        apply ih L' (insert g.2.2 av) g.2.2 kept _ (tight_tail hti) hno.2 (by simpa using hl) (hnd hkn) hmem
        · simp only [List.length_cons] at hkl
          omega
        · intro g2 hg2
          have nn := hno.1 g2 hg2
          cases L' with
          | nil => simp at hg2
          | cons g2' L'' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg2
            subst hg2
            have r := hti.1.2.2.2.2
            by_cases c1 : g2'.1 = g.2.2
            · exact Or.inl c1
            · by_cases c2 : g2'.2.1 = g.2.2
              · exact Or.inr (Or.inl c2)
              · right; right
                apply Nat.le_of_not_lt
                intro lt
                exact nn ⟨(Finset.mem_insert.mp r.1).resolve_left c1, (Finset.mem_insert.mp r.2.1).resolve_left c2, lt⟩
    · rfl

set_option maxRecDepth 100000 in
theorem root_complete (c t : ℕ) (ht : t = hiM ∨ t = fullM) (hD : ∀ i < nP, (sp t).testBit i = true)
    (k : ℕ) (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (ws : List ℕ) (e : ℕ) (hti : tight t av L) (hno : normal av L)
    (hl : L.length ≤ k + 1) (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used t L v)
    (he : e + ws.length = k + 2) : root c k e ws = true := by
  change (Bool.rec (anyK (node c k) (kidsRoot e ws)) true (isGoal ws) : Bool) = true
  cases hg : isGoal ws
  · change anyK (node c k) (kidsRoot e ws) = true
    cases L with
    | nil =>
      have e1 := single_of hn ((hm t).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
      rw [e1, isGoal_single t ht] at hg
      exact absurd hg (by simp)
    | cons g L' =>
      obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child t hD av g L' ws e k hti
        (by simpa using hl) hn hm he
      obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsRoot_hit e ws g.1 g.2.1 g.2.2 ka kb hn ha hb hti.1.2.2.1
        hti.1.2.2.2.1 hz slack (fun kept hk => (hkept kept hk).1)
      apply anyK_of_mem _ _ _ hc
      obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
      apply node_complete c t ht hD k L' (insert g.2.2 av) g.2.2 kept _ (tight_tail hti) hno.2 (by simpa using hl)
        (hnd hkn) hmem
      · omega
      · intro g2 hg2
        have nn := hno.1 g2 hg2
        cases L' with
        | nil => simp at hg2
        | cons g2' L'' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg2
          subst hg2
          have r := hti.1.2.2.2.2
          by_cases c1 : g2'.1 = g.2.2
          · exact Or.inl c1
          · by_cases c2 : g2'.2.1 = g.2.2
            · exact Or.inr (Or.inl c2)
            · right; right
              apply Nat.le_of_not_lt
              intro lt
              exact nn ⟨(Finset.mem_insert.mp r.1).resolve_left c1, (Finset.mem_insert.mp r.2.1).resolve_left c2, lt⟩
  · rfl

set_option maxRecDepth 100000 in
theorem searchN_complete (c t : ℕ) (ht : t = hiM ∨ t = fullM) (hD : ∀ i < nP, (sp t).testBit i = true)
    (k : ℕ) (inputs : List ℕ) (hn : inputs.Nodup) (L : List (ℕ × ℕ × ℕ)) (hr : run t inputs.toFinset L)
    (hl : L.length ≤ k + 1) : searchN c k inputs = true := by
  classical
  obtain ⟨L0, ht0, hl0⟩ := exists_tight hr
  obtain ⟨L1, l1, r1, n1⟩ := sort_normal t L0 _ ht0.1
  have ht1 : tight t inputs.toFinset L1 := ⟨r1, fun L' h' => l1 ▸ ht0.2 L' h'⟩
  let ws := inputs.filter (fun v => decide (used t L1 v))
  have hm : ∀ v, v ∈ ws ↔ v ∈ inputs.toFinset ∧ used t L1 v := by
    intro v; simp [ws]
  have hnd : ws.Nodup := hn.filter _
  have hc := frontier_card t L1 _ ws ht1 hnd (fun v hv => (hm v).mp hv)
  have hcut : cutFull ws = true := by
    have le : allM ≤ cutN ws ||| hiM := by
      apply ge_of_bits
      intro i hi
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases c : i < nP
      · left
        obtain ⟨w, hw, hu, hb⟩ := run_sep t (fun w => (sp w).testBit i = true) (hD i c)
          (fun a b z hz h => ops_sep i a b z hz h) L1 _ r1
        exact (cutN_bit ws i).mpr ⟨w, (hm w).mpr ⟨hw, hu⟩, hb⟩
      · exact Or.inr (hiM_bit i (by omega) hi)
    have z0 : Nat.sub allM (Nat.lor (cutN ws) hiM) = 0 := Nat.sub_eq_zero_of_le le
    unfold cutFull
    rw [z0]
    rfl
  have hroot := root_complete c t ht hD k L1 _ ws (k + 2 - ws.length) ht1 n1 (by omega) hnd hm (by omega)
  unfold searchN
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr List.filter_sublist,
    by simp [hcut, hroot]; omega⟩

set_option maxRecDepth 100000 in
theorem anyK_append_false (f : ℕ → List ℕ → Bool) : ∀ l1 l2 : List (ℕ × List ℕ), anyK f l1 = false →
    anyK f l2 = false → anyK f (l1 ++ l2) = false := by
  intro l1
  induction l1 with
  | nil => intro l2 _ h2; exact h2
  | cons d l1 ih =>
    intro l2 h1 h2
    change (Bool.rec (anyK f l1) true (f d.1 d.2) : Bool) = false at h1
    change (Bool.rec (anyK f (l1 ++ l2)) true (f d.1 d.2) : Bool) = false
    cases hd : f d.1 d.2
    · rw [hd] at h1
      exact ih l2 h1 h2
    · rw [hd] at h1
      exact absurd h1 (by simp)

set_option maxRecDepth 100000 in
theorem chainK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (i d j : ℕ) (hj : i + d = j)
    (h1 : anyK f ((l.drop i).take d) = false) (h2 : anyK f (l.drop j) = false) : anyK f (l.drop i) = false := by
  subst hj
  have h := anyK_append_false f ((l.drop i).take d) ((l.drop i).drop d) h1 (by rw [List.drop_drop]; exact h2)
  rwa [List.take_append_drop] at h

set_option maxRecDepth 100000 in
theorem startK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (h : anyK f (l.drop 0) = false) :
    anyK f l = false := by
  simpa using h

set_option maxRecDepth 100000 in
theorem takeOneK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (h : f (hdK l).1 (hdK l).2 = false) :
    anyK f (l.take 1) = false := by
  cases l with
  | nil => rfl
  | cons c l =>
    change f c.1 c.2 = false at h
    change (Bool.rec false true (f c.1 c.2) : Bool) = false
    rw [h]

set_option maxRecDepth 100000 in
theorem node_split (c k e : ℕ) (ws : List ℕ) (hg : isGoal ws = false) (h : anyK (node c k) (kids e ws) = false) :
    node c (k + 1) e ws = false := by
  change (Bool.rec (Bool.rec false (anyK (node c k) (kids e ws)) (collOK c ws)) true (isGoal ws) : Bool) = false
  rw [hg, h]
  cases collOK c ws <;> rfl

set_option maxRecDepth 100000 in
theorem root_split (c k e : ℕ) (ws : List ℕ) (hg : isGoal ws = false) (h : anyK (node c k) (kidsRoot e ws) = false) :
    root c k e ws = false := by
  change (Bool.rec (anyK (node c k) (kidsRoot e ws)) true (isGoal ws) : Bool) = false
  rw [hg]
  exact h

set_option maxRecDepth 100000 in
theorem toNat_ops (a b z : W) (hz : z ∈ ops a b) : z.toNat ∈ opsN a.toNat b.toNat := by
  have e : ∀ x y : W, x &&& ~~~y = x ^^^ (x &&& y) := by
    intro x y
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hz
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false]
  rcases hz with rfl | rfl | rfl | rfl
  · exact Or.inl (BitVec.toNat_and a b)
  · exact Or.inr (Or.inl (BitVec.toNat_or a b))
  · right; right; left
    rw [e, BitVec.toNat_xor, BitVec.toNat_and]; rfl
  · right; right; right
    rw [e, BitVec.toNat_xor, BitVec.toNat_and, Nat.and_comm]; rfl

set_option maxRecDepth 100000 in
theorem run_of_build (t : W) : ∀ (k : ℕ) (av : Finset W), build basicOps t k av →
    ∃ L : List (ℕ × ℕ × ℕ), L.length ≤ k ∧ run t.toNat (av.image BitVec.toNat) L := by
  intro k
  induction k with
  | zero => intro av h; exact ⟨[], Nat.le_refl _, Finset.mem_image_of_mem _ h⟩
  | succ k ih =>
    intro av h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨L, hl, hr⟩ := ih av skip
      exact ⟨L, by omega, hr⟩
    · obtain ⟨L, hl, hr⟩ := ih _ tail
      rw [Finset.image_insert] at hr
      exact ⟨(a.toNat, b.toNat, z.toNat) :: L, by simp only [List.length_cons]; omega,
        Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, fun e => hab (BitVec.eq_of_toNat_eq e),
        toNat_ops a b z (List.mem_toFinset.mp hz), hr⟩

set_option maxRecDepth 100000 in
theorem low_bits (x : ℕ) (h : Nat.land x fullM = fullM) : ∀ i < nP, x.testBit i = true := by
  intro i hi
  have e := congrArg (fun y => Nat.testBit y i) h
  change (x &&& (2 ^ nP - 1)).testBit i = (2 ^ nP - 1).testBit i at e
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at e
  simpa [hi] using e

end Fast

theorem goal_hi : goal.toNat = hiM := by
  decide +kernel

theorem goal_lo : (~~~goal).toNat = fullM := by
  decide +kernel

theorem sep_hi : Nat.land (sp hiM) fullM = fullM := by
  decide +kernel

theorem sep_lo : Nat.land (sp fullM) fullM = fullM := by
  decide +kernel

theorem countEqual (gs : List Gate) : binaryCost gs=(gs.map PEqualNP.Outside.V_meta_125071__k13_aux.Restriction.fee).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with | mk op ports =>
      cases op <;> simp [binaryCost,isBinary,PEqualNP.Outside.V_meta_125071__k13_aux.Restriction.fee,List.filter_cons] at ih ⊢ <;> omega

theorem rejectsShort (k : ℕ) (raw bank : List W)
    (allowed : ∀ u∈raw,holds bank.toFinset u) (different : (bank.map BitVec.toNat).Nodup)
    (dead : searchN 1 k (bank.map BitVec.toNat)=false)
    (D : Circuit) (fan : FanInTwo D)
    (actual : ∀ j : Fin 62,D.eval (raw.map (bit j))=bit j (~~~goal)) :
    k+2≤PEqualNP.Outside.V_meta_125071__k13_aux.Restriction.binaryCount D := by
  have lg : ∀ g∈D.gates,legal g := by
    intro g hg; obtain ⟨op,len⟩:=fan g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using op,len⟩
  obtain ⟨target,e,st⟩:=compile D.gates D.output lg raw bank.toFinset allowed actual
  obtain ⟨L,len,trace⟩:=run_of_build target (binaryCost D.gates) bank.toFinset st
  have image : bank.toFinset.image BitVec.toNat=(bank.map BitVec.toNat).toFinset := by ext i;simp
  rw [image] at trace
  have hit : target.toNat=hiM ∨ target.toNat=fullM := by
    rcases e with rfl|rfl
    · exact Or.inl goal_hi
    · exact Or.inr goal_lo
  have sep : ∀ i<nP,(sp target.toNat).testBit i=true := by
    rcases hit with a|a
    · rw [a];exact low_bits _ sep_hi
    · rw [a];exact low_bits _ sep_lo
  by_contra! tooSmall
  have costs : binaryCost D.gates=PEqualNP.Outside.V_meta_125071__k13_aux.Restriction.binaryCount D :=countEqual _
  have yes:=searchN_complete 1 target.toNat hit sep k _ different L trace (by omega)
  rw [dead] at yes
  contradiction

end PEqualNP.Outside.V_meta_125071__k13_aux.Arithmetic

namespace PEqualNP.Outside.V_meta_125071__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents Restriction
def graph (i j : Fin 6) := (688348853 : ℕ).testBit (6*i.val+j.val)
def rowType : Fin 6 → ℕ := ![53,58,53,1,41,0]
def colType : Fin 6 → ℕ := ![29,2,5,18,7,23]
def rowMask : Fin 8 → ℕ := ![0,1,2,4,5,8,16,32]
def colMask : Fin 7 → ℕ := ![0,1,2,4,8,16,32]
abbrev inClass (r : Fin 8) (c : Fin 7) (i : Fin 12) : Prop :=
  if i.val<6 then (rowMask r).testBit i.val=false else (colMask c).testBit (i.val-6)=false
def available (r : Fin 8) (c : Fin 7) : Finset (Fin 12) := Finset.univ.filter (inClass r c)
def choice : Fin 8 → Fin 7 → Fin 7 := ![![0,0,1,1,0,0,1],![0,0,1,1,0,0,1],![0,0,1,1,0,0,1],![5,6,5,5,5,5,6],![2,2,2,2,2,5,2],![0,0,1,1,0,0,1],![0,0,1,1,0,0,1],![0,0,3,3,0,0,4]]
def selected : Fin 7 → Fin 36 → Fin 6 × Fin 6 := ![![(0,0),(1,0),(3,0),(4,0),(5,0),(0,3),(1,3),(3,3),(4,3),(5,3),(0,4),(1,4),(3,4),(4,4),(5,4),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],![(0,0),(1,0),(3,0),(4,0),(0,1),(1,1),(3,1),(4,1),(0,2),(1,2),(3,2),(4,2),(0,5),(1,5),(3,5),(4,5),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],![(0,0),(1,0),(4,0),(0,1),(1,1),(4,1),(0,2),(1,2),(4,2),(0,3),(1,3),(4,3),(0,5),(1,5),(4,5),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],![(0,0),(1,0),(4,0),(5,0),(0,1),(1,1),(4,1),(5,1),(0,2),(1,2),(4,2),(5,2),(0,3),(1,3),(4,3),(5,3),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],![(5,5),(0,5),(1,5),(2,5),(3,5),(4,5),(5,0),(0,0),(1,0),(2,0),(3,0),(4,0),(5,1),(0,1),(1,1),(2,1),(3,1),(4,1),(5,2),(0,2),(1,2),(2,2),(3,2),(4,2),(5,3),(0,3),(1,3),(2,3),(3,3),(4,3),(5,4),(0,4),(1,4),(2,4),(3,4),(4,4)],![(0,1),(1,1),(2,1),(4,1),(0,2),(1,2),(2,2),(4,2),(0,3),(1,3),(2,3),(4,3),(0,4),(1,4),(2,4),(4,4),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)],![(1,0),(2,0),(3,0),(4,0),(1,1),(2,1),(3,1),(4,1),(1,2),(2,2),(3,2),(4,2),(1,5),(2,5),(3,5),(4,5),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0)]]
def omitted : Fin 7 → Finset ℕ := ![{},{},{0,2},{},{5,11},{},{}]
def skipped (t : Fin 7) (i : ℕ) : Bool := decide (i∈omitted t)
def raw (t : Fin 7) (i : ℕ) (p : Fin 36) := if skipped t i then false else
  (oneEach (selected t p).1 (selected t p).2).getD i false
def physical (t : Fin 7) := (List.range 12).map (raw t)
def keys : Fin 7 → List ℕ := ![[0, 1, 3, 4, 5, 6, 9, 10],[0, 1, 3, 4, 6, 7, 8, 11],[1, 4, 6, 7, 8, 9, 11],[0, 1, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10],[0, 1, 2, 4, 7, 8, 9, 10],[1, 2, 3, 4, 6, 7, 8, 11]]
def roots (t : Fin 7) := (keys t).map (raw t)
def target (t : Fin 7) (p : Fin 36) := graph (selected t p).1 (selected t p).2
def paid : Fin 7 → Finset (Fin 12) := ![{2,7,8,11},{2,5,9,10},{3,5,10},{2,3,10,11},{},{3,5,6,11},{0,5,9,10}]
def cap : Fin 7 → ℕ := ![6,6,7,6,10,6,6]
def SmallCases : Prop := ∀ (t : Fin 7) (D : Circuit),FanInTwo D →
  (∀ p : Fin 36,D.eval ((roots t).map (fun x=>x p))=target t p) → cap t+1≤binaryCount D
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coverOK : ∀ (r : Fin 8) (c : Fin 7),(available r c).card≤11 →
  (∀ i : Fin 12,inClass r c i → skipped (choice r c) i.val=false) ∧
  (∀ i∈paid (choice r c),inClass r c i) := by decide +kernel
end PEqualNP.Outside.V_meta_125071__k13_aux

namespace PEqualNP.Outside.V_meta_125071__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents Restriction
theorem readsEither (C : Circuit) (rep : Represents graph C) (a b : Fin 6 × Fin 6) (i j : ℕ)
    (diff : graph a.1 a.2 ≠ graph b.1 b.2)
    (equal : ∀ k : Fin 12, k.val≠i → k.val≠j →
      (oneEach a.1 a.2).getD k.val false=(oneEach b.1 b.2).getD k.val false) :
    i∈support 12 C ∨ j∈support 12 C := by
  classical
  by_contra! absent
  apply diff
  rw [←rep a.1 a.2,←rep b.1 b.2]
  have la : (oneEach a.1 a.2).length=12 := by simp [oneEach]
  have lb : (oneEach b.1 b.2).length=12 := by simp [oneEach]
  apply eval_compare Eq C 12 _ _ la lb (fun g _ => preserves_eq g)
  intro k hk
  by_cases lt : k<12
  · exact equal ⟨k,lt⟩ (fun e => absent.1 (e ▸ hk)) (fun e => absent.2 (e ▸ hk))
  · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOptions : ∀ b : Fin 6 → Bool,(∀ i j,rowType i≠rowType j → b i=true ∨ b j=true) →
    ∃ r : Fin 8,∀ i,b i=true ↔ (rowMask r).testBit i.val=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem colOptions : ∀ b : Fin 6 → Bool,(∀ i j,colType i≠colType j → b i=true ∨ b j=true) →
    ∃ c : Fin 7,∀ i,b i=true ↔ (colMask c).testBit i.val=false := by decide +kernel

theorem classify (C : Circuit) (rep : Represents graph C) :
    ∃ (r : Fin 8) (c : Fin 7),∀ i : Fin 12,i.val∈support 12 C ↔ inClass r c i := by
  classical
  have dr : ∀ i j : Fin 6,rowType i≠rowType j → ∃ k : Fin 6,graph i k≠graph j k := by decide +kernel
  have dc : ∀ i j : Fin 6,colType i≠colType j → ∃ k : Fin 6,graph k i≠graph k j := by decide +kernel
  have er : ∀ i j c : Fin 6,∀ k : Fin 12,k.val≠i.val → k.val≠j.val →
      (oneEach i c).getD k.val false=(oneEach j c).getD k.val false := by decide +kernel
  have ec : ∀ i j r : Fin 6,∀ k : Fin 12,k.val≠6+i.val → k.val≠6+j.val →
      (oneEach r i).getD k.val false=(oneEach r j).getD k.val false := by decide +kernel
  obtain ⟨r,rows⟩:=rowOptions (fun i=>decide (i.val∈support 12 C)) (by
    intro i j ne;obtain ⟨k,d⟩:=dr i j ne
    simpa only [decide_eq_true_eq] using readsEither C rep (i,k) (j,k) i.val j.val d (er i j k))
  obtain ⟨c,cols⟩:=colOptions (fun i=>decide (6+i.val∈support 12 C)) (by
    intro i j ne;obtain ⟨k,d⟩:=dc i j ne
    simpa only [decide_eq_true_eq] using readsEither C rep (k,i) (k,j) (6+i.val) (6+j.val) d (ec i j k))
  refine ⟨r,c,?_⟩;intro i
  by_cases h:i.val<6
  · simpa only [inClass,ite_eq_left h,decide_eq_true_eq] using rows ⟨i.val,h⟩
  · let j : Fin 6:=⟨i.val-6,by have:=i.isLt;omega⟩
    have ix : 6+j.val=i.val:=by change 6+(i.val-6)=i.val;omega
    have test:=cols j
    simpa only [inClass,ite_eq_right h,decide_eq_true_eq,ix,j] using test
end PEqualNP.Outside.V_meta_125071__k13_aux

namespace PEqualNP.Outside.V_meta_125071__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents Restriction
set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem smallFloor (tiny : SmallCases) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents graph C)
    (t : Fin 7) (skipUsed : ∀ i : Fin 12,i.val∈support 12 C → skipped t i.val=false)
    (paidUsed : ∀ i : Fin 12,i∈paid t → i.val∈support 12 C) : 11≤binaryCount C := by
  classical
  have equalInputs : ∀ (k : Fin 7) (p : Fin 36) (i : Fin 12),skipped k i.val=false →
      (atRow (physical k) p).getD i.val false=(oneEach (selected k p).1 (selected k p).2).getD i.val false := by decide +kernel
  have run : Computes (physical t) (target t) C := by
    intro p
    have lenA : (atRow (physical t) p).length=12 := by simp [atRow,physical]
    have lenB : (oneEach (selected t p).1 (selected t p).2).length=12 := by simp [oneEach]
    change C.eval (atRow (physical t) p)=graph (selected t p).1 (selected t p).2
    rw [←rep]
    apply eval_compare Eq C 12 _ _ lenA lenB (fun g _ => preserves_eq g)
    intro i used
    by_cases hi : i<12
    · exact equalInputs t p ⟨i,hi⟩ (skipUsed ⟨i,hi⟩ used)
    · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
  have notConstant : ∀ k : Fin 7,∃ p q : Fin 36,target k p≠target k q := by decide +kernel
  have nc : ¬ Fixed (target t) := by
    rintro ⟨b,all⟩
    obtain ⟨p,q,ne⟩:=notConstant t
    exact ne ((all p).trans (all q).symm)
  have covered : ∀ (k : Fin 7) (i : Fin 12),(∃ b : Bool,∀ p,raw k i.val p=b) ∨
      ∃ j : Fin (keys k).length,∀ p,raw k i.val p=raw k ((keys k).get j) p := by decide +kernel
  have avail : ∀ x∈physical t,Supplied (roots t).toFinset x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    rcases covered t ⟨i,List.mem_range.mp hi⟩ with off|⟨j,eq⟩
    · exact Or.inl off
    · right
      rw [show raw t i=raw t ((keys t).get j) from funext eq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩)
  obtain ⟨D,dFan,_,loss,count,out⟩:=contract_output (roots t) (physical t) C (target t) fan run nc avail
  have small:=tiny t D dFan out
  have bound : ∀ k : Fin 7,∀ i∈paid k,skipped k i.val=false ∧ ∃ b : Bool,∀ p,readCol (physical k) i.val p=b := by decide +kernel
  have included : (paid t).image Fin.val ⊆ constWires (physical t) (support 12 C) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨paidUsed j hj,(bound t j hj).2⟩
  have card: ((paid t).image Fin.val).card=(paid t).card := Finset.card_image_of_injective _ Fin.val_injective
  have cost: (paid t).card≤mass (physical t) (support 12 C) := by
    rw [←card]; exact Finset.card_le_card included
  have sum : ∀ k : Fin 7,(paid k).card+cap k+1=11 := by decide +kernel
  have l : (physical t).length=12 := by simp [physical]
  rw [l] at loss
  have total:=sum t
  omega
theorem totalFloor (tiny : SmallCases) (D : Circuit) (fan : FanInTwo D) (rep : Represents graph D) :
    11≤binaryCount D := by
  classical
  obtain ⟨r,c,classes⟩:=classify D rep
  by_cases short:(available r c).card≤11
  · obtain ⟨skip,hit⟩:=coverOK r c short
    exact smallFloor tiny D fan rep (choice r c) (fun i h=>skip i ((classes i).mp h)) (fun i hi=>(classes i).mpr (hit i hi))
  · have sub : (available r c).image Fin.val ⊆ support 12 D := by
      intro i hi;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
      exact (classes j).mpr (Finset.mem_filter.mp hj).2
    have le:=Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at le
    have fit:=support_bound 12 D (fun g hg=>(fan g hg).2)
    omega
end PEqualNP.Outside.V_meta_125071__k13_aux

namespace PEqualNP.Outside.V_meta_125071__k13_aux.Check0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_125071__k13_aux.Arithmetic
def inputs : List W := [BitVec.ofNat 62 0x4340400990843,BitVec.ofNat 62 0x1141009a20b090,BitVec.ofNat 62 0x3b22002804060004,BitVec.ofNat 62 0xc0024061404728,BitVec.ofNat 62 0x408889300000000,BitVec.ofNat 62 0x11c182a4070f0f,BitVec.ofNat 62 0x1426341c59606030,BitVec.ofNat 62 0x2bc80a61029890c0]
def starting : List W := [BitVec.ofNat 62 0x3ffbcbfbff66f7bc,BitVec.ofNat 62 0x1141009a20b090,BitVec.ofNat 62 0x3b22002804060004,BitVec.ofNat 62 0xc0024061404728,BitVec.ofNat 62 0x408889300000000,BitVec.ofNat 62 0x3fee3e7d5bf8f0f0,BitVec.ofNat 62 0x1426341c59606030,BitVec.ofNat 62 0x2bc80a61029890c0]
def order (k : Fin 62) : Fin 36 := Fin.ofNat 36 (([0, 0, 2, 3, 6, 8, 10, 11, 3, 3, 3, 0, 11, 6, 8, 11, 0, 2, 2, 10, 10, 6, 8, 10, 8, 11, 2, 6, 6, 3, 8, 1, 14, 4, 5, 7, 9, 12, 13, 4, 1, 13, 5, 14, 5, 5, 1, 4, 1, 7, 5, 14, 1, 7, 13, 13, 12, 12, 9, 12, 7, 12] : List ℕ).getD k.val 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supply : ∀ x∈inputs,holds starting.toFinset x := by
  intro x hx
  simp only [inputs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3ffbcbfbff66f7bc,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1141009a20b090,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3b22002804060004,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0xc0024061404728,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x408889300000000,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3fee3e7d5bf8f0f0,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1426341c59606030,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x2bc80a61029890c0,by decide +kernel,?_⟩;left;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveInputs : ∀ k : Fin 62, inputs.map (bit k)=(roots 0).map (fun a=>a (order k)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveTarget : ∀ k : Fin 62, target 0 (order k)=bit k (~~~goal) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : searchN 1 5 (starting.map BitVec.toNat)=false := by decide +kernel
theorem result (D : Circuit) (fan : FanInTwo D)
    (ev : ∀ p : Fin 36,D.eval ((roots 0).map (fun f=>f p))=target 0 p) : cap 0+1≤Restriction.binaryCount D := by
  apply rejectsShort 5 inputs starting supply (by decide +kernel) excluded D fan
  intro k;rw [haveInputs,ev,haveTarget]
end PEqualNP.Outside.V_meta_125071__k13_aux.Check0

namespace PEqualNP.Outside.V_meta_125071__k13_aux.Check1
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_125071__k13_aux.Arithmetic
def inputs : List W := [BitVec.ofNat 62 0x10228140686131,BitVec.ofNat 62 0x2c40c4089a011c48,BitVec.ofNat 62 0x11a5085221028002,BitVec.ofNat 62 0x20a112404940284,BitVec.ofNat 62 0x2040c400a192c207,BitVec.ofNat 62 0x10122b8708001c08,BitVec.ofNat 62 0xe29103800602010,BitVec.ofNat 62 0x1840040560d01e0]
def starting : List W := [BitVec.ofNat 62 0x3fefdd7ebf979ece,BitVec.ofNat 62 0x2c40c4089a011c48,BitVec.ofNat 62 0x11a5085221028002,BitVec.ofNat 62 0x20a112404940284,BitVec.ofNat 62 0x1fbf3bff5e6d3df8,BitVec.ofNat 62 0x10122b8708001c08,BitVec.ofNat 62 0xe29103800602010,BitVec.ofNat 62 0x1840040560d01e0]
def order (k : Fin 62) : Fin 36 := Fin.ofNat 36 (([0, 2, 3, 5, 8, 12, 13, 15, 12, 3, 5, 5, 5, 8, 0, 2, 13, 2, 15, 12, 3, 8, 8, 3, 2, 13, 15, 5, 13, 2, 12, 1, 4, 6, 7, 9, 10, 11, 14, 4, 7, 4, 1, 6, 11, 4, 1, 1, 10, 7, 14, 11, 4, 10, 1, 14, 14, 11, 9, 9, 6, 1] : List ℕ).getD k.val 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supply : ∀ x∈inputs,holds starting.toFinset x := by
  intro x hx
  simp only [inputs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3fefdd7ebf979ece,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x2c40c4089a011c48,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x11a5085221028002,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x20a112404940284,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1fbf3bff5e6d3df8,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x10122b8708001c08,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0xe29103800602010,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1840040560d01e0,by decide +kernel,?_⟩;left;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveInputs : ∀ k : Fin 62, inputs.map (bit k)=(roots 1).map (fun a=>a (order k)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveTarget : ∀ k : Fin 62, target 1 (order k)=bit k (~~~goal) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : searchN 1 5 (starting.map BitVec.toNat)=false := by decide +kernel
theorem result (D : Circuit) (fan : FanInTwo D)
    (ev : ∀ p : Fin 36,D.eval ((roots 1).map (fun f=>f p))=target 1 p) : cap 1+1≤Restriction.binaryCount D := by
  apply rejectsShort 5 inputs starting supply (by decide +kernel) excluded D fan
  intro k;rw [haveInputs,ev,haveTarget]
end PEqualNP.Outside.V_meta_125071__k13_aux.Check1

namespace PEqualNP.Outside.V_meta_125071__k13_aux.Check2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_125071__k13_aux.Arithmetic
def inputs : List W := [BitVec.ofNat 62 0x121e04e8c4380694,BitVec.ofNat 62 0x60780600c4f122,BitVec.ofNat 62 0x20a00e08304a003,BitVec.ofNat 62 0x4a0990340300204,BitVec.ofNat 62 0x1054640c18000808,BitVec.ofNat 62 0x2901021004005430,BitVec.ofNat 62 0x20cb01c0]
def starting : List W := [BitVec.ofNat 62 0x121e04e8c4380694,BitVec.ofNat 62 0x60780600c4f122,BitVec.ofNat 62 0x3df5ff1f7cfb5ffc,BitVec.ofNat 62 0x4a0990340300204,BitVec.ofNat 62 0x1054640c18000808,BitVec.ofNat 62 0x2901021004005430,BitVec.ofNat 62 0x20cb01c0]
def order (k : Fin 62) : Fin 36 := Fin.ofNat 36 (([0, 2, 4, 6, 10, 11, 12, 13, 14, 4, 10, 6, 11, 2, 11, 2, 12, 12, 2, 13, 4, 4, 14, 14, 0, 0, 10, 6, 6, 12, 4, 1, 3, 5, 8, 7, 9, 1, 1, 1, 3, 9, 7, 5, 5, 8, 8, 3, 9, 1, 7, 1, 7, 5, 8, 3, 9, 1, 3, 9, 7, 9] : List ℕ).getD k.val 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supply : ∀ x∈inputs,holds starting.toFinset x := by
  intro x hx
  simp only [inputs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x121e04e8c4380694,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x60780600c4f122,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3df5ff1f7cfb5ffc,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x4a0990340300204,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1054640c18000808,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x2901021004005430,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x20cb01c0,by decide +kernel,?_⟩;left;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveInputs : ∀ k : Fin 62, inputs.map (bit k)=(roots 2).map (fun a=>a (order k)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveTarget : ∀ k : Fin 62, target 2 (order k)=bit k (~~~goal) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : searchN 1 6 (starting.map BitVec.toNat)=false := by decide +kernel
theorem result (D : Circuit) (fan : FanInTwo D)
    (ev : ∀ p : Fin 36,D.eval ((roots 2).map (fun f=>f p))=target 2 p) : cap 2+1≤Restriction.binaryCount D := by
  apply rejectsShort 6 inputs starting supply (by decide +kernel) excluded D fan
  intro k;rw [haveInputs,ev,haveTarget]
end PEqualNP.Outside.V_meta_125071__k13_aux.Check2

namespace PEqualNP.Outside.V_meta_125071__k13_aux.Check3
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_125071__k13_aux.Arithmetic
def inputs : List W := [BitVec.ofNat 62 0x21220241c30609f,BitVec.ofNat 62 0x20611300c2830d40,BitVec.ofNat 62 0x1880c841214c9220,BitVec.ofNat 62 0x50c049a00000000,BitVec.ofNat 62 0x4600210a960003f,BitVec.ofNat 62 0x1210c4e000030c40,BitVec.ofNat 62 0x2889190314106080,BitVec.ofNat 62 0x106200c428c9300]
def starting : List W := [BitVec.ofNat 62 0x3deddfdbe3cf9f60,BitVec.ofNat 62 0x20611300c2830d40,BitVec.ofNat 62 0x1880c841214c9220,BitVec.ofNat 62 0x50c049a00000000,BitVec.ofNat 62 0x3b9ffdef569fffc0,BitVec.ofNat 62 0x1210c4e000030c40,BitVec.ofNat 62 0x2889190314106080,BitVec.ofNat 62 0x106200c428c9300]
def order (k : Fin 62) : Fin 36 := Fin.ofNat 36 (([0, 0, 0, 0, 0, 2, 5, 8, 13, 14, 5, 5, 14, 8, 8, 14, 5, 5, 14, 14, 8, 0, 2, 13, 2, 13, 8, 0, 8, 2, 13, 1, 10, 11, 12, 15, 3, 4, 6, 7, 9, 1, 7, 10, 9, 12, 6, 6, 9, 12, 15, 11, 4, 1, 1, 10, 15, 4, 3, 10, 6, 9] : List ℕ).getD k.val 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supply : ∀ x∈inputs,holds starting.toFinset x := by
  intro x hx
  simp only [inputs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3deddfdbe3cf9f60,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x20611300c2830d40,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1880c841214c9220,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x50c049a00000000,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3b9ffdef569fffc0,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1210c4e000030c40,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x2889190314106080,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x106200c428c9300,by decide +kernel,?_⟩;left;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveInputs : ∀ k : Fin 62, inputs.map (bit k)=(roots 3).map (fun a=>a (order k)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveTarget : ∀ k : Fin 62, target 3 (order k)=bit k (~~~goal) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : searchN 1 5 (starting.map BitVec.toNat)=false := by decide +kernel
theorem result (D : Circuit) (fan : FanInTwo D)
    (ev : ∀ p : Fin 36,D.eval ((roots 3).map (fun f=>f p))=target 3 p) : cap 3+1≤Restriction.binaryCount D := by
  apply rejectsShort 5 inputs starting supply (by decide +kernel) excluded D fan
  intro k;rw [haveInputs,ev,haveTarget]
end PEqualNP.Outside.V_meta_125071__k13_aux.Check3

namespace PEqualNP.Outside.V_meta_125071__k13_aux.Check4
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_125071__k13_aux.Arithmetic
def inputs : List W := [BitVec.ofNat 62 0x30091081f,BitVec.ofNat 62 0x60022480e0,BitVec.ofNat 62 0x90200029421100,BitVec.ofNat 62 0x822440810002000,BitVec.ofNat 62 0x2004820044084600,BitVec.ofNat 62 0x1000102030007800,BitVec.ofNat 62 0x2180e80102008000,BitVec.ofNat 62 0x47004000830000,BitVec.ofNat 62 0x2380002040c0000,BitVec.ofNat 62 0x400020c08700000]
def starting : List W := [BitVec.ofNat 62 0x3ffffffcff6ef7e0,BitVec.ofNat 62 0x60022480e0,BitVec.ofNat 62 0x90200029421100,BitVec.ofNat 62 0x822440810002000,BitVec.ofNat 62 0x2004820044084600,BitVec.ofNat 62 0x1000102030007800,BitVec.ofNat 62 0x2180e80102008000,BitVec.ofNat 62 0x47004000830000,BitVec.ofNat 62 0x2380002040c0000,BitVec.ofNat 62 0x400020c08700000]
def order (k : Fin 62) : Fin 36 := Fin.ofNat 36 (([1, 1, 1, 1, 1, 2, 2, 2, 3, 5, 5, 7, 9, 10, 11, 14, 19, 21, 26, 29, 31, 32, 33, 19, 3, 14, 29, 33, 10, 9, 5, 0, 13, 25, 30, 34, 0, 8, 20, 0, 0, 35, 4, 12, 6, 15, 16, 17, 18, 22, 23, 24, 27, 28, 18, 15, 12, 24, 30, 4, 6, 17] : List ℕ).getD k.val 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supply : ∀ x∈inputs,holds starting.toFinset x := by
  intro x hx
  simp only [inputs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3ffffffcff6ef7e0,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x60022480e0,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x90200029421100,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x822440810002000,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x2004820044084600,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1000102030007800,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x2180e80102008000,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x47004000830000,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x2380002040c0000,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x400020c08700000,by decide +kernel,?_⟩;left;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveInputs : ∀ k : Fin 62, inputs.map (bit k)=(roots 4).map (fun a=>a (order k)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveTarget : ∀ k : Fin 62, target 4 (order k)=bit k (~~~goal) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : searchN 1 9 (starting.map BitVec.toNat)=false := by decide +kernel
theorem result (D : Circuit) (fan : FanInTwo D)
    (ev : ∀ p : Fin 36,D.eval ((roots 4).map (fun f=>f p))=target 4 p) : cap 4+1≤Restriction.binaryCount D := by
  apply rejectsShort 9 inputs starting supply (by decide +kernel) excluded D fan
  intro k;rw [haveInputs,ev,haveTarget]
end PEqualNP.Outside.V_meta_125071__k13_aux.Check4

namespace PEqualNP.Outside.V_meta_125071__k13_aux.Check5
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_125071__k13_aux.Arithmetic
def inputs : List W := [BitVec.ofNat 62 0x22059091c00922,BitVec.ofNat 62 0x258000444183249,BitVec.ofNat 62 0x1017a210822c484,BitVec.ofNat 62 0x3c84804a22050010,BitVec.ofNat 62 0x1024528384082001,BitVec.ofNat 62 0xe58000c18a04d06,BitVec.ofNat 62 0x1032d3022051218,BitVec.ofNat 62 0x20808040415280e0]
def starting : List W := [BitVec.ofNat 62 0x22059091c00922,BitVec.ofNat 62 0x3da7fffbbbe7cdb6,BitVec.ofNat 62 0x1017a210822c484,BitVec.ofNat 62 0x3c84804a22050010,BitVec.ofNat 62 0x2fdbad7c7bf7dffe,BitVec.ofNat 62 0xe58000c18a04d06,BitVec.ofNat 62 0x1032d3022051218,BitVec.ofNat 62 0x20808040415280e0]
def order (k : Fin 62) : Fin 36 := Fin.ofNat 36 (([1, 4, 6, 9, 11, 12, 13, 14, 4, 9, 6, 4, 9, 1, 6, 14, 11, 14, 11, 1, 13, 6, 12, 4, 12, 11, 1, 6, 4, 11, 13, 0, 2, 3, 5, 7, 8, 10, 15, 0, 8, 2, 8, 10, 2, 10, 2, 15, 10, 8, 3, 5, 5, 0, 5, 15, 10, 5, 7, 7, 3, 15] : List ℕ).getD k.val 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supply : ∀ x∈inputs,holds starting.toFinset x := by
  intro x hx
  simp only [inputs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x22059091c00922,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3da7fffbbbe7cdb6,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1017a210822c484,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3c84804a22050010,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x2fdbad7c7bf7dffe,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0xe58000c18a04d06,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1032d3022051218,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x20808040415280e0,by decide +kernel,?_⟩;left;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveInputs : ∀ k : Fin 62, inputs.map (bit k)=(roots 5).map (fun a=>a (order k)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveTarget : ∀ k : Fin 62, target 5 (order k)=bit k (~~~goal) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : searchN 1 5 (starting.map BitVec.toNat)=false := by decide +kernel
theorem result (D : Circuit) (fan : FanInTwo D)
    (ev : ∀ p : Fin 36,D.eval ((roots 5).map (fun f=>f p))=target 5 p) : cap 5+1≤Restriction.binaryCount D := by
  apply rejectsShort 5 inputs starting supply (by decide +kernel) excluded D fan
  intro k;rw [haveInputs,ev,haveTarget]
end PEqualNP.Outside.V_meta_125071__k13_aux.Check5

namespace PEqualNP.Outside.V_meta_125071__k13_aux.Check6
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_125071__k13_aux.Arithmetic
def inputs : List W := [BitVec.ofNat 62 0xc800c888b011528,BitVec.ofNat 62 0x30a0001045c2051,BitVec.ofNat 62 0x1030b25270204002,BitVec.ofNat 62 0x2045412400828a84,BitVec.ofNat 62 0x8800480f4224a07,BitVec.ofNat 62 0x130a430702001508,BitVec.ofNat 62 0x24453838000c2010,BitVec.ofNat 62 0x30804009d180e0]
def starting : List W := [BitVec.ofNat 62 0xc800c888b011528,BitVec.ofNat 62 0x3cf5fffefba3dfae,BitVec.ofNat 62 0x1030b25270204002,BitVec.ofNat 62 0x2045412400828a84,BitVec.ofNat 62 0x377ffb7f0bddb5f8,BitVec.ofNat 62 0x130a430702001508,BitVec.ofNat 62 0x24453838000c2010,BitVec.ofNat 62 0x30804009d180e0]
def order (k : Fin 62) : Fin 36 := Fin.ofNat 36 (([1, 2, 3, 4, 9, 12, 13, 15, 4, 3, 4, 3, 4, 9, 2, 15, 12, 3, 9, 9, 13, 2, 13, 15, 12, 4, 1, 12, 2, 2, 2, 0, 5, 6, 7, 8, 10, 11, 14, 0, 7, 6, 0, 8, 10, 10, 7, 14, 11, 5, 11, 5, 14, 14, 11, 0, 5, 5, 8, 0, 6, 11] : List ℕ).getD k.val 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supply : ∀ x∈inputs,holds starting.toFinset x := by
  intro x hx
  simp only [inputs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0xc800c888b011528,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x3cf5fffefba3dfae,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x1030b25270204002,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x2045412400828a84,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x377ffb7f0bddb5f8,by decide +kernel,?_⟩;right;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x130a430702001508,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x24453838000c2010,by decide +kernel,?_⟩;left;decide +kernel
  · subst x;right;right;refine ⟨BitVec.ofNat 62 0x30804009d180e0,by decide +kernel,?_⟩;left;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveInputs : ∀ k : Fin 62, inputs.map (bit k)=(roots 6).map (fun a=>a (order k)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem haveTarget : ∀ k : Fin 62, target 6 (order k)=bit k (~~~goal) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : searchN 1 5 (starting.map BitVec.toNat)=false := by decide +kernel
theorem result (D : Circuit) (fan : FanInTwo D)
    (ev : ∀ p : Fin 36,D.eval ((roots 6).map (fun f=>f p))=target 6 p) : cap 6+1≤Restriction.binaryCount D := by
  apply rejectsShort 5 inputs starting supply (by decide +kernel) excluded D fan
  intro k;rw [haveInputs,ev,haveTarget]
end PEqualNP.Outside.V_meta_125071__k13_aux.Check6

namespace PEqualNP.Outside.V_meta_125071__k13_aux
theorem numbers : SmallCases := by
  intro t;fin_cases t
  · exact Check0.result
  · exact Check1.result
  · exact Check2.result
  · exact Check3.result
  · exact Check4.result
  · exact Check5.result
  · exact Check6.result
end PEqualNP.Outside.V_meta_125071__k13_aux

namespace PEqualNP.Outside.V_meta_125071__k13_aux.Previous
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (_ : Bool) (a b : ℕ) : Prop := R a = 0 ∨ R b = 0
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := Or.symm h
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := Or.inl rfl
def gkey (ra rb : ℕ) (d : Bool) : ℕ :=
  bif Nat.ble ra rb then ra * 32 + rb * 2 + (bif d then 1 else 0)
  else rb * 32 + ra * 2 + (bif d then 1 else 0)
lemma gkey_comm (ra rb : ℕ) (d : Bool) : gkey ra rb d = gkey rb ra d := by
  unfold gkey
  cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble rb ra
  · have : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
    have : ra < rb := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
    omega
  · simp
  · simp
  · have : ra = rb := le_antisymm (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
    subst this; simp
lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool} (ha : ra ≤ 12) (hb : rb ≤ 12) (ha' : ra' ≤ 12) (hb' : rb' ≤ 12)
    (he : gkey ra rb d = gkey ra' rb' d') : d = d' ∧ ((ra = ra' ∧ rb = rb') ∨ (ra = rb' ∧ rb = ra')) := by
  unfold gkey at he
  cases d <;> cases d' <;> cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble ra' rb' <;>
    simp only [h1, h2, Bool.cond_true, Bool.cond_false] at he
  all_goals first
    | (have q1 := Nat.le_of_ble_eq_true h1; have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
       have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    | (have q1 := Nat.le_of_ble_eq_true h1
       have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
       refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
       have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
       refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | omega
inductive LiveL (R : ℕ → ℕ) (lb : ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveL R lb m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : LiveL R lb m T k t (insert (a ^^^ m) U) →
      LiveL R lb m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → (R a = 0 ∨ R b = 0 ∨ lb ≤ gkey (R a) (R b) d) →
      LiveL R lb m T k t (insert (op d a b) U) → LiveL R lb m T (k + 1) t (insert a (insert b U))
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q u : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q u S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q u (insert (a ^^^ m) S) → Sol R m T (q + 1) (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q u (insert (op d a b) S) → Sol R m T (q + 1) u S
lemma Sol.mono {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∀ {q' u' : ℕ} {S' : Set ℕ}, q ≤ q' → u ≤ u' → S ⊆ S' → Sol R m T q' u' S' := by
  induction h with
  | done h => intro q' u' S' _ _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, u' = v + 1 := ⟨u' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) hu (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q u S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) : Sol Z0 m T q u S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma LiveL.rel {R : ℕ → ℕ} {lb lb' m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) (hle : lb' ≤ lb) :
    LiveL R lb' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun hh => le_trans hle hh)) ih
lemma LiveL.toZ0 {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
lemma LiveL.ofZ0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live Z0 m T k t S) : LiveL R 0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih
lemma LiveL.ofR {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveL R lb m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hal.imp id Or.inl) ih
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∃ k ≤ q, ∃ t ≤ u, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q u S h => exact ⟨0, by omega, 0, by omega, {T}, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, by omega, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q u S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, ht, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q t (C m S)
lemma Un.sol {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) (u + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) u (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl (Nat.le_succ t) fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → t = t2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk ht2
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl (by omega) fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk, ← ht2]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl (by omega) fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (u + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) : Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q t (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, (hu.kill hn hc hs).mono le_rfl (Nat.le_succ t) subset_rfl⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q 0 (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 677
def AA : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 60) 0x7fffbfffdfffeff) 60) 0xff7fffbfffdfffe) 60) 0xffff7fffbfffdff) 60) 0xfeffff7fffbfffd) 60) 0xfffeffff7fffbff) 60) 0xfdfffefffff7fff) 60) 0xfbffffdffffefff) 60) 0xff7ffffbffffdff) 60) 0xffefffff7ffffbf) 60) 0xfffdffffefffff7) 60) 0xffffbffffdffffe)
def HX : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000008000 60) 0x40000200001000) 60) 0x8000040000200) 60) 0x1000008000040) 60) 0x200001000008) 60) 0x40000200000)
def HY : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000 60) 0x800040002000100) 60) 0x8000400020001) 60) 0x80004000200) 60) 0x10000800040002) 60) 0x100008000400) 60) 0x20000000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def rawTst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def feasible (d : Bool) (l e : Nat) (v : List W) : Bool :=
  Nat.ble v.length e && Nat.beq (cov d l v) l
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec false (rawTst d l e v F) (feasible d l e v)
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun k t _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
def pairO (lb : Nat) (h : Nat → W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r true)) a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.ble lb (gkey a.r c.r true)))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r false)) a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.ble lb (gkey a.r c.r false)))) c) a
def nodeO (lb : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f1 (h nl))) xs) (go (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (fun nl => mid (f nl) m g e (Nat.pred n) z v)
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun k t _ _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(0, 21), (21, 42), (42, 63), (63, 84), (84, 105), (105, 126), (126, 147), (147, 168), (168, 189), (189, 210), (210, 231), (231, 252), (252, 273), (273, 294), (294, 315), (315, 336)]
def segsY : List (ℕ × ℕ) := [(336, 353), (353, 370), (370, 387), (387, 404), (404, 421), (421, 438), (438, 455), (455, 472), (472, 489), (489, 506), (506, 523), (523, 540), (540, 557), (557, 574), (574, 591), (591, 608), (608, 625), (625, 642), (642, 659), (659, 676)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q t (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma nodeO_eq (lb : ℕ) (f : ℕ → ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO lb f d l m g e n z v go = go (pairO lb (fun nl => modeF n e (mid (f nl) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma pairO_false {lb : ℕ} {h : ℕ → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pairO lb h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) (hlb : lb ≤ gkey a.r c.r d') :
    h (gkey a.r c.r d' + 1) a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pairO, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hb := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hb, Bool.cond_true] at h1; exact h1
  · rw [hb, Bool.cond_true] at hp; exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma feasible_of_live {k k' t z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    feasible (pos' t) l (k + 1 - t) v = true := by
  have hl := hm.1
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  have hsz := hm.size
  have hcard := hs.rep.card
  have hle : v.length ≤ k + 1 - t := by omega
  simp only [feasible, Nat.ble_eq_true_of_le hle, hcov, Bool.and_self]
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    simp only [tst, feasible_of_live X hs hm hk]
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound_core {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k t b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ ((hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol).mono le_rfl (Nat.le_succ t) subset_rfl)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X → PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X → Bool) → List PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma nodeO_bi {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X → PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X → Bool) → List PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hlb : ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → lb ≤ gkey a.r c.r d')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO lb f d l m g e n z v go = false) :
    ∃ a c, a ∈ v ∧ c ∈ v ∧ a.s = x ∧ c.s = y ∧ ∃ z' r, f (gkey a.r c.r d' + 1) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have hlb' := hlb a c ha hc rfl rfl
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pairO_false h d' hlb')
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · have hlb2 : lb ≤ gkey c.r a.r d' := by rw [gkey_comm]; exact hlb'
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pairO_false h d' hlb2)
    rw [gkey_comm] at h1
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t z v S h hs _ k' hk hm
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs hm hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k t Q := hl.sol.mono le_rfl le_rfl hQ
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {m T lb k t : ℕ} {S : Finset ℕ} (hl : LiveL R lb m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨
    ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lb ≤ gkey (R a) (R b) d ∧ Bi Z0 d a b S S1 ∧
      LiveL R (gkey (R a) (R b) d + 1) m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.toZ0.sol.mono le_rfl (Nat.le_succ t) fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hlb, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy, hlb,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.toZ0.sol.mono le_rfl le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hlb_xy, ⟨hxy, V, e1, rfl, _⟩, hl1⟩
    · by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
          rcases hal0 with h' | h' | h'
          · exact absurd h' hW.1
          · exact absurd h' hW.2
          · exact h'
        refine Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, LiveL.ofR h⟩
      · have har : Al R d0 a b := by
          by_contra hc; simp only [Al, not_or] at hc; exact hW hc
        exact Or.inl (.bi hab har h)
    · have swap_xy : ∀ (hal_next : R a = 0 ∨ R b = 0 ∨ gkey (R x) (R y) d + 1 ≤ gkey (R a) (R b) d0),
          ∃ k1 d1 a1 b1 S1', k0 + 1 + 1 = k1 + 1 ∧ R a1 ≠ 0 ∧ R b1 ≠ 0 ∧ lb ≤ gkey (R a1) (R b1) d1 ∧ Bi Z0 d1 a1 b1 (insert a (insert b U)) S1' ∧
            LiveL R (gkey (R a1) (R b1) d1 + 1) m T k1 t S1' := by
        intro hal_next
        set o := op d0 a b with ho
        have nx : x ≠ o := fun e => hx (e ▸ hfR)
        have ny : y ≠ o := fun e => hy (e ▸ hfR)
        have hmV : o ∈ V := by
          have : o ∈ insert x (insert y V) := by rw [← e1]; simp
          simp at this
          rcases this with h | h | h
          · exact absurd h.symm nx
          · exact absurd h.symm ny
          · exact h
        have eU : U = insert x (insert y (V.erase o)) := by
          ext z
          by_cases hz : z = o
          · subst hz
            simp [hfU, Ne.symm nx, Ne.symm ny]
          · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
            simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
            exact this
        refine ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hlb_xy,
          ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, al0 _ _ _⟩, ?_⟩
        · rw [eU]; ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
        · ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
        · refine .bi hab hal_next ?_
          have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
            rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
          rw [this]; exact hl1
      by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
          rcases hal0 with h' | h' | h'
          · exact absurd h' hW.1
          · exact absurd h' hW.2
          · exact h'
        rcases Nat.lt_trichotomy (gkey (R a) (R b) d0) (gkey (R x) (R y) d) with hlt | heq | hgt
        · refine Or.inr ⟨k0 + 1, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, ?_⟩
          rw [e1]
          exact .bi hxy (Or.inr (Or.inr (Nat.succ_le_of_lt hlt))) (hl1.rel (by omega))
        · exfalso
          obtain ⟨rfl, ⟨e1', e2'⟩ | ⟨e1', e2'⟩⟩ := gkey_inj (hRle a) (hRle b) (hRle x) (hRle y) heq
          · have e1a : a = x := hRinj a x hW.1 e1'
            have e2b : b = y := hRinj b y hW.2 e2'
            subst e1a e2b
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
          · have e1a : a = y := hRinj a y hW.1 e1'
            have e2b : b = x := hRinj b x hW.2 e2'
            subst e1a e2b
            rw [op_comm d0 b a] at hl1
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert b (insert a V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
        · exact Or.inr (swap_xy (Or.inr (Or.inr hgt)))
      · have har : R a = 0 ∨ R b = 0 := by
          by_contra hc; push Not at hc; exact hW hc
        exact Or.inr (swap_xy (har.imp id Or.inl))
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X → PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X → Bool) → List PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X → Bool,
      nodeO lb (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, ewa⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, ewb⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb (by rw [ewa, ewb]; exact hb.1) (by rw [hcod wa hwa, ewa]; exact ha) (by rw [hcod wb hwb, ewb]; exact hb')
    obtain ⟨a', c', ha', hc', ea', ec', z', r, hf, hst, hmem⟩ := nodeO_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.toZ0 hy) hb hl1.toZ0
      (fun w1 w2 hw1 hw2 ew1 ew2 => by
        obtain rfl := hs.rep.inj hw1 hwa (ew1.trans ewa.symm)
        obtain rfl := hs.rep.inj hw2 hwb (ew2.trans ewb.symm)
        rw [hcod w1 hw1, hcod w2 hw2, ewa, ewb]; exact hlb)
      (fun h xs hp w1 w2 hw1 hw2 ew1 ew2 hxs => by
        subst hxs
        obtain rfl := hs.rep.inj hw1 hwa (ew1.trans ewa.symm)
        obtain rfl := hs.rep.inj hw2 hwb (ew2.trans ewb.symm)
        exact hg2 h hp) hg1
    have hwa' : wa = a' := hs.rep.inj hwa ha' (ewa.trans ea'.symm)
    have hwb' : wb = c' := hs.rep.inj hwb hc' (ewb.trans ec'.symm)
    rw [← hwa', ← hwb', hcod wa hwa, hcod wb hwb, ewa, ewb] at hf
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ S1 hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t lb z v S h hs _ k' hk hl hmW
    have hm : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hRle hRinj ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X.s e))
end sound
def rawP : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffbff 60) 0xfc0000600003000) 60) 0x180000c0000600) 60) 0x30000180000c0) 60) 0x600003000018) 60) 0xc0000600003) 60) 0x180000c000f) 60) 0x78003c001e00) 60) 0xf00078003c001e) 60) 0xf00078003c00) 60) 0x1e000f00078003c) 60) 0x1e000f0007800) 60) 0x3c001e000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0xfffff7) 60) 0xffffbffffdffffe), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfffeffff0000000) 60) 0x180000c000) 60) 0x60000300001800) 60) 0xc000060000300) 60) 0x180000c000060) 60) 0x30000180000c) 60) 0x600003000f0) 60) 0x78003c001e000) 60) 0xf00078003c001e0) 60) 0xf00078003c001) 60) 0xe000f00078003c0) 60) 0x1e000f00078003) 60) 0xc001e0000000000) 60) 0x0) 60) 0x0) 60) 0xfffff7ffffbf) 60) 0xfffdffffe000000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffbfffc 60) 0x0) 60) 0x6000030000) 60) 0x180000c00006000) 60) 0x30000180000c00) 60) 0x6000030000180) 60) 0xc00006000030) 60) 0x180000c00f00) 60) 0x78003c001e000f) 60) 0x78003c001e00) 60) 0xf00078003c001e) 60) 0xf00078003c00) 60) 0x1e000f00078003c) 60) 0x1e00000000000) 60) 0xfff) 60) 0xff7ffffbffffdff) 60) 0xffe000000000000) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff7fffbfffdff 60) 0xfeffff000000000) 60) 0x0) 60) 0xf80007c0003) 60) 0xe0001f0000f8000) 60) 0x7c0003e0001f000) 60) 0xf80007c0003e00) 60) 0x1f0000f80007c0) 60) 0x3e0001f001000) 60) 0x80004000200010) 60) 0x800040002000) 60) 0x100008000400020) 60) 0x1000080004000) 60) 0x200010000800040) 60) 0x2000000000000) 60) 0x1ffffe000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffbfffdfffe 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x70000380001c) 60) 0xe0000700003) 60) 0x80001c0000e0000) 60) 0x70000380001c000) 60) 0xe0000700003800) 60) 0x1c0000e000e000) 60) 0x700038001c000e0) 60) 0x700038001c000) 60) 0xe000700038001c0) 60) 0xe000700038001) 60) 0xc000e0007000380) 60) 0x1c000fffff7fff) 60) 0xfbffffc00000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffeffff 60) 0x7fffbfffdfffeff) 60) 0xff0000000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x1f8000fc0007e0) 60) 0x3f0001f8000fc) 60) 0x7e0003f0001f) 60) 0x8000fc0007e0003) 60) 0xf0001f8000fc000) 60) 0x7e0003f00000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff 60) 0xff0000000000000) 60) 0x0) 60) 0x0) 60) 0xffff0000000) 60) 0x800804004020) 60) 0x20100100800804) 60) 0x4020020100100) 60) 0x800804004020020) 60) 0x100100800804004) 60) 0x20020100103101) 60) 0x18808c404620231) 60) 0x118808c4046202) 60) 0x310118808c40462) 60) 0x2310118808c404) 60) 0x6202310118808c4) 60) 0x46202000000000) 60) 0x3ffffdffffe000) 60) 0x1ff) 60) 0xffe000000000000) 60) 0x0) 60) 0x1ffffe), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffe00 60) 0x1fffe) 60) 0x0) 60) 0xffff00003fffc) 60) 0x3ff) 60) 0xfc110a208851044) 60) 0x28822144110a208) 60) 0x851044288221441) 60) 0x10a208851044288) 60) 0x22144110a208851) 60) 0x44288221440010) 60) 0x800040002000) 60) 0x100008000400020) 60) 0x1000080004000) 60) 0x200010000800040) 60) 0x2000100008000) 60) 0x400020000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x1ffffe000000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffc000000 60) 0x3fffc0000) 60) 0x1ff) 60) 0xfe0000000000001) 60) 0xfffe00000000000) 60) 0x2211011088088) 60) 0x440442202211011) 60) 0x88088440442202) 60) 0x211011088088440) 60) 0x442202211011088) 60) 0x88440442200202) 60) 0x10100808040402) 60) 0x20101008080404) 60) 0x20201010080804) 60) 0x40202010100808) 60) 0x40402020101008) 60) 0x80404000000000) 60) 0x0) 60) 0x3ffffc00) 60) 0x0) 60) 0x0) 60) 0x3ffffc00000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff80000000000 60) 0x0) 60) 0x3fffc00) 60) 0x7fff80000) 60) 0x7fff800) 60) 0x4024420122100) 60) 0x910804884024420) 60) 0x122100910804884) 60) 0x24420122100910) 60) 0x804884024420122) 60) 0x100910804884020) 60) 0x201010080804040) 60) 0x202010100808040) 60) 0x402020101008080) 60) 0x404020201010080) 60) 0x804040202010100) 60) 0x808040000007fff) 60) 0xf80000000000000) 60) 0x0) 60) 0x3f) 60) 0xfffc00000000000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 60) 0x0) 60) 0x7fff800000000) 60) 0x7fff8000000) 60) 0x0) 60) 0x0) 60) 0x8440042200211) 60) 0x1088008440042) 60) 0x200211001088008) 60) 0x440042200211001) 60) 0x88008440042200) 60) 0x211001088000444) 60) 0x22201110088804) 60) 0x440222011100888) 60) 0x44402220111008) 60) 0x880444022201110) 60) 0x88804440222011) 60) 0x100888000000000) 60) 0x0) 60) 0x7ffff80000000) 60) 0x7ffff80) 60) 0x7) 60) 0xffff80000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffe0000 60) 0x0) 60) 0x0) 60) 0xffff00000000000) 60) 0x0) 60) 0x0) 60) 0x10080080400402) 60) 0x2010010080080) 60) 0x400402002010010) 60) 0x80080400402002) 60) 0x10010080080400) 60) 0x402002010008888) 60) 0x444422221111088) 60) 0x884444222211110) 60) 0x888844442222111) 60) 0x108888444422221) 60) 0x111088884444222) 60) 0x211110fffff0000) 60) 0xfff) 60) 0xff0000000000000) 60) 0xfffff0000000) 60) 0xfffff0) 60) 0x0)]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 0
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := AA
def kz (Z : ℕ) : ℕ := (List.range 12).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)
def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1
lemma rIdxAux_bound (P : List ℕ) (m s k : ℕ) : rIdxAux P m s k = 0 ∨ (k ≤ rIdxAux P m s k ∧ rIdxAux P m s k < k + P.length) := by
  induction P generalizing k with
  | nil => simp [rIdxAux]
  | cons w ws ih =>
    unfold rIdxAux
    cases Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false, List.length_cons]
      rcases ih (k + 1) with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩
    · simp only [Bool.cond_true, List.length_cons]; exact Or.inr ⟨le_rfl, by omega⟩
lemma rIdxAux_inj (P : List ℕ) (m : ℕ) : ∀ {s s' k : ℕ}, 1 ≤ k → rIdxAux P m s k ≠ 0 → rIdxAux P m s k = rIdxAux P m s' k → s = s' := by
  induction P with
  | nil => intro s s' k _ h1; simp [rIdxAux] at h1
  | cons w ws ih =>
    intro s s' k hk h1 he
    unfold rIdxAux at h1 he
    cases c1 : Nat.beq (Nat.land w m) s <;> cases c2 : Nat.beq (Nat.land w m) s' <;> simp only [c1, c2, Bool.cond_true, Bool.cond_false] at h1 he
    · exact ih (by omega) h1 he
    · rcases rIdxAux_bound ws m s (k + 1) with h0 | ⟨hb, _⟩
      · exact absurd h0 h1
      · omega
    · rcases rIdxAux_bound ws m s' (k + 1) with h0 | ⟨hb, _⟩
      · rw [he] at h1; exact absurd h0 h1
      · omega
    · exact (Nat.eq_of_beq_eq_true c1).symm.trans (Nat.eq_of_beq_eq_true c2)
lemma rIdxAux_pos (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, 1 ≤ k → (∃ w ∈ P, w &&& m = s) → rIdxAux P m s k ≠ 0 := by
  induction P with
  | nil => rintro k _ ⟨w, hw, _⟩; simp at hw
  | cons w ws ih =>
    intro k hk ⟨w', hw', he⟩
    unfold rIdxAux
    cases c1 : Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false]
      refine ih (by omega) ⟨w', ?_, he⟩
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · rw [nl, he, Nat.beq_refl] at c1; simp at c1
      · exact hw'
    · simp only [Bool.cond_true]; omega
lemma rIdxAux_mem (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, rIdxAux P m s k ≠ 0 → ∃ w ∈ P, w &&& m = s := by
  induction P with
  | nil => intro k h; simp [rIdxAux] at h
  | cons w ws ih =>
    intro k h
    unfold rIdxAux at h
    cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
    · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 12 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 12 := rfl
    change rIdx m s < 1 + rawP.length at h; omega
lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
  rIdxAux_inj rawP m (by omega) hx he
lemma rIdx_iff (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s :=
  ⟨rIdxAux_mem rawP m s, rIdxAux_pos rawP m s (by omega)⟩
lemma rIdx_R (m : ℕ) : RR (rIdx m) := by
  intro d a b ha hb h; rcases h with h | h; exact ha h; exact hb h
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (m s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), rIdx m s⟩
lemma mkW_ok (P : List ℕ) (m s : ℕ) : WOk P (mkW P m s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun c h => Bool.rec false (h []) (Nat.beq c l))
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 181
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil =>
    intro c h hc hh r hr hcov
    obtain rfl := List.sublist_nil.1 hr
    have eq : c = l := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases hl : l.testBit i with
      | false =>
        cases hb : c.testBit i with
        | false => rfl
        | true => have bad := hc i hb; simp [hl] at bad
      | true =>
        rcases hcov i hl with good | bad
        · exact good
        · simp [cov] at bad
    simpa [anySub, eq] using hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P m (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P m (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P m (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P m (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hRle hRinj (K := K) (lb := 0) (f := look1 l m g K K) (look1_sound X hR hRle hRinj (K := K) K) hs hcod (un p0 hp0).1 hk (LiveL.ofZ0 hl) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg PEqualNP.Outside.V_meta_125071__k13_aux.Previous.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q 1 (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
lemma rIdx_WZ (Z : ℕ) : {x | rIdx (mz Z) x ≠ 0} = WZ [] Z := by
  ext x; simp only [Set.mem_setOf_eq, rIdx_iff, WZ, rawL, List.map_nil, List.append_nil]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < min L 2, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q 1 (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, ht1, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl ht1 hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl ht1 hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q t (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl ht1 (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ht1 ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hE0 : E = [] := by
    rcases hE with rfl | ⟨e, he, _⟩
    · rfl
    · simp [six] at he
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _ _
  have hcod : ∀ w ∈ v, w.r = rIdx (mz Z) w.s := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); rfl
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ, ← hE0] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ht1 ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 16 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range (min e.2 2)))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp [] e.1 e.2) (hb : ∀ e ∈ B, Imp [] e.1 e.2) : ∀ e ∈ A ++ B, Imp [] e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => Nat.beq p.1 t)).map Prod.snd
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 16 && (List.range (min L 2)).all (fun t => mFull (selT M t))
lemma imp_run {T : List (ℕ × ℕ)} {Z L : ℕ} (M : List (ℕ × ℕ × ℕ)) (hT : ∀ e ∈ T, Imp [] e.1 e.2) (hp : okP T Z L M = true) (h : M.all (okS T Z (L - 1)) = true) : Imp [] Z L := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (fun e he => hT e (List.mem_of_mem_filter he)) (Or.inr fun t ht => ⟨selT M t, hp.2 t ht, fun p hq => ?_⟩)
  simp only [selT, List.mem_map, List.mem_filter] at hq
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hq
  have h1 := List.all_eq_true.1 h q hq1
  have h2 : q.1 = t := Nat.eq_of_beq_eq_true hq2
  simp only [okS, Bool.not_eq_true'] at h1
  rw [← h2]; exact h1
lemma appS {T : List (ℕ × ℕ)} {Z K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (ha : A.all (okS T Z K) = true) (hb : B.all (okS T Z K) = true) : (A ++ B).all (okS T Z K) = true := by
  rw [List.all_append, ha, hb]; rfl
lemma one1 {Z L : ℕ} (h : Imp [] Z L) : ∀ e ∈ [(Z, L)], Imp [] e.1 e.2 := fun e he => by
  simp only [List.mem_singleton] at he; subst he; exact h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
def isNotOp : GateOp → Bool
  | .not => true
  | _ => false
def ncL (gs : List Gate) : ℕ := (gs.filter fun g => isNotOp g.op).length
lemma ncL_eq (C : Circuit) : ncL C.gates = PEqualNP.NotBracket.notCount C := by
  unfold ncL PEqualNP.NotBracket.notCount
  congr 1; apply List.filter_congr; intro g _; cases g.op <;> rfl
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length (ncL gs) S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length (ncL (g :: gs)) S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) (by unfold ncL; simp only [List.filter_cons]; split_ifs <;> simp) subset_rfl
    have go : Sol Z0 m T gs.length (ncL gs) (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: r =>
        have : ncL ({ op := GateOp.and, inputs := i :: j :: r } :: gs) = ncL gs := rfl
        rw [this]; exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: r =>
        have : ncL ({ op := GateOp.or, inputs := i :: j :: r } :: gs) = ncL gs := rfl
        rw [this]; exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: r =>
        have : ncL ({ op := GateOp.not, inputs := i :: r } :: gs) = ncL gs + 1 := rfl
        rw [this]; exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit

def inputs : List ℕ := rawP.map (· &&& mz 0)
def question (i j : Fin 6) : List Bool := PEqualNP.Represents.oneEach i j
def answer (i j : Fin 6) : Bool := (688348853 : ℕ).testBit (6 * i.val + j.val)
def pairedRows : ℕ := 0x238e38e38e38e38e38e38e38c08a28a28a28a28a28a28a28a202186186186186186186186184082082082082082082082082001f7df7df7df7df7df7df7df7c079e79e79e79e79e79e79e79e01c71c71c71c71c71c71c71c70069a69a69a69a69a69a69a69a0196596596596596596596596405d75d75d75d75d75d75d75d70165965965965965965965965805555555555555555555555550145145145145145145145145004d34d34d34d34d34d34d34d300f3cf3cf3cf3cf3cf3cf3cf3c034d34d34d34d34d34d34d34d0082082082082082082082082001861861861861861861861860030c30c30c30c30c30c30c30c00410410410410410410410410238a181f79c6995d65544cf3481830408e28607de71a6575955133cd2060c10238a181f79c6995d65544cf3481830408e28607de71a6575955133cd2060c10238a181f79c6995d65544cf3481830408e28607de71a6575955133cd2060c10238a181f79c6995d65544cf3481830408e28607de71a6575955133cd2060c10238a181f79c6995d65544cf3481830408e28607de71a6575955133cd2060c10238a181f79c6995d65544cf3481830408e28607de71a6575955133cd2060c10238a181f79c6995d65544cf3481830408e28607de71a6575955133cd2060c10238a181f79c6995d65544cf3481830408e28607de71a6575955133cd2060c100075b61245038c2ca24714408001d6d849140e30b2891c510200075b61245038c2ca24714408001d6d849140e30b2891c510200075b61245038c2ca24714408001d6d849140e30b2891c510200075b61245038c2ca24714408001d6d849140e30b2891c510200075b61245038c2ca24714408001d6d849140e30b2891c510200075b61245038c2ca24714408001d6d849140e30b2891c510200075b61245038c2ca24714408001d6d849140e30b2891c510200075b61245038c2ca24714408001d6d849140e30b2891c510200075b61245038c2ca24714408001d6d849140e30b2891c510200075b61245038c2ca24714408001d6d849140e30b2891c510200075d75d75d75d75d75d75d75d75d75d01b6db6db6db6db6db6db6db6db6db6c061861861861861861861861861861801249249249249249249249249249248045145145145145145145145145145101041041041041041041041041041040038e38e38e38e38e38e38e38e38e38e00c30c30c30c30c30c30c30c30c30c3002cb2cb2cb2cb2cb2cb2cb2cb2cb2cb00a28a28a28a28a28a28a28a28a28a2802492492492492492492492492492490071c71c71c71c71c71c71c71c71c71c0145145145145145145145145145145004104104104104104104104104104100082082082082082082082082082082000000000000000000000000000000000
def chosenPair (k : ℕ) : Fin 6 × Fin 6 :=
  let code := (pairedRows >>> (6 * k)) % 64
  (⟨(code / 6) % 6, Nat.mod_lt _ (by decide)⟩, ⟨code % 6, Nat.mod_lt _ (by decide)⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows : ∀ k : Fin 1354, (mz 0).testBit k.val = true →
    inputs.map (fun x => x.testBit k.val) = question (chosenPair k.val).1 (chosenPair k.val).2 ∧
      answer (chosenPair k.val).1 (chosenPair k.val).2 = (tz 0).testBit k.val := by decide +kernel

lemma onRows (D : Circuit) (fan : FanInTwo D) (hnot : PEqualNP.NotBracket.notCount D ≤ 1)
    (right : ∀ (i j : Fin 6), D.eval (question i j) = answer i j) :
    Sol Z0 (mz 0) (tz 0) D.size 1 (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gs, out⟩ := D
  have sub : ∀ x ∈ inputs, x &&& mz 0 = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [Nat.and_assoc, Nat.and_self]
  have initial : ∀ x ∈ inputs, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨w, by simpa [rawL] using hw, rfl⟩
  refine (ex_sol (mz 0) gs inputs _ initial (Or.inr (Set.mem_insert _ _))
    (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨out, ?_⟩).mono le_rfl (by simpa [ncL_eq ⟨gs, out⟩] using hnot) subset_rfl
  have outSub := getD_mem (S := {x | x &&& mz 0 = x}) (ex_sub (mz 0) sub (gs := gs))
    (by simp) out
  have targetSub : tz 0 &&& mz 0 = tz 0 := by simp [tz, nl, Nat.and_assoc]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases active : (mz 0).testBit k = true
  · have within : k < 1354 := by
      by_contra! large
      have small : mz 0 < 2 ^ 1354 := by decide +kernel
      have off := Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) large))
      simp [active] at off
    obtain ⟨hq, ha⟩ := rows ⟨k, within⟩ active
    rw [← getD_map, ex_bit (mz 0) active gs inputs fan, hq]
    exact (right (chosenPair k).1 (chosenPair k).2).trans ha
  · have off := Bool.eq_false_iff.mpr active
    have left := congrArg (fun n : ℕ => n.testBit k) outSub
    have rhs := congrArg (fun n : ℕ => n.testBit k) targetSub
    simp only [Nat.testBit_and, off, Bool.and_false] at left rhs
    exact left.symm.trans rhs

def refs2981 : List (Nat × Nat) := []
theorem refs2981ok : ∀ e∈refs2981, Imp [] e.1 e.2 := by
  simp [refs2981]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2981 : Imp [] 2981 4 := imp_okE (e:=(2981,4)) (E:=[]) (Q:=refs2981) (Or.inl rfl) (by decide +kernel) refs2981ok
def refs2985 : List (Nat × Nat) := []
theorem refs2985ok : ∀ e∈refs2985, Imp [] e.1 e.2 := by
  simp [refs2985]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2985 : Imp [] 2985 4 := imp_okE (e:=(2985,4)) (E:=[]) (Q:=refs2985) (Or.inl rfl) (by decide +kernel) refs2985ok
def refs2988 : List (Nat × Nat) := []
theorem refs2988ok : ∀ e∈refs2988, Imp [] e.1 e.2 := by
  simp [refs2988]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2988 : Imp [] 2988 4 := imp_okE (e:=(2988,4)) (E:=[]) (Q:=refs2988) (Or.inl rfl) (by decide +kernel) refs2988ok
def refs3305 : List (Nat × Nat) := []
theorem refs3305ok : ∀ e∈refs3305, Imp [] e.1 e.2 := by
  simp [refs3305]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3305 : Imp [] 3305 4 := imp_okE (e:=(3305,4)) (E:=[]) (Q:=refs3305) (Or.inl rfl) (by decide +kernel) refs3305ok
def refs3306 : List (Nat × Nat) := []
theorem refs3306ok : ∀ e∈refs3306, Imp [] e.1 e.2 := by
  simp [refs3306]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3306 : Imp [] 3306 4 := imp_okE (e:=(3306,4)) (E:=[]) (Q:=refs3306) (Or.inl rfl) (by decide +kernel) refs3306ok
def refs3308 : List (Nat × Nat) := []
theorem refs3308ok : ∀ e∈refs3308, Imp [] e.1 e.2 := by
  simp [refs3308]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3308 : Imp [] 3308 4 := imp_okE (e:=(3308,4)) (E:=[]) (Q:=refs3308) (Or.inl rfl) (by decide +kernel) refs3308ok
def refs3381 : List (Nat × Nat) := []
theorem refs3381ok : ∀ e∈refs3381, Imp [] e.1 e.2 := by
  simp [refs3381]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3381 : Imp [] 3381 4 := imp_okE (e:=(3381,4)) (E:=[]) (Q:=refs3381) (Or.inl rfl) (by decide +kernel) refs3381ok
def refs3385 : List (Nat × Nat) := []
theorem refs3385ok : ∀ e∈refs3385, Imp [] e.1 e.2 := by
  simp [refs3385]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3385 : Imp [] 3385 4 := imp_okE (e:=(3385,4)) (E:=[]) (Q:=refs3385) (Or.inl rfl) (by decide +kernel) refs3385ok
def refs3388 : List (Nat × Nat) := []
theorem refs3388ok : ∀ e∈refs3388, Imp [] e.1 e.2 := by
  simp [refs3388]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3388 : Imp [] 3388 4 := imp_okE (e:=(3388,4)) (E:=[]) (Q:=refs3388) (Or.inl rfl) (by decide +kernel) refs3388ok
def refs3505 : List (Nat × Nat) := []
theorem refs3505ok : ∀ e∈refs3505, Imp [] e.1 e.2 := by
  simp [refs3505]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3505 : Imp [] 3505 4 := imp_okE (e:=(3505,4)) (E:=[]) (Q:=refs3505) (Or.inl rfl) (by decide +kernel) refs3505ok
def refs3508 : List (Nat × Nat) := []
theorem refs3508ok : ∀ e∈refs3508, Imp [] e.1 e.2 := by
  simp [refs3508]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3508 : Imp [] 3508 4 := imp_okE (e:=(3508,4)) (E:=[]) (Q:=refs3508) (Or.inl rfl) (by decide +kernel) refs3508ok
def refs3512 : List (Nat × Nat) := []
theorem refs3512ok : ∀ e∈refs3512, Imp [] e.1 e.2 := by
  simp [refs3512]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3512 : Imp [] 3512 4 := imp_okE (e:=(3512,4)) (E:=[]) (Q:=refs3512) (Or.inl rfl) (by decide +kernel) refs3512ok
def refs3704 : List (Nat × Nat) := []
theorem refs3704ok : ∀ e∈refs3704, Imp [] e.1 e.2 := by
  simp [refs3704]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3704 : Imp [] 3704 4 := imp_okE (e:=(3704,4)) (E:=[]) (Q:=refs3704) (Or.inl rfl) (by decide +kernel) refs3704ok
def refs3877 : List (Nat × Nat) := []
theorem refs3877ok : ∀ e∈refs3877, Imp [] e.1 e.2 := by
  simp [refs3877]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3877 : Imp [] 3877 4 := imp_okE (e:=(3877,4)) (E:=[]) (Q:=refs3877) (Or.inl rfl) (by decide +kernel) refs3877ok
def refs3881 : List (Nat × Nat) := []
theorem refs3881ok : ∀ e∈refs3881, Imp [] e.1 e.2 := by
  simp [refs3881]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3881 : Imp [] 3881 4 := imp_okE (e:=(3881,4)) (E:=[]) (Q:=refs3881) (Or.inl rfl) (by decide +kernel) refs3881ok
def refs3884 : List (Nat × Nat) := []
theorem refs3884ok : ∀ e∈refs3884, Imp [] e.1 e.2 := by
  simp [refs3884]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3884 : Imp [] 3884 4 := imp_okE (e:=(3884,4)) (E:=[]) (Q:=refs3884) (Or.inl rfl) (by decide +kernel) refs3884ok
def refs3889 : List (Nat × Nat) := []
theorem refs3889ok : ∀ e∈refs3889, Imp [] e.1 e.2 := by
  simp [refs3889]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3889 : Imp [] 3889 4 := imp_okE (e:=(3889,4)) (E:=[]) (Q:=refs3889) (Or.inl rfl) (by decide +kernel) refs3889ok
def refs3892 : List (Nat × Nat) := []
theorem refs3892ok : ∀ e∈refs3892, Imp [] e.1 e.2 := by
  simp [refs3892]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3892 : Imp [] 3892 4 := imp_okE (e:=(3892,4)) (E:=[]) (Q:=refs3892) (Or.inl rfl) (by decide +kernel) refs3892ok
def refs235 : List (Nat × Nat) := []
theorem refs235ok : ∀ e∈refs235, Imp [] e.1 e.2 := by
  simp [refs235]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res235 : Imp [] 235 5 := imp_okE (e:=(235,5)) (E:=[]) (Q:=refs235) (Or.inl rfl) (by decide +kernel) refs235ok
def refs238 : List (Nat × Nat) := []
theorem refs238ok : ∀ e∈refs238, Imp [] e.1 e.2 := by
  simp [refs238]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res238 : Imp [] 238 5 := imp_okE (e:=(238,5)) (E:=[]) (Q:=refs238) (Or.inl rfl) (by decide +kernel) refs238ok
def refs483 : List (Nat × Nat) := []
theorem refs483ok : ∀ e∈refs483, Imp [] e.1 e.2 := by
  simp [refs483]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res483 : Imp [] 483 5 := imp_okE (e:=(483,5)) (E:=[]) (Q:=refs483) (Or.inl rfl) (by decide +kernel) refs483ok
def refs486 : List (Nat × Nat) := []
theorem refs486ok : ∀ e∈refs486, Imp [] e.1 e.2 := by
  simp [refs486]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res486 : Imp [] 486 5 := imp_okE (e:=(486,5)) (E:=[]) (Q:=refs486) (Or.inl rfl) (by decide +kernel) refs486ok
def refs490 : List (Nat × Nat) := []
theorem refs490ok : ∀ e∈refs490, Imp [] e.1 e.2 := by
  simp [refs490]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res490 : Imp [] 490 5 := imp_okE (e:=(490,5)) (E:=[]) (Q:=refs490) (Or.inl rfl) (by decide +kernel) refs490ok
def refs933 : List (Nat × Nat) := [(2981, 4)]
theorem refs933ok : ∀ e∈refs933, Imp [] e.1 e.2 := one1 res2981
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res933 : Imp [] 933 6 := imp_okE (e:=(933,6)) (E:=[]) (Q:=refs933) (Or.inl rfl) (by decide +kernel) refs933ok
def refs945 : List (Nat × Nat) := []
theorem refs945ok : ∀ e∈refs945, Imp [] e.1 e.2 := by
  simp [refs945]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res945 : Imp [] 945 5 := imp_okE (e:=(945,5)) (E:=[]) (Q:=refs945) (Or.inl rfl) (by decide +kernel) refs945ok
def refs948 : List (Nat × Nat) := []
theorem refs948ok : ∀ e∈refs948, Imp [] e.1 e.2 := by
  simp [refs948]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res948 : Imp [] 948 5 := imp_okE (e:=(948,5)) (E:=[]) (Q:=refs948) (Or.inl rfl) (by decide +kernel) refs948ok
def refs1209 : List (Nat × Nat) := []
theorem refs1209ok : ∀ e∈refs1209, Imp [] e.1 e.2 := by
  simp [refs1209]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1209 : Imp [] 1209 5 := imp_okE (e:=(1209,5)) (E:=[]) (Q:=refs1209) (Or.inl rfl) (by decide +kernel) refs1209ok
def refs1212 : List (Nat × Nat) := []
theorem refs1212ok : ∀ e∈refs1212, Imp [] e.1 e.2 := by
  simp [refs1212]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1212 : Imp [] 1212 5 := imp_okE (e:=(1212,5)) (E:=[]) (Q:=refs1212) (Or.inl rfl) (by decide +kernel) refs1212ok
def refs1244 : List (Nat × Nat) := []
theorem refs1244ok : ∀ e∈refs1244, Imp [] e.1 e.2 := by
  simp [refs1244]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1244 : Imp [] 1244 5 := imp_okE (e:=(1244,5)) (E:=[]) (Q:=refs1244) (Or.inl rfl) (by decide +kernel) refs1244ok
def refs1251 : List (Nat × Nat) := []
theorem refs1251ok : ∀ e∈refs1251, Imp [] e.1 e.2 := by
  simp [refs1251]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1251 : Imp [] 1251 5 := imp_okE (e:=(1251,5)) (E:=[]) (Q:=refs1251) (Or.inl rfl) (by decide +kernel) refs1251ok
def refs1254 : List (Nat × Nat) := []
theorem refs1254ok : ∀ e∈refs1254, Imp [] e.1 e.2 := by
  simp [refs1254]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1254 : Imp [] 1254 5 := imp_okE (e:=(1254,5)) (E:=[]) (Q:=refs1254) (Or.inl rfl) (by decide +kernel) refs1254ok
def refs1257 : List (Nat × Nat) := []
theorem refs1257ok : ∀ e∈refs1257, Imp [] e.1 e.2 := by
  simp [refs1257]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1257 : Imp [] 1257 5 := imp_okE (e:=(1257,5)) (E:=[]) (Q:=refs1257) (Or.inl rfl) (by decide +kernel) refs1257ok
def refs1258 : List (Nat × Nat) := []
theorem refs1258ok : ∀ e∈refs1258, Imp [] e.1 e.2 := by
  simp [refs1258]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1258 : Imp [] 1258 5 := imp_okE (e:=(1258,5)) (E:=[]) (Q:=refs1258) (Or.inl rfl) (by decide +kernel) refs1258ok
def refs1260 : List (Nat × Nat) := []
theorem refs1260ok : ∀ e∈refs1260, Imp [] e.1 e.2 := by
  simp [refs1260]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1260 : Imp [] 1260 5 := imp_okE (e:=(1260,5)) (E:=[]) (Q:=refs1260) (Or.inl rfl) (by decide +kernel) refs1260ok
def refs1265 : List (Nat × Nat) := []
theorem refs1265ok : ∀ e∈refs1265, Imp [] e.1 e.2 := by
  simp [refs1265]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1265 : Imp [] 1265 5 := imp_okE (e:=(1265,5)) (E:=[]) (Q:=refs1265) (Or.inl rfl) (by decide +kernel) refs1265ok
def refs1268 : List (Nat × Nat) := []
theorem refs1268ok : ∀ e∈refs1268, Imp [] e.1 e.2 := by
  simp [refs1268]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1268 : Imp [] 1268 5 := imp_okE (e:=(1268,5)) (E:=[]) (Q:=refs1268) (Or.inl rfl) (by decide +kernel) refs1268ok
def refs1272 : List (Nat × Nat) := []
theorem refs1272ok : ∀ e∈refs1272, Imp [] e.1 e.2 := by
  simp [refs1272]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1272 : Imp [] 1272 5 := imp_okE (e:=(1272,5)) (E:=[]) (Q:=refs1272) (Or.inl rfl) (by decide +kernel) refs1272ok
def refs1337 : List (Nat × Nat) := []
theorem refs1337ok : ∀ e∈refs1337, Imp [] e.1 e.2 := by
  simp [refs1337]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1337 : Imp [] 1337 5 := imp_okE (e:=(1337,5)) (E:=[]) (Q:=refs1337) (Or.inl rfl) (by decide +kernel) refs1337ok
def refs1340 : List (Nat × Nat) := []
theorem refs1340ok : ∀ e∈refs1340, Imp [] e.1 e.2 := by
  simp [refs1340]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1340 : Imp [] 1340 5 := imp_okE (e:=(1340,5)) (E:=[]) (Q:=refs1340) (Or.inl rfl) (by decide +kernel) refs1340ok
def refs1436 : List (Nat × Nat) := []
theorem refs1436ok : ∀ e∈refs1436, Imp [] e.1 e.2 := by
  simp [refs1436]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1436 : Imp [] 1436 5 := imp_okE (e:=(1436,5)) (E:=[]) (Q:=refs1436) (Or.inl rfl) (by decide +kernel) refs1436ok
def refs1445 : List (Nat × Nat) := []
theorem refs1445ok : ∀ e∈refs1445, Imp [] e.1 e.2 := by
  simp [refs1445]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1445 : Imp [] 1445 5 := imp_okE (e:=(1445,5)) (E:=[]) (Q:=refs1445) (Or.inl rfl) (by decide +kernel) refs1445ok
def refs1457 : List (Nat × Nat) := [(3505, 4)]
theorem refs1457ok : ∀ e∈refs1457, Imp [] e.1 e.2 := one1 res3505
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1457 : Imp [] 1457 6 := imp_okE (e:=(1457,6)) (E:=[]) (Q:=refs1457) (Or.inl rfl) (by decide +kernel) refs1457ok
def refs1460 : List (Nat × Nat) := [(3508, 4)]
theorem refs1460ok : ∀ e∈refs1460, Imp [] e.1 e.2 := one1 res3508
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1460 : Imp [] 1460 6 := imp_okE (e:=(1460,6)) (E:=[]) (Q:=refs1460) (Or.inl rfl) (by decide +kernel) refs1460ok
def refs1464 : List (Nat × Nat) := []
theorem refs1464ok : ∀ e∈refs1464, Imp [] e.1 e.2 := by
  simp [refs1464]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1464 : Imp [] 1464 5 := imp_okE (e:=(1464,5)) (E:=[]) (Q:=refs1464) (Or.inl rfl) (by decide +kernel) refs1464ok
def refs1628 : List (Nat × Nat) := []
theorem refs1628ok : ∀ e∈refs1628, Imp [] e.1 e.2 := by
  simp [refs1628]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1628 : Imp [] 1628 5 := imp_okE (e:=(1628,5)) (E:=[]) (Q:=refs1628) (Or.inl rfl) (by decide +kernel) refs1628ok
def refs1649 : List (Nat × Nat) := []
theorem refs1649ok : ∀ e∈refs1649, Imp [] e.1 e.2 := by
  simp [refs1649]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1649 : Imp [] 1649 5 := imp_okE (e:=(1649,5)) (E:=[]) (Q:=refs1649) (Or.inl rfl) (by decide +kernel) refs1649ok
def refs1652 : List (Nat × Nat) := []
theorem refs1652ok : ∀ e∈refs1652, Imp [] e.1 e.2 := by
  simp [refs1652]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1652 : Imp [] 1652 5 := imp_okE (e:=(1652,5)) (E:=[]) (Q:=refs1652) (Or.inl rfl) (by decide +kernel) refs1652ok
def refs1656 : List (Nat × Nat) := []
theorem refs1656ok : ∀ e∈refs1656, Imp [] e.1 e.2 := by
  simp [refs1656]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1656 : Imp [] 1656 5 := imp_okE (e:=(1656,5)) (E:=[]) (Q:=refs1656) (Or.inl rfl) (by decide +kernel) refs1656ok
def refs1701 : List (Nat × Nat) := []
theorem refs1701ok : ∀ e∈refs1701, Imp [] e.1 e.2 := by
  simp [refs1701]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1701 : Imp [] 1701 5 := imp_okE (e:=(1701,5)) (E:=[]) (Q:=refs1701) (Or.inl rfl) (by decide +kernel) refs1701ok
def refs1805 : List (Nat × Nat) := []
theorem refs1805ok : ∀ e∈refs1805, Imp [] e.1 e.2 := by
  simp [refs1805]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1805 : Imp [] 1805 5 := imp_okE (e:=(1805,5)) (E:=[]) (Q:=refs1805) (Or.inl rfl) (by decide +kernel) refs1805ok
def refs1820 : List (Nat × Nat) := []
theorem refs1820ok : ∀ e∈refs1820, Imp [] e.1 e.2 := by
  simp [refs1820]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1820 : Imp [] 1820 5 := imp_okE (e:=(1820,5)) (E:=[]) (Q:=refs1820) (Or.inl rfl) (by decide +kernel) refs1820ok
def refs1829 : List (Nat × Nat) := [(3877, 4)]
theorem refs1829ok : ∀ e∈refs1829, Imp [] e.1 e.2 := one1 res3877
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1829 : Imp [] 1829 6 := imp_okE (e:=(1829,6)) (E:=[]) (Q:=refs1829) (Or.inl rfl) (by decide +kernel) refs1829ok
def refs1833 : List (Nat × Nat) := []
theorem refs1833ok : ∀ e∈refs1833, Imp [] e.1 e.2 := by
  simp [refs1833]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1833 : Imp [] 1833 5 := imp_okE (e:=(1833,5)) (E:=[]) (Q:=refs1833) (Or.inl rfl) (by decide +kernel) refs1833ok
def refs1836 : List (Nat × Nat) := []
theorem refs1836ok : ∀ e∈refs1836, Imp [] e.1 e.2 := by
  simp [refs1836]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1836 : Imp [] 1836 5 := imp_okE (e:=(1836,5)) (E:=[]) (Q:=refs1836) (Or.inl rfl) (by decide +kernel) refs1836ok
def refs1841 : List (Nat × Nat) := [(3889, 4)]
theorem refs1841ok : ∀ e∈refs1841, Imp [] e.1 e.2 := one1 res3889
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1841 : Imp [] 1841 6 := imp_okE (e:=(1841,6)) (E:=[]) (Q:=refs1841) (Or.inl rfl) (by decide +kernel) refs1841ok
def refs1844 : List (Nat × Nat) := [(3892, 4)]
theorem refs1844ok : ∀ e∈refs1844, Imp [] e.1 e.2 := one1 res3892
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1844 : Imp [] 1844 6 := imp_okE (e:=(1844,6)) (E:=[]) (Q:=refs1844) (Or.inl rfl) (by decide +kernel) refs1844ok
def refs2281 : List (Nat × Nat) := [(3305, 4)]
theorem refs2281ok : ∀ e∈refs2281, Imp [] e.1 e.2 := one1 res3305
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2281 : Imp [] 2281 6 := imp_okE (e:=(2281,6)) (E:=[]) (Q:=refs2281) (Or.inl rfl) (by decide +kernel) refs2281ok
def refs2284 : List (Nat × Nat) := [(3308, 4)]
theorem refs2284ok : ∀ e∈refs2284, Imp [] e.1 e.2 := one1 res3308
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2284 : Imp [] 2284 6 := imp_okE (e:=(2284,6)) (E:=[]) (Q:=refs2284) (Or.inl rfl) (by decide +kernel) refs2284ok
def refs2296 : List (Nat × Nat) := []
theorem refs2296ok : ∀ e∈refs2296, Imp [] e.1 e.2 := by
  simp [refs2296]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2296 : Imp [] 2296 5 := imp_okE (e:=(2296,5)) (E:=[]) (Q:=refs2296) (Or.inl rfl) (by decide +kernel) refs2296ok
def refs2469 : List (Nat × Nat) := [(2981, 4)]
theorem refs2469ok : ∀ e∈refs2469, Imp [] e.1 e.2 := one1 res2981
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2469 : Imp [] 2469 6 := imp_okE (e:=(2469,6)) (E:=[]) (Q:=refs2469) (Or.inl rfl) (by decide +kernel) refs2469ok
def refs2473 : List (Nat × Nat) := [(2985, 4)]
theorem refs2473ok : ∀ e∈refs2473, Imp [] e.1 e.2 := one1 res2985
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2473 : Imp [] 2473 6 := imp_okE (e:=(2473,6)) (E:=[]) (Q:=refs2473) (Or.inl rfl) (by decide +kernel) refs2473ok
def refs2474 : List (Nat × Nat) := []
theorem refs2474ok : ∀ e∈refs2474, Imp [] e.1 e.2 := by
  simp [refs2474]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2474 : Imp [] 2474 5 := imp_okE (e:=(2474,5)) (E:=[]) (Q:=refs2474) (Or.inl rfl) (by decide +kernel) refs2474ok
def refs2476 : List (Nat × Nat) := [(2988, 4)]
theorem refs2476ok : ∀ e∈refs2476, Imp [] e.1 e.2 := one1 res2988
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2476 : Imp [] 2476 6 := imp_okE (e:=(2476,6)) (E:=[]) (Q:=refs2476) (Or.inl rfl) (by decide +kernel) refs2476ok
def refs2481 : List (Nat × Nat) := [(3505, 4)]
theorem refs2481ok : ∀ e∈refs2481, Imp [] e.1 e.2 := one1 res3505
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2481 : Imp [] 2481 6 := imp_okE (e:=(2481,6)) (E:=[]) (Q:=refs2481) (Or.inl rfl) (by decide +kernel) refs2481ok
def refs2484 : List (Nat × Nat) := [(3508, 4)]
theorem refs2484ok : ∀ e∈refs2484, Imp [] e.1 e.2 := one1 res3508
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2484 : Imp [] 2484 6 := imp_okE (e:=(2484,6)) (E:=[]) (Q:=refs2484) (Or.inl rfl) (by decide +kernel) refs2484ok
def refs2488 : List (Nat × Nat) := []
theorem refs2488ok : ∀ e∈refs2488, Imp [] e.1 e.2 := by
  simp [refs2488]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2488 : Imp [] 2488 5 := imp_okE (e:=(2488,5)) (E:=[]) (Q:=refs2488) (Or.inl rfl) (by decide +kernel) refs2488ok
def refs2536 : List (Nat × Nat) := []
theorem refs2536ok : ∀ e∈refs2536, Imp [] e.1 e.2 := by
  simp [refs2536]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2536 : Imp [] 2536 5 := imp_okE (e:=(2536,5)) (E:=[]) (Q:=refs2536) (Or.inl rfl) (by decide +kernel) refs2536ok
def refs2977 : List (Nat × Nat) := []
theorem refs2977ok : ∀ e∈refs2977, Imp [] e.1 e.2 := by
  simp [refs2977]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2977 : Imp [] 2977 5 := imp_okE (e:=(2977,5)) (E:=[]) (Q:=refs2977) (Or.inl rfl) (by decide +kernel) refs2977ok
def refs2980 : List (Nat × Nat) := []
theorem refs2980ok : ∀ e∈refs2980, Imp [] e.1 e.2 := by
  simp [refs2980]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2980 : Imp [] 2980 5 := imp_okE (e:=(2980,5)) (E:=[]) (Q:=refs2980) (Or.inl rfl) (by decide +kernel) refs2980ok
def refs3177 : List (Nat × Nat) := [(3305, 4)]
theorem refs3177ok : ∀ e∈refs3177, Imp [] e.1 e.2 := one1 res3305
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3177 : Imp [] 3177 6 := imp_okE (e:=(3177,6)) (E:=[]) (Q:=refs3177) (Or.inl rfl) (by decide +kernel) refs3177ok
def refs3180 : List (Nat × Nat) := [(3308, 4)]
theorem refs3180ok : ∀ e∈refs3180, Imp [] e.1 e.2 := one1 res3308
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3180 : Imp [] 3180 6 := imp_okE (e:=(3180,6)) (E:=[]) (Q:=refs3180) (Or.inl rfl) (by decide +kernel) refs3180ok
def refs3241 : List (Nat × Nat) := [(3305, 4)]
theorem refs3241ok : ∀ e∈refs3241, Imp [] e.1 e.2 := one1 res3305
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3241 : Imp [] 3241 6 := imp_okE (e:=(3241,6)) (E:=[]) (Q:=refs3241) (Or.inl rfl) (by decide +kernel) refs3241ok
def refs3242 : List (Nat × Nat) := []
theorem refs3242ok : ∀ e∈refs3242, Imp [] e.1 e.2 := by
  simp [refs3242]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3242 : Imp [] 3242 5 := imp_okE (e:=(3242,5)) (E:=[]) (Q:=refs3242) (Or.inl rfl) (by decide +kernel) refs3242ok
def refs3244 : List (Nat × Nat) := [(3308, 4)]
theorem refs3244ok : ∀ e∈refs3244, Imp [] e.1 e.2 := one1 res3308
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3244 : Imp [] 3244 6 := imp_okE (e:=(3244,6)) (E:=[]) (Q:=refs3244) (Or.inl rfl) (by decide +kernel) refs3244ok
def refs3249 : List (Nat × Nat) := [(3505, 4)]
theorem refs3249ok : ∀ e∈refs3249, Imp [] e.1 e.2 := one1 res3505
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3249 : Imp [] 3249 6 := imp_okE (e:=(3249,6)) (E:=[]) (Q:=refs3249) (Or.inl rfl) (by decide +kernel) refs3249ok
def refs3252 : List (Nat × Nat) := [(3508, 4)]
theorem refs3252ok : ∀ e∈refs3252, Imp [] e.1 e.2 := one1 res3508
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3252 : Imp [] 3252 6 := imp_okE (e:=(3252,6)) (E:=[]) (Q:=refs3252) (Or.inl rfl) (by decide +kernel) refs3252ok
def refs3304 : List (Nat × Nat) := []
theorem refs3304ok : ∀ e∈refs3304, Imp [] e.1 e.2 := by
  simp [refs3304]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3304 : Imp [] 3304 5 := imp_okE (e:=(3304,5)) (E:=[]) (Q:=refs3304) (Or.inl rfl) (by decide +kernel) refs3304ok
def refs3365 : List (Nat × Nat) := [(3877, 4)]
theorem refs3365ok : ∀ e∈refs3365, Imp [] e.1 e.2 := one1 res3877
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3365 : Imp [] 3365 6 := imp_okE (e:=(3365,6)) (E:=[]) (Q:=refs3365) (Or.inl rfl) (by decide +kernel) refs3365ok
def refs3369 : List (Nat × Nat) := [(3881, 4)]
theorem refs3369ok : ∀ e∈refs3369, Imp [] e.1 e.2 := one1 res3881
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3369 : Imp [] 3369 6 := imp_okE (e:=(3369,6)) (E:=[]) (Q:=refs3369) (Or.inl rfl) (by decide +kernel) refs3369ok
def refs3372 : List (Nat × Nat) := [(3884, 4)]
theorem refs3372ok : ∀ e∈refs3372, Imp [] e.1 e.2 := one1 res3884
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3372 : Imp [] 3372 6 := imp_okE (e:=(3372,6)) (E:=[]) (Q:=refs3372) (Or.inl rfl) (by decide +kernel) refs3372ok
def refs3489 : List (Nat × Nat) := []
theorem refs3489ok : ∀ e∈refs3489, Imp [] e.1 e.2 := by
  simp [refs3489]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3489 : Imp [] 3489 5 := imp_okE (e:=(3489,5)) (E:=[]) (Q:=refs3489) (Or.inl rfl) (by decide +kernel) refs3489ok
def refs3492 : List (Nat × Nat) := []
theorem refs3492ok : ∀ e∈refs3492, Imp [] e.1 e.2 := by
  simp [refs3492]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3492 : Imp [] 3492 5 := imp_okE (e:=(3492,5)) (E:=[]) (Q:=refs3492) (Or.inl rfl) (by decide +kernel) refs3492ok
def refs3625 : List (Nat × Nat) := [(3881, 4)]
theorem refs3625ok : ∀ e∈refs3625, Imp [] e.1 e.2 := one1 res3881
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3625 : Imp [] 3625 6 := imp_okE (e:=(3625,6)) (E:=[]) (Q:=refs3625) (Or.inl rfl) (by decide +kernel) refs3625ok
def refs3628 : List (Nat × Nat) := [(3884, 4)]
theorem refs3628ok : ∀ e∈refs3628, Imp [] e.1 e.2 := one1 res3884
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3628 : Imp [] 3628 6 := imp_okE (e:=(3628,6)) (E:=[]) (Q:=refs3628) (Or.inl rfl) (by decide +kernel) refs3628ok
def refs3633 : List (Nat × Nat) := [(3889, 4)]
theorem refs3633ok : ∀ e∈refs3633, Imp [] e.1 e.2 := one1 res3889
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3633 : Imp [] 3633 6 := imp_okE (e:=(3633,6)) (E:=[]) (Q:=refs3633) (Or.inl rfl) (by decide +kernel) refs3633ok
def refs3636 : List (Nat × Nat) := [(3892, 4)]
theorem refs3636ok : ∀ e∈refs3636, Imp [] e.1 e.2 := one1 res3892
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3636 : Imp [] 3636 6 := imp_okE (e:=(3636,6)) (E:=[]) (Q:=refs3636) (Or.inl rfl) (by decide +kernel) refs3636ok
def refs233 : List (Nat × Nat) := [(235, 5), (1257, 5), (2281, 6)]
theorem refs233ok : ∀ e∈refs233, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs233,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res235
  · exact res1257
  · exact res2281
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res233 : Imp [] 233 7 := imp_okE (e:=(233,7)) (E:=[]) (Q:=refs233) (Or.inl rfl) (by decide +kernel) refs233ok
def refs236 : List (Nat × Nat) := [(238, 5), (1260, 5), (2284, 6)]
theorem refs236ok : ∀ e∈refs236, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs236,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res238
  · exact res1260
  · exact res2284
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res236 : Imp [] 236 7 := imp_okE (e:=(236,7)) (E:=[]) (Q:=refs236) (Or.inl rfl) (by decide +kernel) refs236ok
def refs422 : List (Nat × Nat) := [(486, 5)]
theorem refs422ok : ∀ e∈refs422, Imp [] e.1 e.2 := one1 res486
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res422 : Imp [] 422 6 := imp_okE (e:=(422,6)) (E:=[]) (Q:=refs422) (Or.inl rfl) (by decide +kernel) refs422ok
def refs482 : List (Nat × Nat) := [(490, 5)]
theorem refs482ok : ∀ e∈refs482, Imp [] e.1 e.2 := one1 res490
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res482 : Imp [] 482 6 := imp_okE (e:=(482,6)) (E:=[]) (Q:=refs482) (Or.inl rfl) (by decide +kernel) refs482ok
def refs677 : List (Nat × Nat) := [(933, 6)]
theorem refs677ok : ∀ e∈refs677, Imp [] e.1 e.2 := one1 res933
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res677 : Imp [] 677 7 := imp_okE (e:=(677,7)) (E:=[]) (Q:=refs677) (Or.inl rfl) (by decide +kernel) refs677ok
def refs901 : List (Nat × Nat) := [(933, 6)]
theorem refs901ok : ∀ e∈refs901, Imp [] e.1 e.2 := one1 res933
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res901 : Imp [] 901 7 := imp_okE (e:=(901,7)) (E:=[]) (Q:=refs901) (Or.inl rfl) (by decide +kernel) refs901ok
def refs929 : List (Nat × Nat) := [(945, 5), (2977, 5), (933, 6)]
theorem refs929ok : ∀ e∈refs929, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs929,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res945
  · exact res2977
  · exact res933
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res929 : Imp [] 929 7 := imp_okE (e:=(929,7)) (E:=[]) (Q:=refs929) (Or.inl rfl) (by decide +kernel) refs929ok
def refs932 : List (Nat × Nat) := [(948, 5), (2980, 5), (933, 6)]
theorem refs932ok : ∀ e∈refs932, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs932,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res948
  · exact res2980
  · exact res933
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res932 : Imp [] 932 7 := imp_okE (e:=(932,7)) (E:=[]) (Q:=refs932) (Or.inl rfl) (by decide +kernel) refs932ok
def refs1129 : List (Nat × Nat) := [(1257, 5), (3177, 6)]
theorem refs1129ok : ∀ e∈refs1129, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1129,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1257
  · exact res3177
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1129 : Imp [] 1129 7 := imp_okE (e:=(1129,7)) (E:=[]) (Q:=refs1129) (Or.inl rfl) (by decide +kernel) refs1129ok
def refs1132 : List (Nat × Nat) := [(1260, 5), (3180, 6)]
theorem refs1132ok : ∀ e∈refs1132, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1132,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1260
  · exact res3180
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1132 : Imp [] 1132 7 := imp_okE (e:=(1132,7)) (E:=[]) (Q:=refs1132) (Or.inl rfl) (by decide +kernel) refs1132ok
def refs1187 : List (Nat × Nat) := [(1251, 5)]
theorem refs1187ok : ∀ e∈refs1187, Imp [] e.1 e.2 := one1 res1251
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1187 : Imp [] 1187 6 := imp_okE (e:=(1187,6)) (E:=[]) (Q:=refs1187) (Or.inl rfl) (by decide +kernel) refs1187ok
def refs1190 : List (Nat × Nat) := [(1254, 5)]
theorem refs1190ok : ∀ e∈refs1190, Imp [] e.1 e.2 := one1 res1254
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1190 : Imp [] 1190 6 := imp_okE (e:=(1190,6)) (E:=[]) (Q:=refs1190) (Or.inl rfl) (by decide +kernel) refs1190ok
def refs1193 : List (Nat × Nat) := [(1209, 5), (1257, 5), (3241, 6)]
theorem refs1193ok : ∀ e∈refs1193, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1193,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1209
  · exact res1257
  · exact res3241
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1193 : Imp [] 1193 7 := imp_okE (e:=(1193,7)) (E:=[]) (Q:=refs1193) (Or.inl rfl) (by decide +kernel) refs1193ok
def refs1196 : List (Nat × Nat) := [(1212, 5), (1260, 5), (3244, 6)]
theorem refs1196ok : ∀ e∈refs1196, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1196,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1212
  · exact res1260
  · exact res3244
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1196 : Imp [] 1196 7 := imp_okE (e:=(1196,7)) (E:=[]) (Q:=refs1196) (Or.inl rfl) (by decide +kernel) refs1196ok
def refs1228 : List (Nat × Nat) := [(1260, 5)]
theorem refs1228ok : ∀ e∈refs1228, Imp [] e.1 e.2 := one1 res1260
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1228 : Imp [] 1228 6 := imp_okE (e:=(1228,6)) (E:=[]) (Q:=refs1228) (Or.inl rfl) (by decide +kernel) refs1228ok
def refs1249 : List (Nat × Nat) := [(1257, 5)]
theorem refs1249ok : ∀ e∈refs1249, Imp [] e.1 e.2 := one1 res1257
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1249 : Imp [] 1249 6 := imp_okE (e:=(1249,6)) (E:=[]) (Q:=refs1249) (Or.inl rfl) (by decide +kernel) refs1249ok
def refs1250 : List (Nat × Nat) := [(1258, 5)]
theorem refs1250ok : ∀ e∈refs1250, Imp [] e.1 e.2 := one1 res1258
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1250 : Imp [] 1250 6 := imp_okE (e:=(1250,6)) (E:=[]) (Q:=refs1250) (Or.inl rfl) (by decide +kernel) refs1250ok
def refs1252 : List (Nat × Nat) := [(1260, 5)]
theorem refs1252ok : ∀ e∈refs1252, Imp [] e.1 e.2 := one1 res1260
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1252 : Imp [] 1252 6 := imp_okE (e:=(1252,6)) (E:=[]) (Q:=refs1252) (Or.inl rfl) (by decide +kernel) refs1252ok
def refs1256 : List (Nat × Nat) := [(3304, 5)]
theorem refs1256ok : ∀ e∈refs1256, Imp [] e.1 e.2 := one1 res3304
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1256 : Imp [] 1256 6 := imp_okE (e:=(1256,6)) (E:=[]) (Q:=refs1256) (Or.inl rfl) (by decide +kernel) refs1256ok
def refs1321 : List (Nat × Nat) := [(1337, 5), (1833, 5), (3369, 6)]
theorem refs1321ok : ∀ e∈refs1321, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1321,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1337
  · exact res1833
  · exact res3369
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1321 : Imp [] 1321 7 := imp_okE (e:=(1321,7)) (E:=[]) (Q:=refs1321) (Or.inl rfl) (by decide +kernel) refs1321ok
def refs1324 : List (Nat × Nat) := [(1340, 5), (1836, 5), (3372, 6)]
theorem refs1324ok : ∀ e∈refs1324, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1324,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1340
  · exact res1836
  · exact res3372
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1324 : Imp [] 1324 7 := imp_okE (e:=(1324,7)) (E:=[]) (Q:=refs1324) (Or.inl rfl) (by decide +kernel) refs1324ok
def refs1428 : List (Nat × Nat) := [(1460, 6)]
theorem refs1428ok : ∀ e∈refs1428, Imp [] e.1 e.2 := one1 res1460
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1428 : Imp [] 1428 7 := imp_okE (e:=(1428,7)) (E:=[]) (Q:=refs1428) (Or.inl rfl) (by decide +kernel) refs1428ok
def refs1441 : List (Nat × Nat) := [(1445, 5), (3489, 5), (1457, 6)]
theorem refs1441ok : ∀ e∈refs1441, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1441,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1445
  · exact res3489
  · exact res1457
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1441 : Imp [] 1441 7 := imp_okE (e:=(1441,7)) (E:=[]) (Q:=refs1441) (Or.inl rfl) (by decide +kernel) refs1441ok
def refs1444 : List (Nat × Nat) := [(1445, 5), (3492, 5), (1460, 6)]
theorem refs1444ok : ∀ e∈refs1444, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1444,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1445
  · exact res3492
  · exact res1460
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1444 : Imp [] 1444 7 := imp_okE (e:=(1444,7)) (E:=[]) (Q:=refs1444) (Or.inl rfl) (by decide +kernel) refs1444ok
def refs1573 : List (Nat × Nat) := [(1829, 6)]
theorem refs1573ok : ∀ e∈refs1573, Imp [] e.1 e.2 := one1 res1829
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1573 : Imp [] 1573 7 := imp_okE (e:=(1573,7)) (E:=[]) (Q:=refs1573) (Or.inl rfl) (by decide +kernel) refs1573ok
def refs1577 : List (Nat × Nat) := [(1833, 5), (3625, 6)]
theorem refs1577ok : ∀ e∈refs1577, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1577,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1833
  · exact res3625
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1577 : Imp [] 1577 7 := imp_okE (e:=(1577,7)) (E:=[]) (Q:=refs1577) (Or.inl rfl) (by decide +kernel) refs1577ok
def refs1580 : List (Nat × Nat) := [(1836, 5), (3628, 6)]
theorem refs1580ok : ∀ e∈refs1580, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1580,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1836
  · exact res3628
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1580 : Imp [] 1580 7 := imp_okE (e:=(1580,7)) (E:=[]) (Q:=refs1580) (Or.inl rfl) (by decide +kernel) refs1580ok
def refs1585 : List (Nat × Nat) := [(1841, 6), (3633, 6)]
theorem refs1585ok : ∀ e∈refs1585, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1585,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1841
  · exact res3633
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1585 : Imp [] 1585 7 := imp_okE (e:=(1585,7)) (E:=[]) (Q:=refs1585) (Or.inl rfl) (by decide +kernel) refs1585ok
def refs1588 : List (Nat × Nat) := [(1844, 6), (3636, 6)]
theorem refs1588ok : ∀ e∈refs1588, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1588,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1844
  · exact res3636
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1588 : Imp [] 1588 7 := imp_okE (e:=(1588,7)) (E:=[]) (Q:=refs1588) (Or.inl rfl) (by decide +kernel) refs1588ok
def refs1612 : List (Nat × Nat) := []
theorem refs1612ok : ∀ e∈refs1612, Imp [] e.1 e.2 := by
  simp [refs1612]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1612 : Imp [] 1612 6 := imp_okE (e:=(1612,6)) (E:=[]) (Q:=refs1612) (Or.inl rfl) (by decide +kernel) refs1612ok
def refs1636 : List (Nat × Nat) := []
theorem refs1636ok : ∀ e∈refs1636, Imp [] e.1 e.2 := by
  simp [refs1636]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1636 : Imp [] 1636 6 := imp_okE (e:=(1636,6)) (E:=[]) (Q:=refs1636) (Or.inl rfl) (by decide +kernel) refs1636ok
def refs1648 : List (Nat × Nat) := [(1656, 5)]
theorem refs1648ok : ∀ e∈refs1648, Imp [] e.1 e.2 := one1 res1656
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1648 : Imp [] 1648 6 := imp_okE (e:=(1648,6)) (E:=[]) (Q:=refs1648) (Or.inl rfl) (by decide +kernel) refs1648ok
def refs1697 : List (Nat × Nat) := [(1701, 5)]
theorem refs1697ok : ∀ e∈refs1697, Imp [] e.1 e.2 := one1 res1701
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1697 : Imp [] 1697 6 := imp_okE (e:=(1697,6)) (E:=[]) (Q:=refs1697) (Or.inl rfl) (by decide +kernel) refs1697ok
def refs1700 : List (Nat × Nat) := [(1701, 5)]
theorem refs1700ok : ∀ e∈refs1700, Imp [] e.1 e.2 := one1 res1701
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1700 : Imp [] 1700 6 := imp_okE (e:=(1700,6)) (E:=[]) (Q:=refs1700) (Or.inl rfl) (by decide +kernel) refs1700ok
def refs1712 : List (Nat × Nat) := []
theorem refs1712ok : ∀ e∈refs1712, Imp [] e.1 e.2 := by
  simp [refs1712]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1712 : Imp [] 1712 5 := imp_okE (e:=(1712,5)) (E:=[]) (Q:=refs1712) (Or.inl rfl) (by decide +kernel) refs1712ok
def refs1840 : List (Nat × Nat) := [(1841, 6)]
theorem refs1840ok : ∀ e∈refs1840, Imp [] e.1 e.2 := one1 res1841
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1840 : Imp [] 1840 6 := imp_okE (e:=(1840,6)) (E:=[]) (Q:=refs1840) (Or.inl rfl) (by decide +kernel) refs1840ok
def refs2213 : List (Nat × Nat) := [(2469, 6)]
theorem refs2213ok : ∀ e∈refs2213, Imp [] e.1 e.2 := one1 res2469
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2213 : Imp [] 2213 7 := imp_okE (e:=(2213,7)) (E:=[]) (Q:=refs2213) (Or.inl rfl) (by decide +kernel) refs2213ok
def refs2225 : List (Nat × Nat) := [(2481, 6), (3249, 6)]
theorem refs2225ok : ∀ e∈refs2225, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2225,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2481
  · exact res3249
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2225 : Imp [] 2225 7 := imp_okE (e:=(2225,7)) (E:=[]) (Q:=refs2225) (Or.inl rfl) (by decide +kernel) refs2225ok
def refs2228 : List (Nat × Nat) := [(2484, 6), (3252, 6)]
theorem refs2228ok : ∀ e∈refs2228, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2228,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2484
  · exact res3252
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2228 : Imp [] 2228 7 := imp_okE (e:=(2228,7)) (E:=[]) (Q:=refs2228) (Or.inl rfl) (by decide +kernel) refs2228ok
def refs2252 : List (Nat × Nat) := [(2284, 6)]
theorem refs2252ok : ∀ e∈refs2252, Imp [] e.1 e.2 := one1 res2284
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2252 : Imp [] 2252 7 := imp_okE (e:=(2252,7)) (E:=[]) (Q:=refs2252) (Or.inl rfl) (by decide +kernel) refs2252ok
def refs2273 : List (Nat × Nat) := [(2281, 6)]
theorem refs2273ok : ∀ e∈refs2273, Imp [] e.1 e.2 := one1 res2281
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2273 : Imp [] 2273 7 := imp_okE (e:=(2273,7)) (E:=[]) (Q:=refs2273) (Or.inl rfl) (by decide +kernel) refs2273ok
def refs2276 : List (Nat × Nat) := [(2284, 6)]
theorem refs2276ok : ∀ e∈refs2276, Imp [] e.1 e.2 := one1 res2284
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2276 : Imp [] 2276 7 := imp_okE (e:=(2276,7)) (E:=[]) (Q:=refs2276) (Or.inl rfl) (by decide +kernel) refs2276ok
def refs2280 : List (Nat × Nat) := [(2296, 5), (2536, 5), (3304, 5), (2281, 6), (2284, 6)]
theorem refs2280ok : ∀ e∈refs2280, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2280,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res2296
  · exact res2536
  · exact res3304
  · exact res2281
  · exact res2284
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2280 : Imp [] 2280 7 := imp_okE (e:=(2280,7)) (E:=[]) (Q:=refs2280) (Or.inl rfl) (by decide +kernel) refs2280ok
def refs2437 : List (Nat × Nat) := [(2469, 6)]
theorem refs2437ok : ∀ e∈refs2437, Imp [] e.1 e.2 := one1 res2469
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2437 : Imp [] 2437 7 := imp_okE (e:=(2437,7)) (E:=[]) (Q:=refs2437) (Or.inl rfl) (by decide +kernel) refs2437ok
def refs2444 : List (Nat × Nat) := [(2476, 6)]
theorem refs2444ok : ∀ e∈refs2444, Imp [] e.1 e.2 := one1 res2476
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2444 : Imp [] 2444 7 := imp_okE (e:=(2444,7)) (E:=[]) (Q:=refs2444) (Or.inl rfl) (by decide +kernel) refs2444ok
def refs2452 : List (Nat × Nat) := [(2484, 6)]
theorem refs2452ok : ∀ e∈refs2452, Imp [] e.1 e.2 := one1 res2484
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2452 : Imp [] 2452 7 := imp_okE (e:=(2452,7)) (E:=[]) (Q:=refs2452) (Or.inl rfl) (by decide +kernel) refs2452ok
def refs2728 : List (Nat × Nat) := []
theorem refs2728ok : ∀ e∈refs2728, Imp [] e.1 e.2 := by
  simp [refs2728]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2728 : Imp [] 2728 5 := imp_okE (e:=(2728,5)) (E:=[]) (Q:=refs2728) (Or.inl rfl) (by decide +kernel) refs2728ok
def refs3109 : List (Nat × Nat) := [(3365, 6)]
theorem refs3109ok : ∀ e∈refs3109, Imp [] e.1 e.2 := one1 res3365
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3109 : Imp [] 3109 7 := imp_okE (e:=(3109,7)) (E:=[]) (Q:=refs3109) (Or.inl rfl) (by decide +kernel) refs3109ok
def refs3113 : List (Nat × Nat) := [(3177, 6), (3241, 6), (3369, 6), (3625, 6)]
theorem refs3113ok : ∀ e∈refs3113, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3113,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res3177
  · exact res3241
  · exact res3369
  · exact res3625
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3113 : Imp [] 3113 8 := imp_okE (e:=(3113,8)) (E:=[]) (Q:=refs3113) (Or.inl rfl) (by decide +kernel) refs3113ok
def refs3116 : List (Nat × Nat) := [(3180, 6), (3244, 6), (3372, 6), (3628, 6)]
theorem refs3116ok : ∀ e∈refs3116, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3116,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res3180
  · exact res3244
  · exact res3372
  · exact res3628
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3116 : Imp [] 3116 8 := imp_okE (e:=(3116,8)) (E:=[]) (Q:=refs3116) (Or.inl rfl) (by decide +kernel) refs3116ok
def refs3121 : List (Nat × Nat) := [(3381, 4), (3385, 4), (3249, 6), (3633, 6)]
theorem refs3121ok : ∀ e∈refs3121, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3121,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res3381
  · exact res3385
  · exact res3249
  · exact res3633
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3121 : Imp [] 3121 7 := imp_okE (e:=(3121,7)) (E:=[]) (Q:=refs3121) (Or.inl rfl) (by decide +kernel) refs3121ok
def refs3124 : List (Nat × Nat) := [(3381, 4), (3388, 4), (3252, 6), (3636, 6)]
theorem refs3124ok : ∀ e∈refs3124, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3124,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res3381
  · exact res3388
  · exact res3252
  · exact res3636
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3124 : Imp [] 3124 7 := imp_okE (e:=(3124,7)) (E:=[]) (Q:=refs3124) (Or.inl rfl) (by decide +kernel) refs3124ok
def refs3176 : List (Nat × Nat) := [(3306, 4), (3704, 4), (3177, 6), (3180, 6)]
theorem refs3176ok : ∀ e∈refs3176, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3176,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res3306
  · exact res3704
  · exact res3177
  · exact res3180
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3176 : Imp [] 3176 7 := imp_okE (e:=(3176,7)) (E:=[]) (Q:=refs3176) (Or.inl rfl) (by decide +kernel) refs3176ok
def refs3212 : List (Nat × Nat) := [(3244, 6)]
theorem refs3212ok : ∀ e∈refs3212, Imp [] e.1 e.2 := one1 res3244
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3212 : Imp [] 3212 7 := imp_okE (e:=(3212,7)) (E:=[]) (Q:=refs3212) (Or.inl rfl) (by decide +kernel) refs3212ok
def refs3233 : List (Nat × Nat) := [(3241, 6), (3249, 6)]
theorem refs3233ok : ∀ e∈refs3233, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3233,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3241
  · exact res3249
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3233 : Imp [] 3233 7 := imp_okE (e:=(3233,7)) (E:=[]) (Q:=refs3233) (Or.inl rfl) (by decide +kernel) refs3233ok
def refs3236 : List (Nat × Nat) := [(3244, 6), (3252, 6)]
theorem refs3236ok : ∀ e∈refs3236, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3236,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3244
  · exact res3252
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3236 : Imp [] 3236 7 := imp_okE (e:=(3236,7)) (E:=[]) (Q:=refs3236) (Or.inl rfl) (by decide +kernel) refs3236ok
def refs3240 : List (Nat × Nat) := [(3512, 4), (3242, 5), (3241, 6), (3244, 6)]
theorem refs3240ok : ∀ e∈refs3240, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3240,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res3512
  · exact res3242
  · exact res3241
  · exact res3244
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3240 : Imp [] 3240 7 := imp_okE (e:=(3240,7)) (E:=[]) (Q:=refs3240) (Or.inl rfl) (by decide +kernel) refs3240ok
def refs3340 : List (Nat × Nat) := [(3372, 6)]
theorem refs3340ok : ∀ e∈refs3340, Imp [] e.1 e.2 := one1 res3372
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3340 : Imp [] 3340 7 := imp_okE (e:=(3340,7)) (E:=[]) (Q:=refs3340) (Or.inl rfl) (by decide +kernel) refs3340ok
def refs3368 : List (Nat × Nat) := [(3369, 6)]
theorem refs3368ok : ∀ e∈refs3368, Imp [] e.1 e.2 := one1 res3369
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3368 : Imp [] 3368 6 := imp_okE (e:=(3368,6)) (E:=[]) (Q:=refs3368) (Or.inl rfl) (by decide +kernel) refs3368ok
def refs204 : List (Nat × Nat) := [(1244, 5), (236, 7), (2252, 7)]
theorem refs204ok : ∀ e∈refs204, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs204,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1244
  · exact res236
  · exact res2252
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res204 : Imp [] 204 8 := imp_okE (e:=(204,8)) (E:=[]) (Q:=refs204) (Or.inl rfl) (by decide +kernel) refs204ok
def refs225 : List (Nat × Nat) := [(1265, 5), (233, 7), (2273, 7)]
theorem refs225ok : ∀ e∈refs225, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs225,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1265
  · exact res233
  · exact res2273
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res225 : Imp [] 225 8 := imp_okE (e:=(225,8)) (E:=[]) (Q:=refs225) (Or.inl rfl) (by decide +kernel) refs225ok
def refs228 : List (Nat × Nat) := [(1268, 5), (236, 7), (2276, 7)]
theorem refs228ok : ∀ e∈refs228, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs228,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1268
  · exact res236
  · exact res2276
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res228 : Imp [] 228 8 := imp_okE (e:=(228,8)) (E:=[]) (Q:=refs228) (Or.inl rfl) (by decide +kernel) refs228ok
def refs232 : List (Nat × Nat) := [(1258, 5), (1272, 5), (233, 7), (236, 7), (2280, 7)]
theorem refs232ok : ∀ e∈refs232, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs232,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res1258
  · exact res1272
  · exact res233
  · exact res236
  · exact res2280
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res232 : Imp [] 232 8 := imp_okE (e:=(232,8)) (E:=[]) (Q:=refs232) (Or.inl rfl) (by decide +kernel) refs232ok
def refs390 : List (Nat × Nat) := [(422, 6)]
theorem refs390ok : ∀ e∈refs390, Imp [] e.1 e.2 := one1 res422
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res390 : Imp [] 390 7 := imp_okE (e:=(390,7)) (E:=[]) (Q:=refs390) (Or.inl rfl) (by decide +kernel) refs390ok
def refs417 : List (Nat × Nat) := [(483, 5), (933, 6), (1457, 6), (2469, 6), (2473, 6), (2481, 6), (929, 7), (1441, 7)]
theorem refs417ok : ∀ e∈refs417, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs417,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res483
  · exact res933
  · exact res1457
  · exact res2469
  · exact res2473
  · exact res2481
  · exact res929
  · exact res1441
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res417 : Imp [] 417 9 := imp_okE (e:=(417,9)) (E:=[]) (Q:=refs417) (Or.inl rfl) (by decide +kernel) refs417ok
def refs418 : List (Nat × Nat) := [(2474, 5), (482, 6)]
theorem refs418ok : ∀ e∈refs418, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs418,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2474
  · exact res482
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res418 : Imp [] 418 7 := imp_okE (e:=(418,7)) (E:=[]) (Q:=refs418) (Or.inl rfl) (by decide +kernel) refs418ok
def refs420 : List (Nat × Nat) := [(486, 5), (933, 6), (1460, 6), (2469, 6), (2476, 6), (2484, 6), (932, 7), (1444, 7)]
theorem refs420ok : ∀ e∈refs420, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs420,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res486
  · exact res933
  · exact res1460
  · exact res2469
  · exact res2476
  · exact res2484
  · exact res932
  · exact res1444
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res420 : Imp [] 420 9 := imp_okE (e:=(420,9)) (E:=[]) (Q:=refs420) (Or.inl rfl) (by decide +kernel) refs420ok
def refs432 : List (Nat × Nat) := [(2488, 5), (1460, 6), (2481, 6)]
theorem refs432ok : ∀ e∈refs432, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs432,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2488
  · exact res1460
  · exact res2481
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res432 : Imp [] 432 7 := imp_okE (e:=(432,7)) (E:=[]) (Q:=refs432) (Or.inl rfl) (by decide +kernel) refs432ok
def refs673 : List (Nat × Nat) := [(677, 7), (929, 7)]
theorem refs673ok : ∀ e∈refs673, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs673,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res677
  · exact res929
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res673 : Imp [] 673 8 := imp_okE (e:=(673,8)) (E:=[]) (Q:=refs673) (Or.inl rfl) (by decide +kernel) refs673ok
def refs676 : List (Nat × Nat) := [(677, 7), (932, 7)]
theorem refs676ok : ∀ e∈refs676, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs676,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res677
  · exact res932
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res676 : Imp [] 676 8 := imp_okE (e:=(676,8)) (E:=[]) (Q:=refs676) (Or.inl rfl) (by decide +kernel) refs676ok
def refs688 : List (Nat × Nat) := [(948, 5)]
theorem refs688ok : ∀ e∈refs688, Imp [] e.1 e.2 := one1 res948
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res688 : Imp [] 688 6 := imp_okE (e:=(688,6)) (E:=[]) (Q:=refs688) (Or.inl rfl) (by decide +kernel) refs688ok
def refs736 : List (Nat × Nat) := []
theorem refs736ok : ∀ e∈refs736, Imp [] e.1 e.2 := by
  simp [refs736]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res736 : Imp [] 736 6 := imp_okE (e:=(736,6)) (E:=[]) (Q:=refs736) (Or.inl rfl) (by decide +kernel) refs736ok
def refs1065 : List (Nat × Nat) := [(1129, 7), (1193, 7), (1321, 7), (1577, 7), (3113, 8)]
theorem refs1065ok : ∀ e∈refs1065, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1065,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res1129
  · exact res1193
  · exact res1321
  · exact res1577
  · exact res3113
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1065 : Imp [] 1065 9 := imp_okE (e:=(1065,9)) (E:=[]) (Q:=refs1065) (Or.inl rfl) (by decide +kernel) refs1065ok
def refs1068 : List (Nat × Nat) := [(1132, 7), (1196, 7), (1324, 7), (1580, 7), (3116, 8)]
theorem refs1068ok : ∀ e∈refs1068, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1068,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res1132
  · exact res1196
  · exact res1324
  · exact res1580
  · exact res3116
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1068 : Imp [] 1068 9 := imp_okE (e:=(1068,9)) (E:=[]) (Q:=refs1068) (Or.inl rfl) (by decide +kernel) refs1068ok
def refs1073 : List (Nat × Nat) := [(1585, 7), (3121, 7)]
theorem refs1073ok : ∀ e∈refs1073, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1073,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1585
  · exact res3121
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1073 : Imp [] 1073 8 := imp_okE (e:=(1073,8)) (E:=[]) (Q:=refs1073) (Or.inl rfl) (by decide +kernel) refs1073ok
def refs1076 : List (Nat × Nat) := [(1588, 7), (3124, 7)]
theorem refs1076ok : ∀ e∈refs1076, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1076,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1588
  · exact res3124
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1076 : Imp [] 1076 8 := imp_okE (e:=(1076,8)) (E:=[]) (Q:=refs1076) (Or.inl rfl) (by decide +kernel) refs1076ok
def refs1100 : List (Nat × Nat) := [(1628, 5), (1228, 6), (3180, 6), (1132, 7)]
theorem refs1100ok : ∀ e∈refs1100, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1100,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1628
  · exact res1228
  · exact res3180
  · exact res1132
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1100 : Imp [] 1100 8 := imp_okE (e:=(1100,8)) (E:=[]) (Q:=refs1100) (Or.inl rfl) (by decide +kernel) refs1100ok
def refs1121 : List (Nat × Nat) := [(1649, 5), (1249, 6), (3177, 6), (1129, 7)]
theorem refs1121ok : ∀ e∈refs1121, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1121,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1649
  · exact res1249
  · exact res3177
  · exact res1129
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1121 : Imp [] 1121 8 := imp_okE (e:=(1121,8)) (E:=[]) (Q:=refs1121) (Or.inl rfl) (by decide +kernel) refs1121ok
def refs1124 : List (Nat × Nat) := [(1652, 5), (1252, 6), (3180, 6), (1132, 7)]
theorem refs1124ok : ∀ e∈refs1124, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1124,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1652
  · exact res1252
  · exact res3180
  · exact res1132
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1124 : Imp [] 1124 8 := imp_okE (e:=(1124,8)) (E:=[]) (Q:=refs1124) (Or.inl rfl) (by decide +kernel) refs1124ok
def refs1128 : List (Nat × Nat) := [(1258, 5), (1656, 5), (1132, 7), (3176, 7)]
theorem refs1128ok : ∀ e∈refs1128, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1258
  · exact res1656
  · exact res1132
  · exact res3176
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1128 : Imp [] 1128 8 := imp_okE (e:=(1128,8)) (E:=[]) (Q:=refs1128) (Or.inl rfl) (by decide +kernel) refs1128ok
def refs1164 : List (Nat × Nat) := [(1436, 5), (1196, 7), (3212, 7)]
theorem refs1164ok : ∀ e∈refs1164, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1164,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1436
  · exact res1196
  · exact res3212
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1164 : Imp [] 1164 8 := imp_okE (e:=(1164,8)) (E:=[]) (Q:=refs1164) (Or.inl rfl) (by decide +kernel) refs1164ok
def refs1185 : List (Nat × Nat) := [(1441, 7), (3233, 7)]
theorem refs1185ok : ∀ e∈refs1185, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1185,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1441
  · exact res3233
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1185 : Imp [] 1185 8 := imp_okE (e:=(1185,8)) (E:=[]) (Q:=refs1185) (Or.inl rfl) (by decide +kernel) refs1185ok
def refs1186 : List (Nat × Nat) := [(3242, 5), (1250, 6)]
theorem refs1186ok : ∀ e∈refs1186, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1186,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3242
  · exact res1250
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1186 : Imp [] 1186 7 := imp_okE (e:=(1186,7)) (E:=[]) (Q:=refs1186) (Or.inl rfl) (by decide +kernel) refs1186ok
def refs1188 : List (Nat × Nat) := [(1444, 7), (3236, 7)]
theorem refs1188ok : ∀ e∈refs1188, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1188,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1444
  · exact res3236
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1188 : Imp [] 1188 8 := imp_okE (e:=(1188,8)) (E:=[]) (Q:=refs1188) (Or.inl rfl) (by decide +kernel) refs1188ok
def refs1192 : List (Nat × Nat) := [(1464, 5), (3242, 5), (1256, 6), (1193, 7), (1196, 7), (3240, 7)]
theorem refs1192ok : ∀ e∈refs1192, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1192,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1464
  · exact res3242
  · exact res1256
  · exact res1193
  · exact res1196
  · exact res3240
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1192 : Imp [] 1192 8 := imp_okE (e:=(1192,8)) (E:=[]) (Q:=refs1192) (Or.inl rfl) (by decide +kernel) refs1192ok
def refs1292 : List (Nat × Nat) := [(1820, 5), (1324, 7), (3340, 7)]
theorem refs1292ok : ∀ e∈refs1292, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1292,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1820
  · exact res1324
  · exact res3340
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1292 : Imp [] 1292 8 := imp_okE (e:=(1292,8)) (E:=[]) (Q:=refs1292) (Or.inl rfl) (by decide +kernel) refs1292ok
def refs1313 : List (Nat × Nat) := [(1321, 7), (1441, 7)]
theorem refs1313ok : ∀ e∈refs1313, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1313,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1321
  · exact res1441
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1313 : Imp [] 1313 8 := imp_okE (e:=(1313,8)) (E:=[]) (Q:=refs1313) (Or.inl rfl) (by decide +kernel) refs1313ok
def refs1316 : List (Nat × Nat) := [(1324, 7), (1444, 7)]
theorem refs1316ok : ∀ e∈refs1316, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1316,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1324
  · exact res1444
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1316 : Imp [] 1316 8 := imp_okE (e:=(1316,8)) (E:=[]) (Q:=refs1316) (Or.inl rfl) (by decide +kernel) refs1316ok
def refs1548 : List (Nat × Nat) := [(1805, 5), (1612, 6), (3628, 6), (1580, 7)]
theorem refs1548ok : ∀ e∈refs1548, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1548,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1805
  · exact res1612
  · exact res3628
  · exact res1580
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1548 : Imp [] 1548 8 := imp_okE (e:=(1548,8)) (E:=[]) (Q:=refs1548) (Or.inl rfl) (by decide +kernel) refs1548ok
def refs1569 : List (Nat × Nat) := [(1577, 7), (1585, 7)]
theorem refs1569ok : ∀ e∈refs1569, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1569,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1577
  · exact res1585
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1569 : Imp [] 1569 8 := imp_okE (e:=(1569,8)) (E:=[]) (Q:=refs1569) (Or.inl rfl) (by decide +kernel) refs1569ok
def refs1576 : List (Nat × Nat) := [(1577, 7)]
theorem refs1576ok : ∀ e∈refs1576, Imp [] e.1 e.2 := one1 res1577
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1576 : Imp [] 1576 7 := imp_okE (e:=(1576,7)) (E:=[]) (Q:=refs1576) (Or.inl rfl) (by decide +kernel) refs1576ok
def refs1584 : List (Nat × Nat) := [(1585, 7)]
theorem refs1584ok : ∀ e∈refs1584, Imp [] e.1 e.2 := one1 res1585
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1584 : Imp [] 1584 7 := imp_okE (e:=(1584,7)) (E:=[]) (Q:=refs1584) (Or.inl rfl) (by decide +kernel) refs1584ok
def refs1632 : List (Nat × Nat) := [(1636, 6), (1648, 6)]
theorem refs1632ok : ∀ e∈refs1632, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1632,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1636
  · exact res1648
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1632 : Imp [] 1632 7 := imp_okE (e:=(1632,7)) (E:=[]) (Q:=refs1632) (Or.inl rfl) (by decide +kernel) refs1632ok
def refs1696 : List (Nat × Nat) := [(1712, 5), (1697, 6), (1700, 6)]
theorem refs1696ok : ∀ e∈refs1696, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1696,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1712
  · exact res1697
  · exact res1700
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1696 : Imp [] 1696 7 := imp_okE (e:=(1696,7)) (E:=[]) (Q:=refs1696) (Or.inl rfl) (by decide +kernel) refs1696ok
def refs2181 : List (Nat × Nat) := [(2213, 7)]
theorem refs2181ok : ∀ e∈refs2181, Imp [] e.1 e.2 := one1 res2213
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2181 : Imp [] 2181 7 := imp_okE (e:=(2181,7)) (E:=[]) (Q:=refs2181) (Or.inl rfl) (by decide +kernel) refs2181ok
def refs2188 : List (Nat × Nat) := [(2444, 7), (3212, 7)]
theorem refs2188ok : ∀ e∈refs2188, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2188,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2444
  · exact res3212
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2188 : Imp [] 2188 8 := imp_okE (e:=(2188,8)) (E:=[]) (Q:=refs2188) (Or.inl rfl) (by decide +kernel) refs2188ok
def refs2216 : List (Nat × Nat) := [(2280, 7), (3240, 7)]
theorem refs2216ok : ∀ e∈refs2216, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2216,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2280
  · exact res3240
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2216 : Imp [] 2216 8 := imp_okE (e:=(2216,8)) (E:=[]) (Q:=refs2216) (Or.inl rfl) (by decide +kernel) refs2216ok
def refs2224 : List (Nat × Nat) := [(2225, 7)]
theorem refs2224ok : ∀ e∈refs2224, Imp [] e.1 e.2 := one1 res2225
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2224 : Imp [] 2224 7 := imp_okE (e:=(2224,7)) (E:=[]) (Q:=refs2224) (Or.inl rfl) (by decide +kernel) refs2224ok
def refs2272 : List (Nat × Nat) := [(2276, 7), (2280, 7)]
theorem refs2272ok : ∀ e∈refs2272, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2272,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2276
  · exact res2280
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2272 : Imp [] 2272 8 := imp_okE (e:=(2272,8)) (E:=[]) (Q:=refs2272) (Or.inl rfl) (by decide +kernel) refs2272ok
def refs3105 : List (Nat × Nat) := [(3177, 6), (3365, 6), (3633, 6), (3109, 7), (3121, 7), (3233, 7), (3113, 8)]
theorem refs3105ok : ∀ e∈refs3105, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3105,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3177
  · exact res3365
  · exact res3633
  · exact res3109
  · exact res3121
  · exact res3233
  · exact res3113
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3105 : Imp [] 3105 9 := imp_okE (e:=(3105,9)) (E:=[]) (Q:=refs3105) (Or.inl rfl) (by decide +kernel) refs3105ok
def refs3108 : List (Nat × Nat) := [(3180, 6), (3365, 6), (3636, 6), (3109, 7), (3124, 7), (3236, 7), (3116, 8)]
theorem refs3108ok : ∀ e∈refs3108, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3108,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3180
  · exact res3365
  · exact res3636
  · exact res3109
  · exact res3124
  · exact res3236
  · exact res3116
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3108 : Imp [] 3108 9 := imp_okE (e:=(3108,9)) (E:=[]) (Q:=refs3108) (Or.inl rfl) (by decide +kernel) refs3108ok
def refs3232 : List (Nat × Nat) := [(3236, 7), (3240, 7)]
theorem refs3232ok : ∀ e∈refs3232, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3232,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3236
  · exact res3240
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3232 : Imp [] 3232 8 := imp_okE (e:=(3232,8)) (E:=[]) (Q:=refs3232) (Or.inl rfl) (by decide +kernel) refs3232ok
def refs3616 : List (Nat × Nat) := [(3636, 6)]
theorem refs3616ok : ∀ e∈refs3616, Imp [] e.1 e.2 := one1 res3636
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3616 : Imp [] 3616 7 := imp_okE (e:=(3616,7)) (E:=[]) (Q:=refs3616) (Or.inl rfl) (by decide +kernel) refs3616ok
def refs148 : List (Nat × Nat) := [(2452, 7)]
theorem refs148ok : ∀ e∈refs148, Imp [] e.1 e.2 := one1 res2452
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res148 : Imp [] 148 8 := imp_okE (e:=(148,8)) (E:=[]) (Q:=refs148) (Or.inl rfl) (by decide +kernel) refs148ok
def refs161 : List (Nat × Nat) := [(1193, 7), (2213, 7), (2225, 7), (225, 8), (673, 8), (1185, 8), (417, 9)]
theorem refs161ok : ∀ e∈refs161, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs161,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1193
  · exact res2213
  · exact res2225
  · exact res225
  · exact res673
  · exact res1185
  · exact res417
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res161 : Imp [] 161 10 := imp_okE (e:=(161,10)) (E:=[]) (Q:=refs161) (Or.inl rfl) (by decide +kernel) refs161ok
def refs164 : List (Nat × Nat) := [(1196, 7), (2213, 7), (2228, 7), (228, 8), (676, 8), (1188, 8), (420, 9)]
theorem refs164ok : ∀ e∈refs164, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs164,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1196
  · exact res2213
  · exact res2228
  · exact res228
  · exact res676
  · exact res1188
  · exact res420
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res164 : Imp [] 164 10 := imp_okE (e:=(164,10)) (E:=[]) (Q:=refs164) (Or.inl rfl) (by decide +kernel) refs164ok
def refs168 : List (Nat × Nat) := [(1192, 8), (2216, 8)]
theorem refs168ok : ∀ e∈refs168, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs168,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1192
  · exact res2216
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res168 : Imp [] 168 9 := imp_okE (e:=(168,9)) (E:=[]) (Q:=refs168) (Or.inl rfl) (by decide +kernel) refs168ok
def refs176 : List (Nat × Nat) := [(432, 7), (2228, 7)]
theorem refs176ok : ∀ e∈refs176, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs176,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res432
  · exact res2228
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res176 : Imp [] 176 8 := imp_okE (e:=(176,8)) (E:=[]) (Q:=refs176) (Or.inl rfl) (by decide +kernel) refs176ok
def refs224 : List (Nat × Nat) := [(228, 8), (232, 8)]
theorem refs224ok : ∀ e∈refs224, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs224,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res228
  · exact res232
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res224 : Imp [] 224 9 := imp_okE (e:=(224,9)) (E:=[]) (Q:=refs224) (Or.inl rfl) (by decide +kernel) refs224ok
def refs388 : List (Nat × Nat) := [(390, 7), (901, 7), (1428, 7), (2437, 7), (2444, 7), (2452, 7), (420, 9)]
theorem refs388ok : ∀ e∈refs388, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs388,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res390
  · exact res901
  · exact res1428
  · exact res2437
  · exact res2444
  · exact res2452
  · exact res420
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res388 : Imp [] 388 10 := imp_okE (e:=(388,10)) (E:=[]) (Q:=refs388) (Or.inl rfl) (by decide +kernel) refs388ok
def refs672 : List (Nat × Nat) := [(2728, 5), (688, 6), (736, 6), (1696, 7), (932, 7), (673, 8), (676, 8)]
theorem refs672ok : ∀ e∈refs672, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs672,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2728
  · exact res688
  · exact res736
  · exact res1696
  · exact res932
  · exact res673
  · exact res676
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res672 : Imp [] 672 9 := imp_okE (e:=(672,9)) (E:=[]) (Q:=refs672) (Or.inl rfl) (by decide +kernel) refs672ok
def refs1036 : List (Nat × Nat) := [(1100, 8), (1164, 8), (1292, 8), (1548, 8), (3116, 8), (1068, 9)]
theorem refs1036ok : ∀ e∈refs1036, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1036,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1100
  · exact res1164
  · exact res1292
  · exact res1548
  · exact res3116
  · exact res1068
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1036 : Imp [] 1036 10 := imp_okE (e:=(1036,10)) (E:=[]) (Q:=refs1036) (Or.inl rfl) (by decide +kernel) refs1036ok
def refs1057 : List (Nat × Nat) := [(1187, 6), (1573, 7), (1073, 8), (1121, 8), (1185, 8), (1313, 8), (1065, 9), (3105, 9)]
theorem refs1057ok : ∀ e∈refs1057, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1057,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1187
  · exact res1573
  · exact res1073
  · exact res1121
  · exact res1185
  · exact res1313
  · exact res1065
  · exact res3105
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1057 : Imp [] 1057 10 := imp_okE (e:=(1057,10)) (E:=[]) (Q:=refs1057) (Or.inl rfl) (by decide +kernel) refs1057ok
def refs1060 : List (Nat × Nat) := [(1190, 6), (1573, 7), (1076, 8), (1124, 8), (1188, 8), (1316, 8), (1068, 9), (3108, 9)]
theorem refs1060ok : ∀ e∈refs1060, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1060,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1190
  · exact res1573
  · exact res1076
  · exact res1124
  · exact res1188
  · exact res1316
  · exact res1068
  · exact res3108
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1060 : Imp [] 1060 10 := imp_okE (e:=(1060,10)) (E:=[]) (Q:=refs1060) (Or.inl rfl) (by decide +kernel) refs1060ok
def refs1120 : List (Nat × Nat) := [(1124, 8), (1128, 8)]
theorem refs1120ok : ∀ e∈refs1120, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1120,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1124
  · exact res1128
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1120 : Imp [] 1120 9 := imp_okE (e:=(1120,9)) (E:=[]) (Q:=refs1120) (Or.inl rfl) (by decide +kernel) refs1120ok
def refs1184 : List (Nat × Nat) := [(1188, 8), (1192, 8)]
theorem refs1184ok : ∀ e∈refs1184, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1184,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1188
  · exact res1192
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1184 : Imp [] 1184 9 := imp_okE (e:=(1184,9)) (E:=[]) (Q:=refs1184) (Or.inl rfl) (by decide +kernel) refs1184ok
def refs1568 : List (Nat × Nat) := [(1840, 6), (1632, 7), (1696, 7), (3616, 7), (1580, 7), (1588, 7), (1569, 8)]
theorem refs1568ok : ∀ e∈refs1568, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1568,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1840
  · exact res1632
  · exact res1696
  · exact res3616
  · exact res1580
  · exact res1588
  · exact res1569
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1568 : Imp [] 1568 9 := imp_okE (e:=(1568,9)) (E:=[]) (Q:=refs1568) (Or.inl rfl) (by decide +kernel) refs1568ok
def refs2208 : List (Nat × Nat) := [(2272, 8), (3232, 8)]
theorem refs2208ok : ∀ e∈refs2208, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2208,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2272
  · exact res3232
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2208 : Imp [] 2208 9 := imp_okE (e:=(2208,9)) (E:=[]) (Q:=refs2208) (Or.inl rfl) (by decide +kernel) refs2208ok
def refs3104 : List (Nat × Nat) := [(3368, 6), (3616, 7), (3124, 7), (3176, 7), (3240, 7), (3105, 9), (3108, 9)]
theorem refs3104ok : ∀ e∈refs3104, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3104,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3368
  · exact res3616
  · exact res3124
  · exact res3176
  · exact res3240
  · exact res3105
  · exact res3108
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3104 : Imp [] 3104 10 := imp_okE (e:=(3104,10)) (E:=[]) (Q:=refs3104) (Or.inl rfl) (by decide +kernel) refs3104ok
def refs132 : List (Nat × Nat) := [(2181, 7), (901, 7), (148, 8), (204, 8), (1164, 8), (2188, 8), (164, 10), (388, 10)]
theorem refs132ok : ∀ e∈refs132, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs132,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2181
  · exact res901
  · exact res148
  · exact res204
  · exact res1164
  · exact res2188
  · exact res164
  · exact res388
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res132 : Imp [] 132 11 := imp_okE (e:=(132,11)) (E:=[]) (Q:=refs132) (Or.inl rfl) (by decide +kernel) refs132ok
def refs160 : List (Nat × Nat) := [(418, 7), (1186, 7), (2224, 7), (176, 8), (168, 9), (224, 9), (672, 9), (1184, 9), (2208, 9), (420, 9), (161, 10), (164, 10)]
theorem refs160ok : ∀ e∈refs160, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs160,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res418
  · exact res1186
  · exact res2224
  · exact res176
  · exact res168
  · exact res224
  · exact res672
  · exact res1184
  · exact res2208
  · exact res420
  · exact res161
  · exact res164
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res160 : Imp [] 160 11 := imp_okE (e:=(160,11)) (E:=[]) (Q:=refs160) (Or.inl rfl) (by decide +kernel) refs160ok
def refs1028 : List (Nat × Nat) := [(1036, 10), (1060, 10)]
theorem refs1028ok : ∀ e∈refs1028, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1028,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1036
  · exact res1060
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1028 : Imp [] 1028 11 := imp_okE (e:=(1028,11)) (E:=[]) (Q:=refs1028) (Or.inl rfl) (by decide +kernel) refs1028ok
def refs1056 : List (Nat × Nat) := [(1186, 7), (1576, 7), (1584, 7), (1192, 8), (1316, 8), (1120, 9), (1568, 9), (1057, 10), (1060, 10), (3104, 10)]
theorem refs1056ok : ∀ e∈refs1056, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1056,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1186
  · exact res1576
  · exact res1584
  · exact res1192
  · exact res1316
  · exact res1120
  · exact res1568
  · exact res1057
  · exact res1060
  · exact res3104
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1056 : Imp [] 1056 11 := imp_okE (e:=(1056,11)) (E:=[]) (Q:=refs1056) (Or.inl rfl) (by decide +kernel) refs1056ok
def refs128 : List (Nat × Nat) := [(132, 11), (160, 11)]
theorem refs128ok : ∀ e∈refs128, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res132
  · exact res160
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128 : Imp [] 128 12 := imp_okE (e:=(128,12)) (E:=[]) (Q:=refs128) (Or.inl rfl) (by decide +kernel) refs128ok
def refs1024 : List (Nat × Nat) := [(1028, 11), (1056, 11)]
theorem refs1024ok : ∀ e∈refs1024, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1024,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1028
  · exact res1056
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1024 : Imp [] 1024 12 := imp_okE (e:=(1024,12)) (E:=[]) (Q:=refs1024) (Or.inl rfl) (by decide +kernel) refs1024ok
def allRefs : List (Nat × Nat) := [(128, 12), (1024, 12)]
theorem allRefsProof : ∀ e∈allRefs, Imp [] e.1 e.2 := by
  intro e h
  simp only [allRefs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res128
  · exact res1024
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0 : Imp [] 0 13 := imp_okE (e:=(0,13)) (E:=[]) (Q:=allRefs) (Or.inl rfl) (by decide +kernel) allRefsProof
def C0 : Circuit := ⟨[⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [17, 1]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.or, [18, 7]⟩, ⟨GateOp.and, [20, 16]⟩, ⟨GateOp.or, [21, 5]⟩, ⟨GateOp.not, [22]⟩, ⟨GateOp.and, [23, 19]⟩], 24⟩
theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125071__k13_aux.Previous

namespace PEqualNP.Outside.V_meta_125071__k13_aux
open PEqualNP.Outside.V_meta_125071__k13_aux.Previous in
theorem priorValue : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 688348853 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 688348853 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨⟨C0, ok0, by decide +kernel, by decide, by decide, by decide +kernel⟩, ?_⟩
  intro D fan _ hnot right
  by_contra hlt
  exact res0 D.size (by omega) (onRows D fan hnot right)

end PEqualNP.Outside.V_meta_125071__k13_aux

theorem PEqualNP.Outside.V_meta_125071__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 2 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 688348853 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 2 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 688348853 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  obtain ⟨⟨D,fan,back,one,len,rep⟩,lower⟩:=PEqualNP.Outside.V_meta_125071__k13_aux.priorValue
  refine ⟨⟨D,fan,back,one.trans (by decide),len,rep⟩,?_⟩
  intro C basis reads few models
  by_cases single : PEqualNP.NotBracket.notCount C≤1
  · exact lower C basis reads single models
  · have bin:=PEqualNP.Outside.V_meta_125071__k13_aux.totalFloor PEqualNP.Outside.V_meta_125071__k13_aux.numbers C basis models
    have tally:=PEqualNP.Outside.V_meta_125071__k13_aux.Restriction.fee_tally C
    omega