import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Restriction
open Classical
open PEqualNP.CircuitLowerBounds

abbrev Col (T : Type) := T → Bool
def meet {T : Type} (a b : Col T) : Col T := fun t => a t && b t
def join {T : Type} (a b : Col T) : Col T := fun t => a t || b t
def inv {T : Type} (a : Col T) : Col T := fun t => !(a t)

variable {T : Type} [Fintype T]
abbrev Bank (T : Type) := Finset (Col T)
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
def act {T : Type} (isOr : Bool) (a b : Col T) : Col T := if isOr then join a b else meet a b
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

end PEqualNP.Outside.V_meta_125011__k14_aux.Restriction

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def target (i j : Fin 6) := (14708399466:Nat).testBit (6*i.val+j.val)
def witness : Circuit := ⟨[⟨.or,[3, 4]⟩,⟨.or,[6, 8]⟩,⟨.or,[6, 11]⟩,⟨.or,[13, 1]⟩,⟨.and,[12, 14]⟩,⟨.or,[10, 15]⟩,⟨.or,[9, 16]⟩,⟨.or,[17, 2]⟩,⟨.or,[0, 18]⟩,⟨.or,[7, 20]⟩,⟨.or,[15, 20]⟩,⟨.and,[19, 21]⟩,⟨.not,[23]⟩,⟨.and,[22, 24]⟩],25⟩
theorem legal : FanInTwo witness := by simp [FanInTwo,witness]
theorem reads : NestedCover.ReadsBack 12 witness := by decide +kernel
theorem inversions : PEqualNP.NotBracket.notCount witness=1 := by decide +kernel
theorem gates : witness.size=14 := by decide +kernel
theorem allCells : Represents target witness := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Upper

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Duplicate
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents PEqualNP.Outside.V_meta_125011__k14_aux.Restriction
abbrev Cell := Fin 5 × Fin 6
def goal (p : Cell) := (229662058:Nat).testBit (6*p.1.val+p.2.val)
def sourceRow (s : Fin 3) (i : Fin 5) : Fin 6 :=
  if s=1 then (![0,1,2,3,5] : Fin 5 → Fin 6) i else (![0,1,2,4,5] : Fin 5 → Fin 6) i
def hidden (s : Fin 3) (i : Nat) := if s=2 then decide (i=3 ∨ i=4) else false
def dropped (s : Fin 3) : Nat := if s=1 then 4 else 3
def raw (s : Fin 3) (i : Nat) (p : Cell) :=
  if hidden s i then false else (oneEach (sourceRow s p.1) p.2).getD i false
def physical (s : Fin 3) := (List.range 12).map (raw s)
def atom (i : Nat) (p : Cell) := if i<5 then decide (p.1.val=i) else decide (5+p.2.val=i)
def keys (s : Fin 3) : List Nat := if s=2 then [0,1,2,4,5,6,7,8,9,10] else List.range 11
def basis (s : Fin 3) := (keys s).map atom
def AtLeast (s : Fin 3) (k : Nat) := ∀D : Circuit,FanInTwo D → NestedCover.ReadsBack (basis s).length D →
    PEqualNP.NotBracket.notCount D≤1 → Computes (basis s) goal D → k≤D.size
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem agreement : ∀ s p,PEqualNP.Outside.V_meta_125011__k14_aux.Upper.target (sourceRow s p.1) p.2=goal p := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual : ∀ s p (i : Fin 12),hidden s i.val=false →
    (atRow (physical s) p).getD i.val false=(oneEach (sourceRow s p.1) p.2).getD i.val false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rawColumn : ∀s (i : Fin 12),(∀p,raw s i.val p=false) ∨
    ∃j : Fin 11,j.val∈keys s ∧ ∀p,raw s i.val p=atom j.val p := by decide +kernel
theorem supply (s : Fin 3) : ∀x∈physical s,Supplied (basis s).toFinset x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
  rcases rawColumn s ⟨i,List.mem_range.mp hi⟩ with f|⟨j,hj,eq⟩
  · exact Or.inl ⟨false,f⟩
  · right
    rw [show raw s i=atom j.val from funext eq]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j.val,hj,rfl⟩)
theorem nonconstant : ¬Fixed goal := by
  rintro ⟨b,h⟩
  have yes:=h ((0,1):Cell)
  have no:=h ((0,0):Cell)
  change true=b at yes
  change false=b at no
  cases b <;> contradiction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wireGone : ∀s : Fin 3,s≠2 → ∀p : Cell,readCol (physical s) (dropped s) p=false := by decide +kernel
theorem reduce (s : Fin 3) (C : Circuit) (fan : FanInTwo C) (few : PEqualNP.NotBracket.notCount C≤1)
    (rep : Represents PEqualNP.Outside.V_meta_125011__k14_aux.Upper.target C) (unused : ∀i : Fin 12,i.val∈support 12 C → hidden s i.val=false)
    (paid : s=2 ∨ dropped s∈support 12 C) :
    ∃D : Circuit,FanInTwo D ∧ NestedCover.ReadsBack (basis s).length D ∧ PEqualNP.NotBracket.notCount D≤1 ∧
      Computes (basis s) goal D ∧ D.size+(if s=2 then 0 else 1)≤C.size := by
  classical
  have run : Computes (physical s) goal C := by
    intro p
    rw [←agreement s p,←rep]
    have lp : (atRow (physical s) p).length=12 := by simp [atRow,physical]
    have lr : (oneEach (sourceRow s p.1) p.2).length=12 := by simp [oneEach]
    apply eval_compare Eq C 12 _ _ lp lr (fun g _=>preserves_eq g)
    intro i hi
    by_cases lt:i<12
    · exact actual s p ⟨i,lt⟩ (unused _ hi)
    · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
  obtain ⟨D,df,rd,cut,invs,works⟩:=contract_output (basis s) (physical s) C goal fan run nonconstant (supply s)
  refine ⟨D,df,rd,invs.trans few,works,?_⟩
  have len : (physical s).length=12 := by simp [physical]
  rw [len] at cut
  have t1:=fee_tally D
  have t2:=fee_tally C
  by_cases last : s=2
  · rw [if_pos last];omega
  · have used:=paid.resolve_left last
    have fixed : Fixed (readCol (physical s) (dropped s)) := ⟨false,wireGone s last⟩
    have mem : dropped s∈constWires (physical s) (support 12 C) := Finset.mem_filter.mpr ⟨used,fixed⟩
    have h : 0<mass (physical s) (support 12 C) := Finset.card_pos.mpr ⟨_,mem⟩
    rw [if_neg last];omega
theorem fromTwoBounds (k : Nat) (ordinary : AtLeast 0 k) (noWire : AtLeast 2 (k+1))
    (C : Circuit) (fan : FanInTwo C) (few : PEqualNP.NotBracket.notCount C≤1) (rep : Represents PEqualNP.Outside.V_meta_125011__k14_aux.Upper.target C) :
    k+1≤C.size := by
  by_cases first : 3∈support 12 C
  · obtain ⟨D,df,rd,dn,dp,sm⟩:=reduce 0 C fan few rep (fun _ _=>rfl) (Or.inr first)
    have h:=ordinary D df rd dn dp
    change D.size+1≤C.size at sm
    omega
  by_cases second : 4∈support 12 C
  · obtain ⟨D,df,rd,dn,dp,sm⟩:=reduce 1 C fan few rep (fun _ _=>rfl) (Or.inr second)
    have h:=ordinary D df rd dn dp
    change D.size+1≤C.size at sm
    omega
  have unused : ∀i : Fin 12,i.val∈support 12 C → hidden 2 i.val=false := by
    intro i hi
    change decide (i.val=3 ∨ i.val=4)=false
    apply decide_eq_false_iff_not.mpr
    rintro (h|h)
    · exact first (h ▸ hi)
    · exact second (h ▸ hi)
  obtain ⟨D,df,rd,dn,dp,sm⟩:=reduce 2 C fan few rep unused (Or.inl rfl)
  have h:=noWire D df rd dn dp
  change D.size+0≤C.size at sm
  omega
end PEqualNP.Outside.V_meta_125011__k14_aux.Duplicate

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Duplicate
theorem exactFromTwo (ordinary : AtLeast 0 13) (sparse : AtLeast 2 14) :
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨Upper.witness,Upper.legal,Upper.reads,by rw [Upper.inversions],Upper.gates.le,Upper.allCells⟩,?_⟩
  intro C fan _ few rep
  exact fromTwoBounds 13 ordinary sparse C fan few rep
end PEqualNP.Outside.V_meta_125011__k14_aux.Duplicate

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Lanes

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => build k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k nu (insert z av)) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k nu' (insert z av))

def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, 0, av0, av => av ⊆ av0
  | 0, _ + 1, _, _ => False
  | u + 1, nu, av0, av => reachAv u nu av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u nu (insert z av0) av) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u nu' (insert z av0) av)

def stepOk (isU : Bool) (A : Finset α) (z : α) : Prop :=
  if isU then (∃ a, A = {a} ∧ z ∈ uop a) else (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b)

def liveStep (s : Finset α) (isU : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s' isU, liveStep bop uop s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'

variable {bop uop goal}

theorem build_mono {k n nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : k ≤ n) :
    build bop uop goal n nu av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k nu mu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : nu ≤ mu) :
    build bop uop goal k mu av := by
  induction k generalizing nu mu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact Or.inr (Or.inr ⟨mu', rfl, a, ha, z, hz, ih tail (by omega)⟩)

theorem build_subset {k nu : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u nu : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u nu av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u nu av0 av2 := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact hsub.trans h
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u nu_u m nu_m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u nu_u av0 av) (hb : build bop uop goal m nu_m av) :
    build bop uop goal (u + m) (nu_u + nu_m) av0 := by
  induction u generalizing nu_u av0 with
  | zero =>
    cases nu_u with
    | zero => simpa using build_subset hb hr
    | succ _ => exact False.elim hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · rw [Nat.succ_add]
      exact Or.inr (Or.inr ⟨nu' + nu_m, rfl, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av) :
    reachAv bop uop (u + 1) nu av0 av := Or.inl h

theorem reachAv_snoc_bop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) nu av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', hnu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) (nu + 1) av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inr ⟨0, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu' + 1, rfl, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u nu : ℕ} {av0 s s' : Finset α} {isU : Bool} {z : α}
    (hr : reachAv bop uop u nu av0 s) (hs : liveStep bop uop s isU z s') :
    reachAv bop uop (u + 1) (nu + if isU then 1 else 0) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU
  · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · simp only [stepOk, ↓reduceIte] at hok
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTrace_mono_u {nu mu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal nu zs s) (hle : nu ≤ mu) :
    liveTrace bop uop goal mu zs s := by
  induction zs generalizing nu mu s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, hst, htl⟩
    cases isU
    · exact ⟨s', false, hst, ih htl hle⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact ⟨s', true, hst, ⟨mu', rfl, ih htl' (by omega)⟩⟩

theorem compress_trace {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, false,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono_u htr (Nat.le_succ nu')⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, true,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, nu', rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    build bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset (ih htl) hsub⟩)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      exact Or.inr (Or.inr ⟨nu', rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset (ih htl') hsub⟩)

theorem liveTrace_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht : (insert z rest).card ≤ zs.length + 1 := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨nu', _, htl'⟩; exact ih htl'
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, _⟩
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ : ∃ w ∈ insert z rest, D w := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨_, _, htl'⟩; exact ih htl'
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases isU
      · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · simp only [stepOk, ↓reduceIte] at hok
        rcases hok with ⟨a, rfl, hz⟩
        exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_zero_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · rcases htl with ⟨_, h0, _⟩; simp at h0

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, hz⟩
      have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      rcases htl with ⟨_, _, htl'⟩
      have ht := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at ht
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (isU : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s' isU, liveStepPor bop uop ls s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ livePor nu' z zs s') else livePor nu z zs s'

variable {bop uop goal}

theorem livePor_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal nu ls zs s) :
    liveTrace bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    cases isU
    · exact ⟨s', false, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      exact ⟨s', true, ⟨A, rest, hok, hz, hs, hs'⟩, nu', rfl, ih htl'⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 u1 z1 s1) (h2 : liveStep bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | [], nu0, s0, nu1, s => nu1 = nu0 ∧ s = s0
  | z :: zs, nu0, s0, nu2, s2 => ∃ sm isU nu1, liveStep bop uop s0 isU z sm ∧
      (if isU then nu0 = nu1 + 1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2

lemma traceReach_append {p q : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : traceReach bop uop q nu1 s1 nu2 s2) :
    traceReach bop uop (p ++ q) nu0 s0 nu2 s2 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    exact ⟨sm, isU, nu', hs, hnu, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ} {isU : Bool} {z : ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveStep bop uop s1 isU z s2)
    (hnu : if isU then nu1 = nu2 + 1 else nu2 = nu1) :
    traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2 :=
  traceReach_append h1 ⟨s2, isU, nu2, h2, hnu, rfl, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {nu0 nu1 : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveTrace bop uop goal nu1 q s1) :
    liveTrace bop uop goal nu0 (p ++ q) s0 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu; subst hnu
      exact ⟨sm, false, hs, ih htr⟩
    · simp only [↓reduceIte] at hnu
      exact ⟨sm, true, hs, nu', hnu, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {nu0 nu1 : ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p nu0 s0 nu1 s) :
    ∃ nu_u : ℕ, nu_u + nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u nu_u nua : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
      ∃ nu_v : ℕ, nu_v + nu1 = nu_u + nua ∧ reachAv bop uop (u + p.length) nu_v av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u nu_u nua s1 s2 hr ⟨rfl, rfl⟩
      exact ⟨nu_u, rfl, by simpa using hr⟩
    | cons z p ih =>
      intro u nu_u nua s1 s2 hr ⟨sm, isU, nub, hst, hnu, htr⟩
      have hr' := liveStep_reachAv hr hst
      obtain ⟨nu_v, heq, hres⟩ := ih (u + 1) (nu_u + if isU then 1 else 0) nub sm s2 hr' htr
      refine ⟨nu_v, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres⟩
      cases isU <;> simp at hnu heq ⊢ <;> omega
  obtain ⟨nu_u, heq, hres⟩ := go p 0 0 nu0 s0 s h0 h
  exact ⟨nu_u, by omega, by simpa using hres⟩

lemma suffix_por_of_min {t nu0 : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal nu0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (nu : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx nu0 s0 nu s →
      liveTrace bop uop goal nu sfx s →
      livePor bop uop goal nu (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx nu s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx nu s heq_full hlen hreach htr
    rcases htr with ⟨s_next, u2, hst2, htl⟩
    obtain ⟨nu_tl, hnu2, htr_tl⟩ : ∃ nu_tl : ℕ, (if u2 then nu = nu_tl + 1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next := by
      cases u2
      · exact ⟨nu, rfl, htl⟩
      · rcases htl with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ nu_p s_prev u1, traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
            liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
          rw [hp] at hreach
          have go : ∀ L (nu_cur : ℕ) (s_cur : Finset ℕ),
              traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
              ∃ nu_p s_prev u1, traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
                liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
            intro L; induction L with
            | nil =>
              intro nu_cur s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, u1, nu1, hs1, hnu1, hsm⟩
              rcases hsm with ⟨rfl, rfl⟩
              exact ⟨nu_cur, s_cur, u1, ⟨rfl, rfl⟩, hs1, by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
            | cons u us ihp =>
              intro nu_cur s_cur hr
              rcases hr with ⟨sm, uu, nuu, hsu, hnuu, htr_u⟩
              obtain ⟨nu_p, s_prev, u1, htr_p, hst1, hnu1⟩ := ihp nuu sm htr_u
              exact ⟨nu_p, s_prev, u1, ⟨sm, uu, nuu, hsu, hnuu, htr_p⟩, hst1, hnu1⟩
          exact go prev_rev.reverse nu0 s0 hreach
        obtain ⟨nu_p, s_prev, u1, hr_prev, hst1, hnu1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · obtain ⟨nu_u, hnu_u, hr_av0⟩ := traceReach_reachAv hs0 hr_prev
          have hr_av := reachAv_subset_right hr_av0 hs'sub
          have htr_short : liveTrace bop uop goal nu_p (z1 :: sfx) s' := by
            cases u1
            · rw [← hnu1]; refine ⟨s_next, false, hst_short, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
            · refine ⟨s_next, true, hst_short, nu, hnu1, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
          have hb_tl : build bop uop goal (1 + sfx.length) nu_p s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu0 av0 := by
            simpa [hnu_u] using reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have hnu_swap : ∃ nu_m, (if u2 then nu_p = nu_m + 1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl + 1 else nu_tl = nu_m) := by
            cases u1 <;> cases u2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu1 hnu2 ⊢
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl, by omega, rfl⟩
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl + 1, by omega, rfl⟩
          obtain ⟨nu_m, hnu_a, hnu_b⟩ := hnu_swap
          have htr_sub : liveTrace bop uop goal nu_p (z2 :: z1 :: sfx) s_prev := by
            cases u2 <;> cases u1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu_a hnu_b ⊢
            · exact ⟨sm, false, hst_a, s_next, false, hst_b, hnu_a ▸ hnu_b ▸ htr_tl⟩
            · exact ⟨sm, false, hst_a, s_next, true, hst_b, nu_tl, hnu_a ▸ hnu_b, htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, false, hst_b, hnu_b ▸ htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, true, hst_b, nu_tl, hnu_b, htr_tl⟩
          have htr_ys : liveTrace bop uop goal nu0 ys s0 :=
            traceReach_to_liveTrace hr_prev htr_sub
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next :=
      traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu2; subst hnu2
      exact ⟨s_next, false, hpor2, htl_por⟩
    · simp only [↓reduceIte] at hnu2
      exact ⟨s_next, true, hpor2, nu_tl, hnu2, htl_por⟩

theorem exists_min_por {k nu : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] nu s rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor

end Por

section Lists

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m nu_m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
        build (bopM M') (uopM M') (target &&& M') m nu_m av := by
  intro nu zs; induction zs generalizing nu with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, 0, by simp [hfc], Nat.zero_le _, ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', num', ?_, hnum', hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, hnum', hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, num', by simp only [List.length_cons]; omega, hnum',
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
        exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl' hinv'
          exact ⟨m' + 1, num' + 1, by simp only [List.length_cons]; omega, Nat.succ_le_succ hnum',
            Or.inr (Or.inr ⟨num', rfl, a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (allowU : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (allowU : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target))))))
               allowU)))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz nextB ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz nextU ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def stepF0 (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
          (Nat.beq (ncuts false ws) m60))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsL0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq (ncuts false st0.ws) m60 then
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else []

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk nextB nextU st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws) ||
        (kidsLU cell m60 guard nk st0).any (fun s => nextU s.ls s.pz s.ws)) := by
  unfold stepF kidsLB kidsLU
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq, Bool.or_assoc]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem stepF0_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF0 cell target m60 guard nk nextB st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL0 cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws)) := by
  unfold stepF0 kidsL0
  simp only [st_eq, orB_eq, brec, bOuter_eq]
  congr 1
  cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  cases hnu : Nat.beq nu 0
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live_zero {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      have htcard := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl' ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W (!Nat.beq nu 0) target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have htl' : insert z rest = {target} := by
      cases isU
      · exact htl
      · rcases htl with ⟨_, _, htl'⟩; exact htl'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl'
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl')
    subst hzg
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, _⟩
      have hnu_pos : Nat.beq (nu' + 1) 0 = false := rfl
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hnu_pos, hx, hae]

lemma reach2W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W (!Nat.beq nu 0) M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, u1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, htl1⟩
      obtain ⟨nu1, hnu1, s2, u2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl2⟩ :
          ∃ nu1, (if u1 then nu = nu1 + 1 else nu1 = nu) ∧
            ∃ s2 u2, liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
              (if u2 then ∃ nu2, nu1 = nu2 + 1 ∧ s2 = {target} else s2 = {target}) := by
        cases u1
        · rcases htl1 with ⟨s2, u2, hs2, htl2⟩
          cases u2
          · exact ⟨nu, rfl, s2, false, hs2, htl2⟩
          · rcases htl2 with ⟨nu2, rfl, htl2'⟩; exact ⟨nu2 + 1, rfl, s2, true, hs2, nu2, rfl, htl2'⟩
        · rcases htl1 with ⟨nu1, rfl, s2, u2, hs2, htl2⟩
          exact ⟨nu1, rfl, s2, u2, hs2, htl2⟩
      have htl : insert z2 rest2 = {target} := by
        cases u2
        · exact htl2
        · rcases htl2 with ⟨_, _, htl'⟩; exact htl'
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            rcases htl2 with ⟨nu2, hnu2, _⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu2, hnu1.symm.trans hnu2⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu1, hnu1⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, _⟩
            exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exfalso
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · simp only [stepOk, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (nuL nu k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u nu_u : ℕ, ∃ av : Finset ℕ,
      nu_u + nu ≤ nuL ∧
      reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, num, hm_le, hnum_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := build_mono_u (reachAv_build hr_av hb_m) (by omega : nu_u + num ≤ nuL)
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL nu k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes nuL nu (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, nu_u, av, hnu_le, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, nu_u, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hnu_le, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, nu_u, av, hnu_le, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {nuL nu k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes nuL (nu + 1) (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, nu_u, av, by omega, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, nu_u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, nu_u, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', nu_u', av', hnu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ isU : Bool, ∃ nu' : ℕ, ∃ c ∈
      (if Nat.beq nu 0 then kidsL0 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else if isU then kidsLU M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩),
      (if isU then nu = nu' + 1 else nu' = nu) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes nuL nu' (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target nu' c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', isU, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    obtain ⟨nu', hnu_eq, htl_por'⟩ : ∃ nu', (if isU then nu = nu' + 1 else nu' = nu) ∧
        livePor (bopM M) (uopM M) target nu' z zs' (insert z rest) := by
      cases isU
      · exact ⟨nu, rfl, htl_por⟩
      · rcases htl_por with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have htl_tr := livePor_to_trace htl_por'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnu_eq
      subst nu'
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes nuL nu (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target nu c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes nuL nu (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por'⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      cases hnu0 : Nat.beq nu 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold kidsLB; simp only [lenW_eq]
        split_ifs with htight hcut0
        · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
          have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
              (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
            intro cws hnc hwfc hfc
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : cws.length = k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
            exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
      · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
        unfold kidsL0; simp only [lenW_eq]
        have hcut_w : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
        simp only [hcut_w, ↓reduceIte]
        have hcut_c : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun _ _ hwfc hfc =>
          ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, rfl, hz⟩
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact hinv) hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      have hnu_pos : Nat.beq nu 0 = false := by
        obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu', by simp at hnu_eq; exact hnu_eq⟩
        rfl
      have hmem_lu : ⟨z, cpz, cws⟩ ∈ kidsLU M m60 gd (k + 2) ⟨ls, pz, ws⟩ := by
        unfold kidsLU; simp only [lenW_eq]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]; exact hmem_un
      simp only [hnu_pos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, nu', ⟨z, cpz, cws⟩, hmem_lu, by simp at hnu_eq; exact hnu_eq, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por'⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
    ∀ (k nu ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes nuL nu k pz ws →
      livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nu ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nu ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro nu ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive := fun _ => Bool)
          (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, Bool.false_eq_true, ↓reduceIte] at hc
            cases isU
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc hnu_eq
              subst nu'
              left; right; rw [List.any_eq_true]
              exact ⟨c, hc, ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · simp only [↓reduceIte] at hc hnu_eq
              have hnu'_sub : Nat.sub nu 1 = nu' := by rw [hnu_eq]; rfl
              right; rw [List.any_eq_true]
              exact ⟨c, hc, hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
          dsimp only
          have hst := stepF0_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, ↓reduceIte] at hc
            have hnotU : isU = false := by
              cases isU
              · rfl
              · simp at hnu_eq; omega
            subst hnotU
            have hnu'0 : nu' = 0 := by simp at hnu_eq; omega
            subst hnu'0
            right; rw [List.any_eq_true]
            exact ⟨c, hc, ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

end PEqualNP.Outside.V_meta_125011__k14_aux.Lanes

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
structure Domain where
  width : Nat
  target : Nat
  inputs : List Nat
def domainMask (d : Domain) := 2^d.width-1
theorem testBit_domain (d : Domain) (r : Nat) : (domainMask d).testBit r=decide (r<d.width) := by
  rw [domainMask,Nat.testBit_two_pow_sub_one]
def avM (d : Domain) (M : ℕ) : Finset ℕ := (d.inputs.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (d : Domain) (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (d.target &&& M) k nu ((avM d) M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (d : Domain) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range d.width)
  let raw := (d.inputs.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (d : Domain) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range d.width)
  Nat.beq (Nat.land M (domainMask d)) M &&
  Nat.beq target (Nat.land d.target M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land d.target p.1) 0 && !Nat.beq (Nat.land d.target p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  d.inputs.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (d.inputs.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat (d : Domain) {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : (checkNode d) M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, (SubRefute d) p.1 (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    (SubRefute d) M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range d.width)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range d.width)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu ((avM d) p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = d.target &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM d) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, (avM d) (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < d.width, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < d.width
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_domain] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < d.width, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < d.width
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_domain] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

end PEqualNP.Outside.V_meta_125011__k14_aux.Lanes

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_above (d : Domain) {W : List (List Bool)} (hN : W.length = d.width) (i r : ℕ) (hr : d.width ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL (d : Domain) {x : ℕ} (hx : ∀ r, d.width ≤ r → x.testBit r = false) : x &&& (domainMask d) = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_domain]
  by_cases h : r < d.width <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL (d : Domain) {x : ℕ} (hx : ∀ r, d.width ≤ r → x.testBit r = false) : x ||| (domainMask d) = (domainMask d) := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_domain]
  by_cases h : r < d.width <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new (d : Domain) {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = d.width) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < d.width → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (d.width ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM (d : Domain) {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = d.width) (av : Finset ℕ) (hinv : ∀ i, inAvailM (domainMask d) av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM (domainMask d) av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM (domainMask d) a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM (domainMask d) a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := (beh_above d) hN
  have hmk : ∀ r, d.width ≤ r → (domainMask d).testBit r = false := fun r hr => by rw [testBit_domain]; simp; omega
  have hmk' : ∀ r, r < d.width → (domainMask d).testBit r = true := fun r hr => by rw [testBit_domain]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨(domainMask d), Or.inl (Or.inr (Or.inl rfl)), (beh_new d) hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), (beh_new d) hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨(domainMask d), Or.inl (Or.inr (Or.inl rfl)), (beh_new d) hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), (beh_new d) hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), (beh_new d) hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨(domainMask d) ^^^ beh W i, ?_, (beh_new d) hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : (domainMask d) ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : (domainMask d) ^^^ beh W i = (domainMask d)
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, (beh_new d) hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = (domainMask d)
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, (land_CELL d) (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, (land_CELL d) (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, (beh_new d) hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = (domainMask d)
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, (lor_CELL d) (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, (lor_CELL d) (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨(domainMask d) ^^^ beh W i, ?_, (beh_new d) hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : (domainMask d) ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : (domainMask d) ^^^ beh W i = (domainMask d)
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

theorem to_buildM (d : Domain) (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : d.target ≠ 0) (ht1 : d.target ≠ (domainMask d)) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = d.width →
      (∀ i, inAvailM (domainMask d) av (beh W i)) → ∀ o, beh (stepAll gs W) o = d.target →
      build (bopM (domainMask d)) (uopM (domainMask d)) d.target gs.length (uCount gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := (gate_stepM d) hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = d.width := by simp [hN]
    rw [List.length_cons]
    have huc_le : uCount gs ≤ uCount (g :: gs) := by
      unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM (domainMask d) av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact build_mono_u (Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)) huc_le
    · have hinv' : ∀ i, inAvailM (domainMask d) (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact build_mono_u (Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)) huc_le
    · have hinv' : ∀ i, inAvailM (domainMask d) (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have huc_eq : uCount (g :: gs) = uCount gs + 1 := by
        unfold uCount; rw [List.filter_cons]; simp [hnot, isNotOp]
      exact Or.inr (Or.inr ⟨uCount gs, huc_eq, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

theorem unaryCountExact (C : Circuit) : uCount C.gates=PEqualNP.NotBracket.notCount C := by
  unfold uCount PEqualNP.NotBracket.notCount
  apply congrArg List.length
  apply List.filter_congr
  rintro ⟨op,ins⟩ _
  cases op <;> simp [isNotOp]
theorem excludedCircuit (d : Domain) (K n : Nat) (X : List (List Bool))
    (proper : d.target≠0 ∧ d.target≠domainMask d ∧ d.target &&& domainMask d=d.target)
    (sizes : ∀w∈X,w.length=n) (width : X.length=d.width)
    (supply : ∀i,inAvailM (domainMask d) (avM d (domainMask d)) (beh X i))
    (none : SubRefute d (domainMask d) K 1) (C : Circuit) (fan : FanInTwo C) (few : PEqualNP.NotBracket.notCount C≤1)
    (correct : beh (stepAll C.gates X) C.output=d.target) : K+1≤C.size := by
  by_contra! short
  have legal : ∀g∈C.gates,okGateN g := by
    intro g hg
    obtain ⟨ops,arity⟩:=fan g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ops,arity⟩
  have cost : C.gates.length≤K := by change C.size≤K;omega
  have invs : uCount C.gates≤1 := by rw [unaryCountExact];exact few
  have program:=build_mono_u (build_mono (to_buildM d C.gates legal proper.1 proper.2.1 n X _ sizes width supply C.output correct) cost) invs
  apply none
  simpa only [proper.2.2] using program
end PEqualNP.Outside.V_meta_125011__k14_aux.Lanes

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def basis : Domain := ⟨30,372045878,[34636833, 69273666, 138547332, 277094664, 554189328, 31, 992, 31744, 1015808, 32505856, 1040187392]⟩
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.OrdinaryQuotient
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Duplicate
def cells : List Cell := [(0,0),(1,0),(2,0),(3,0),(4,0),(0,1),(1,1),(2,1),(3,1),(4,1),(0,2),(1,2),(2,2),(3,2),(4,2),(0,3),(1,3),(2,3),(3,3),(4,3),(0,4),(1,4),(2,4),(3,4),(4,4),(0,5),(1,5),(2,5),(3,5),(4,5)]
def samples := cells.map (fun p=>PEqualNP.Outside.V_meta_125011__k14_aux.Restriction.atRow (PEqualNP.Outside.V_meta_125011__k14_aux.Duplicate.basis 0) p)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sizeOK : ∀v∈samples,v.length=11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem widthOK : samples.length=PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis.width := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem properTarget : PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis.target≠0 ∧ PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis.target≠domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis ∧
    PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis.target &&& domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis=PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis.target := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem labels : enc (cells.map goal)=PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis.target := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem available : ∀k : Fin 11,inAvailM (domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis) (avM PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis (domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis)) (beh samples k.val) := by
  unfold inAvailM
  decide +kernel
theorem allInputs (j : Nat) : inAvailM (domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis) (avM PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis (domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis)) (beh samples j) := by
  by_cases h:j<11
  · exact available ⟨j,h⟩
  · exact Or.inl (beh_beyond sizeOK (by omega))
theorem applies (verified : SubRefute PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis (domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis) 12 1) : AtLeast 0 13 := by
  intro D fan _ few computes
  have found : beh (stepAll D.gates samples) D.output=PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis.target := by
    rw [←labels,beh,stepAll_eq]
    congr 1
    unfold samples
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun j _=>computes j)
  exact excludedCircuit PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis 12 11 samples properTarget sizeOK widthOK allInputs verified D fan few found
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.OrdinaryQuotient

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def basis : Domain := ⟨30,239727708,[69273666, 138547332, 277094664, 554189328, 31, 992, 31744, 1015808, 32505856, 1040187392]⟩
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.SparseQuotient
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Duplicate
def cells : List Cell := [(3,0),(0,0),(1,0),(2,0),(4,0),(3,1),(0,1),(1,1),(2,1),(4,1),(3,2),(0,2),(1,2),(2,2),(4,2),(3,3),(0,3),(1,3),(2,3),(4,3),(3,4),(0,4),(1,4),(2,4),(4,4),(3,5),(0,5),(1,5),(2,5),(4,5)]
def samples := cells.map (fun p=>PEqualNP.Outside.V_meta_125011__k14_aux.Restriction.atRow (PEqualNP.Outside.V_meta_125011__k14_aux.Duplicate.basis 2) p)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sizeOK : ∀v∈samples,v.length=10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem widthOK : samples.length=PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis.width := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem properTarget : PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis.target≠0 ∧ PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis.target≠domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis ∧
    PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis.target &&& domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis=PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis.target := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem labels : enc (cells.map goal)=PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis.target := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem available : ∀k : Fin 10,inAvailM (domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis) (avM PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis (domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis)) (beh samples k.val) := by
  unfold inAvailM
  decide +kernel
theorem allInputs (j : Nat) : inAvailM (domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis) (avM PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis (domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis)) (beh samples j) := by
  by_cases h:j<10
  · exact available ⟨j,h⟩
  · exact Or.inl (beh_beyond sizeOK (by omega))
theorem applies (verified : SubRefute PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis (domainMask PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis) 13 1) : AtLeast 2 14 := by
  intro D fan _ few computes
  have found : beh (stepAll D.gates samples) D.output=PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis.target := by
    rw [←labels,beh,stepAll_eq]
    congr 1
    unfold samples
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun j _=>computes j)
  exact excludedCircuit PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis 13 10 samples properTarget sizeOK widthOK allInputs verified D fan few found
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.SparseQuotient

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def RootProof (M target ngoal flags guard K nu : Nat) (s : St) : Prop :=
  (∀zs : List Nat,zs.length≤K → ¬liveTrace (bopM M) (uopM M) target nu zs (s.ws.map W.tt).toFinset) ∨
  (!noptF M target ngoal flags guard K nu s.ls s.pz s.ws)=true
theorem proveFromStocks (d : Domain) {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : (checkNode d) M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, (SubRefute d) p.1 (p.2 - 1) nu)
    (hRoots : ∀s∈((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l=>(⟨0,Nat.sub binit (sumC l),l⟩ : St))),
      RootProof M target ngoal m60 guard K nu s) :
    (SubRefute d) M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range d.width)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range d.width)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu ((avM d) p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = d.target &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM d) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, (avM d) (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < d.width, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < d.width
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_domain] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < d.width, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < d.width
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_domain] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have result:=hRoots ⟨0,Nat.sub binit (sumC l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
  rcases result with impossible|h2
  · exact impossible zs hzs_le htr'
  · have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
    rw [← hngoal, ← hm60, ← hguard] at h1
    change !noptF M target ngoal m60 guard K nu 0 (binit-sumC l) l=true at h2
    rw [h1] at h2;exact Bool.noConfusion h2
theorem impossibleOnFace (d : Domain) (M target cut K nu charge : Nat) (st : St)
    (contained : cut &&& M=cut) (valid : target &&& cut≠0 ∧ target &&& cut≠cut)
    (same : d.target &&& cut=target &&& cut)
    (available : ∀x∈(st.ws.map W.tt).toFinset,inAvailM cut (avM d cut) (x &&& cut))
    (fixed : charge≤((st.ws.map W.tt).toFinset.filter (fun v=>isFlatOn cut v=true)).card)
    (low : SubRefute d cut (K-charge) nu) :
    ∀zs : List Nat,zs.length≤K → ¬liveTrace (bopM M) (uopM M) target nu zs (st.ws.map W.tt).toFinset := by
  intro zs short trace
  obtain ⟨n,u,cost,unary,run⟩:=liveTrace_proj_submat contained valid.1 valid.2 zs _ (avM d cut) trace available
  apply low
  rw [same]
  exact build_mono_u (build_mono run (by omega : n≤K-charge)) unary
end PEqualNP.Outside.V_meta_125011__k14_aux.Lanes

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def basis : Domain := ⟨30,372045878,[34636833, 69273666, 138547332, 277094664, 554189328, 31, 992, 31744, 1015808, 32505856, 1040187392]⟩
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def basis : Domain := ⟨30,372045878,[34636833, 69273666, 138547332, 277094664, 554189328, 31, 992, 31744, 1015808, 32505856]⟩
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.TwoFaces
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
abbrev base := PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.basis
def cell : Nat := 1073741823
def goal : Nat := 372045878
def opposite : Nat := 701695945
def flags : Nat := 2^225-1
def inputs := mkInpw base cell goal []
def liveRoots : List St := (inputs.sublists.filter (okRoot flags 0 0 12)).map (fun l=>⟨0,0-sumC l,l⟩)
def state (j : Fin 42) : St := liveRoots.getD j.val ⟨0,0,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem correct : checkNode base cell goal opposite flags 0 0 12 [] inputs=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem count : liveRoots.length=42 := by decide +kernel
def canUse41 (s : St) : Prop :=
    (∀w∈(s.ws.map W.tt).toFinset,inAvailM 33554431 (avM PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.basis 33554431) (w &&& 33554431)) ∧
    1≤((s.ws.map W.tt).toFinset.filter (fun w=>isFlatOn 33554431 w=true)).card
theorem from41 (s : St) (fits : canUse41 s) (h : SubRefute PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.basis 33554431 11 1) :
    RootProof cell goal opposite flags 0 12 1 s := by
  left
  exact impossibleOnFace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.basis cell goal 33554431 12 1 1 s (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fits.1 fits.2 h
def canUse5 (s : St) : Prop :=
    (∀w∈(s.ws.map W.tt).toFinset,inAvailM 1041235967 (avM PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005.basis 1041235967) (w &&& 1041235967)) ∧
    1≤((s.ws.map W.tt).toFinset.filter (fun w=>isFlatOn 1041235967 w=true)).card
theorem from5 (s : St) (fits : canUse5 s) (h : SubRefute PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005.basis 1041235967 11 1) :
    RootProof cell goal opposite flags 0 12 1 s := by
  left
  exact impossibleOnFace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005.basis cell goal 1041235967 12 1 1 s (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fits.1 fits.2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀j : Fin 42,canUse41 (state j) ∨ canUse5 (state j) := by
  unfold canUse41 canUse5 inAvailM
  decide +kernel
theorem fromFaces
    (h41 : SubRefute PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.basis 33554431 11 1)
    (h5 : SubRefute PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005.basis 1041235967 11 1)
    : SubRefute base cell 12 1 := by
  apply proveFromStocks base correct (by simp)
  change ∀s∈liveRoots,RootProof cell goal opposite flags 0 12 1 s
  intro s hs
  obtain ⟨i,hi,eq⟩:=List.getElem_of_mem hs
  let j : Fin 42 := ⟨i,by rw [count] at hi;exact hi⟩
  have e : state j=s := by change liveRoots.getD i _=s;rw [List.getD_eq_getElem _ _ hi,eq]
  rw [←e]
  rcases cover j with leftCase|rightCase
  · exact from41 _ leftCase h41
  · exact from5 _ rightCase h5
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.TwoFaces

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
structure Entry where
  mask : Nat
  budget : Nat
  lanes : List (Nat×Nat)
def key (e : Entry) := (e.mask,e.budget+1)
def nodeOK (d : Domain) (e : Entry) : Bool :=
  let t:=Nat.land d.target e.mask
  let neg:=Nat.xor e.mask t
  let m60:=2^(mkPairs e.mask t (List.range d.width)).length-1
  let guard:=packedGuard e.lanes.length
  let initial:=packedBInit e.budget e.lanes
  let xs:=mkInpw d e.mask t e.lanes
  checkNode d e.mask t neg m60 guard initial e.budget e.lanes xs &&
    ((xs.sublists.filter (okRoot m60 guard initial e.budget)).map (fun v=>(⟨0,Nat.sub initial (sumC v),v⟩:St))).all
      (fun state=> !noptF e.mask t neg m60 guard e.budget 1 state.ls state.pz state.ws)
theorem sound (d : Domain) (e : Entry) (h : nodeOK d e=true)
    (parents : ∀p∈e.lanes,SubRefute d p.1 (p.2-1) 1) : SubRefute d e.mask e.budget 1 := by
  unfold nodeOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨cfg,states⟩:=h
  exact prove_submat d cfg parents states
def linked : List (Nat×Nat) → List Entry → Bool
  | _,[] => true
  | past,e::es => e.lanes.all (fun p=>past.contains p) && linked (key e::past) es
theorem derive (d : Domain) : ∀ (es : List Entry) (past : List (Nat×Nat)),
    (∀p∈past,SubRefute d p.1 (p.2-1) 1) → linked past es=true → es.all (nodeOK d)=true →
    ∀e∈es,SubRefute d e.mask e.budget 1 := by
  intro es;induction es with
  | nil => simp
  | cons a tail ih =>
    intro past prior links tests e he
    simp only [linked,Bool.and_eq_true] at links
    simp only [List.all_cons,Bool.and_eq_true] at tests
    obtain ⟨parents,remain⟩:=links
    obtain ⟨here,after⟩:=tests
    have done : SubRefute d a.mask a.budget 1 := sound d a here (fun p hp=> prior p (by
      have hit:=List.all_eq_true.mp parents p hp
      simpa using hit))
    rcases List.mem_cons.mp he with eq|rest
    · subst e;exact done
    · apply ih (key a::past) _ remain after e rest
      intro p hp
      rcases List.mem_cons.mp hp with eq|old
      · subst p;simpa [key] using done
      · exact prior p old
end PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
abbrev domain := PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.basis
def table : List Entry := [
⟨0x63,2,[]⟩,
⟨0x231,2,[]⟩,
⟨0x18003,2,[]⟩,
⟨0x88231,3,[]⟩,
⟨0x98013,3,[]⟩,
⟨0x98273,5,[(0x63,3),(0x231,3),(0x18003,3),(0x88231,4),(0x98013,4)]⟩,
⟨0x318000,2,[]⟩,
⟨0x1290000,2,[]⟩,
⟨0x1290012,3,[]⟩,
⟨0x1398013,5,[(0x18003,3),(0x318000,3),(0x1290000,3),(0x98013,4),(0x1290012,4)]⟩,
⟨0x300060,2,[]⟩,
⟨0x273,3,[]⟩,
⟨0x300063,3,[]⟩,
⟨0x1300273,5,[(0x63,3),(0x231,3),(0x300060,3),(0x273,4),(0x300063,4)]⟩,
⟨0x318060,3,[]⟩,
⟨0x1398000,3,[]⟩,
⟨0x1398260,5,[(0x300060,3),(0x318000,3),(0x1290000,3),(0x318060,4),(0x1398000,4)]⟩,
⟨0x1398273,7,[(0x98273,6),(0x1398013,6),(0x1300273,6),(0x1398260,6),(0x63,3),(0x231,3),(0x18003,3),(0x300060,3),(0x318000,3),(0x1290000,3),(0x88231,4),(0x98013,4)]⟩,
⟨0xc60,2,[]⟩,
⟨0x2520,2,[]⟩,
⟨0x18c00,2,[]⟩,
⟨0x4a520,3,[]⟩,
⟨0x5ac00,3,[]⟩,
⟨0x5ad60,5,[(0xc60,3),(0x2520,3),(0x18c00,3),(0x4a520,4),(0x5ac00,4)]⟩,
⟨0xa50000,2,[]⟩,
⟨0xa52800,3,[]⟩,
⟨0xb5ac00,5,[(0x18c00,3),(0x318000,3),(0xa50000,3),(0x5ac00,4),(0xa52800,4)]⟩,
⟨0x2d60,3,[]⟩,
⟨0x300c60,3,[]⟩,
⟨0xb02d60,5,[(0xc60,3),(0x2520,3),(0x300060,3),(0x2d60,4),(0x300c60,4)]⟩,
⟨0xb58000,3,[]⟩,
⟨0xb58160,5,[(0x300060,3),(0x318000,3),(0xa50000,3),(0x318060,4),(0xb58000,4)]⟩,
⟨0xb5ad60,7,[(0x5ad60,6),(0xb5ac00,6),(0xb02d60,6),(0xb58160,6),(0xc60,3),(0x2520,3),(0x18c00,3),(0x300060,3),(0x318000,3),(0xa50000,3),(0x4a520,4),(0x5ac00,4)]⟩,
⟨0x4620,2,[]⟩,
⟨0x8c620,3,[]⟩,
⟨0x9cc00,3,[]⟩,
⟨0x9ce60,5,[(0xc60,3),(0x4620,3),(0x18c00,3),(0x8c620,4),(0x9cc00,4)]⟩,
⟨0x1294800,3,[]⟩,
⟨0x139cc00,5,[(0x18c00,3),(0x318000,3),(0x1290000,3),(0x9cc00,4),(0x1294800,4)]⟩,
⟨0x4e60,3,[]⟩,
⟨0x1304e60,5,[(0xc60,3),(0x4620,3),(0x300060,3),(0x4e60,4),(0x300c60,4)]⟩,
⟨0x139ce60,7,[(0x9ce60,6),(0x139cc00,6),(0x1304e60,6),(0x1398260,6),(0xc60,3),(0x4620,3),(0x18c00,3),(0x300060,3),(0x318000,3),(0x1290000,3),(0x8c620,4),(0x9cc00,4)]⟩,
⟨0x5000a,2,[]⟩,
⟨0x5280a,3,[]⟩,
⟨0x5ac0b,5,[(0x18003,3),(0x18c00,3),(0x5000a,3),(0x5280a,4),(0x5ac00,4)]⟩,
⟨0xc63,3,[]⟩,
⟨0x2d6b,5,[(0x63,3),(0xc60,3),(0x2520,3),(0xc63,4),(0x2d60,4)]⟩,
⟨0x18063,3,[]⟩,
⟨0x5800b,3,[]⟩,
⟨0x5816b,5,[(0x63,3),(0x18003,3),(0x5000a,3),(0x18063,4),(0x5800b,4)]⟩,
⟨0x5ad6b,7,[(0x5ad60,6),(0x5ac0b,6),(0x2d6b,6),(0x5816b,6),(0x63,3),(0xc60,3),(0x2520,3),(0x18003,3),(0x18c00,3),(0x5000a,3),(0x4a520,4),(0x5280a,4)]⟩,
⟨0x14a0,2,[]⟩,
⟨0x29400,2,[]⟩,
⟨0x6b400,3,[]⟩,
⟨0x6b5a0,5,[(0x14a0,3),(0x2520,3),(0x29400,3),(0x4a520,4),(0x6b400,4)]⟩,
⟨0x28005,2,[]⟩,
⟨0x6000c,2,[]⟩,
⟨0x6300c,3,[]⟩,
⟨0x6b40d,5,[(0x28005,3),(0x29400,3),(0x6000c,3),(0x6300c,4),(0x6b400,4)]⟩,
⟨0xa5,2,[]⟩,
⟨0x14a5,3,[]⟩,
⟨0x35a0,3,[]⟩,
⟨0x35ad,5,[(0xa5,3),(0x14a0,3),(0x2520,3),(0x14a5,4),(0x35a0,4)]⟩,
⟨0x280a5,3,[]⟩,
⟨0x6800d,3,[]⟩,
⟨0x681ad,5,[(0xa5,3),(0x28005,3),(0x6000c,3),(0x280a5,4),(0x6800d,4)]⟩,
⟨0x6b5ad,7,[(0x6b5a0,6),(0x6b40d,6),(0x35ad,6),(0x681ad,6),(0xa5,3),(0x14a0,3),(0x2520,3),(0x28005,3),(0x29400,3),(0x6000c,3),(0x4a520,4),(0x6300c,4)]⟩,
⟨0x4631,3,[]⟩,
⟨0x6720,3,[]⟩,
⟨0x6739,5,[(0x231,3),(0x2520,3),(0x4620,3),(0x4631,4),(0x6720,4)]⟩,
⟨0xd837b,6,[(0x98273,6),(0x5816b,6),(0x63,3),(0x231,3),(0x18003,3)]⟩,
⟨0xce739,6,[(0x6739,6),(0x231,3),(0x2520,3),(0x4620,3),(0x4a520,4)]⟩,
⟨0xdec1b,6,[(0x5ac0b,6),(0x18003,3),(0x18c00,3),(0x5000a,3),(0x5280a,4)]⟩,
⟨0x9ce73,6,[(0x98273,6),(0x9ce60,6),(0x63,3),(0x231,3),(0xc60,3)]⟩,
⟨0xdef7b,8,[(0x5ad6b,8),(0x5ad60,6),(0x98273,6),(0x9ce60,6),(0x5ac0b,6),(0x2d6b,6),(0x5816b,6),(0x6739,6),(0xd837b,7),(0xce739,7),(0xdec1b,7),(0x9ce73,7)]⟩,
⟨0xa8015,3,[]⟩,
⟨0xa82b5,5,[(0xa5,3),(0x231,3),(0x28005,3),(0x88231,4),(0xa8015,4)]⟩,
⟨0xad400,3,[]⟩,
⟨0xad6a0,5,[(0x14a0,3),(0x4620,3),(0x29400,3),(0x8c620,4),(0xad400,4)]⟩,
⟨0xe83bd,6,[(0xa82b5,6),(0x681ad,6),(0xa5,3),(0x231,3),(0x28005,3)]⟩,
⟨0xef41d,6,[(0x6b40d,6),(0x28005,3),(0x29400,3),(0x6000c,3),(0x6300c,4)]⟩,
⟨0xad6b5,6,[(0xa82b5,6),(0xad6a0,6),(0xa5,3),(0x231,3),(0x14a0,3)]⟩,
⟨0xef7bd,8,[(0x6b5ad,8),(0x6b5a0,6),(0xa82b5,6),(0xad6a0,6),(0x6b40d,6),(0x35ad,6),(0x681ad,6),(0x6739,6),(0xe83bd,7),(0xce739,7),(0xef41d,7),(0xad6b5,7)]⟩,
⟨0xd001a,3,[]⟩,
⟨0x1ad001a,5,[(0x5000a,3),(0xa50000,3),(0x1290000,3),(0xd001a,4),(0x1290012,4)]⟩,
⟨0x1ad035a,6,[(0x1ad001a,6),(0x5000a,3),(0xa50000,3),(0x1290000,3),(0xd001a,4)]⟩,
⟨0xb5816b,6,[(0x5816b,6),(0xb58160,6),(0x63,3),(0x18003,3),(0x5000a,3)]⟩,
⟨0x1bd837b,8,[(0x1398273,8),(0x98273,6),(0x1398013,6),(0x1ad001a,6),(0x1300273,6),(0x5816b,6),(0xb58160,6),(0x1398260,6),(0xd837b,7),(0x1ad035a,7),(0xb5816b,7),(0x88231,4)]⟩,
⟨0xe7,3,[]⟩,
⟨0x7000e7,5,[(0x63,3),(0xa5,3),(0x300060,3),(0xe7,4),(0x300063,4)]⟩,
⟨0x38007,3,[]⟩,
⟨0x318003,3,[]⟩,
⟨0x738007,5,[(0x18003,3),(0x28005,3),(0x318000,3),(0x38007,4),(0x318003,4)]⟩,
⟨0x17b8017,6,[(0x1398013,6),(0x738007,6),(0x18003,3),(0x28005,3),(0x318000,3)]⟩,
⟨0x15a82b5,6,[(0xa82b5,6),(0xa5,3),(0x231,3),(0x28005,3),(0x88231,4)]⟩,
⟨0x7380e7,6,[(0x7000e7,6),(0x738007,6),(0x63,3),(0xa5,3),(0x18003,3)]⟩,
⟨0x17b82f7,8,[(0x1398273,8),(0x98273,6),(0xa82b5,6),(0x1398013,6),(0x7000e7,6),(0x738007,6),(0x1300273,6),(0x1398260,6),(0x17b8017,7),(0x15a82b5,7),(0x7380e7,7),(0x88231,4)]⟩,
⟨0x1ce0,3,[]⟩,
⟨0x701ce0,5,[(0xc60,3),(0x14a0,3),(0x300060,3),(0x1ce0,4),(0x300c60,4)]⟩,
⟨0x39c00,3,[]⟩,
⟨0x318c00,3,[]⟩,
⟨0x739c00,5,[(0x18c00,3),(0x29400,3),(0x318000,3),(0x39c00,4),(0x318c00,4)]⟩,
⟨0xf7bc00,6,[(0xb5ac00,6),(0x739c00,6),(0x18c00,3),(0x29400,3),(0x318000,3)]⟩,
⟨0xd6b5a0,6,[(0x6b5a0,6),(0x14a0,3),(0x2520,3),(0x29400,3),(0x4a520,4)]⟩,
⟨0x739ce0,6,[(0x701ce0,6),(0x739c00,6),(0xc60,3),(0x14a0,3),(0x18c00,3)]⟩,
⟨0xf7bde0,8,[(0xb5ad60,8),(0x5ad60,6),(0x6b5a0,6),(0xb5ac00,6),(0x701ce0,6),(0x739c00,6),(0xb02d60,6),(0xb58160,6),(0xf7bc00,7),(0xd6b5a0,7),(0x739ce0,7),(0x4a520,4)]⟩,
⟨0x17bdc00,6,[(0x139cc00,6),(0x739c00,6),(0x18c00,3),(0x29400,3),(0x318000,3)]⟩,
⟨0x15ad6a0,6,[(0xad6a0,6),(0x14a0,3),(0x4620,3),(0x29400,3),(0x8c620,4)]⟩,
⟨0x17bdee0,8,[(0x139ce60,8),(0x9ce60,6),(0xad6a0,6),(0x139cc00,6),(0x701ce0,6),(0x739c00,6),(0x1304e60,6),(0x1398260,6),(0x17bdc00,7),(0x15ad6a0,7),(0x739ce0,7),(0x8c620,4)]⟩,
⟨0x7000e,3,[]⟩,
⟨0xa5000a,3,[]⟩,
⟨0xe7000e,5,[(0x5000a,3),(0x6000c,3),(0xa50000,3),(0x7000e,4),(0xa5000a,4)]⟩,
⟨0xe7380e,6,[(0xe7000e,6),(0x5000a,3),(0x6000c,3),(0xa50000,3),(0x5280a,4)]⟩,
⟨0xd6b40d,6,[(0x6b40d,6),(0x28005,3),(0x29400,3),(0x6000c,3),(0x6300c,4)]⟩,
⟨0xf7800f,6,[(0x738007,6),(0xe7000e,6),(0x18003,3),(0x28005,3),(0x5000a,3)]⟩,
⟨0x7bc0f,6,[(0x5ac0b,6),(0x6b40d,6),(0x18003,3),(0x18c00,3),(0x28005,3)]⟩,
⟨0xf7bc0f,8,[(0xb5ac00,6),(0x738007,6),(0x739c00,6),(0x5ac0b,6),(0x6b40d,6),(0xe7000e,6),(0xf7bc00,7),(0xe7380e,7),(0xd6b40d,7),(0xf7800f,7),(0x7bc0f,7),(0x5280a,4)]⟩,
⟨0x1ef001e,6,[(0x1ad001a,6),(0xe7000e,6),(0x5000a,3),(0x6000c,3),(0xa50000,3)]⟩,
⟨0x1ad681a,6,[(0x1ad001a,6),(0x5000a,3),(0xa50000,3),(0x1290000,3),(0x5280a,4)]⟩,
⟨0x781ef,6,[(0x5816b,6),(0x681ad,6),(0x63,3),(0xa5,3),(0x18003,3)]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem connected : linked [] table=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0Size7 : (((table.drop 0).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7Size7 : (((table.drop 7).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14Size7 : (((table.drop 14).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21Size7 : (((table.drop 21).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28Size7 : (((table.drop 28).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35Size7 : (((table.drop 35).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42Size7 : (((table.drop 42).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49Size7 : (((table.drop 49).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56Size7 : (((table.drop 56).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63Size7 : (((table.drop 63).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part70Size7 : (((table.drop 70).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part77Size7 : (((table.drop 77).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part84Size7 : (((table.drop 84).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part91Size7 : (((table.drop 91).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part98Size7 : (((table.drop 98).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part105Size7 : (((table.drop 105).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part112Size7 : (((table.drop 112).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part119Size1 : (((table.drop 119).take 1).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allVerified : table.all (nodeOK domain)=true := by
  have h120 : (table.drop 120).all (nodeOK domain)=true := by decide +kernel
  have h119:=all_next table (nodeOK domain) 119 1 part119Size1 h120
  have h112:=all_next table (nodeOK domain) 112 7 part112Size7 h119
  have h105:=all_next table (nodeOK domain) 105 7 part105Size7 h112
  have h98:=all_next table (nodeOK domain) 98 7 part98Size7 h105
  have h91:=all_next table (nodeOK domain) 91 7 part91Size7 h98
  have h84:=all_next table (nodeOK domain) 84 7 part84Size7 h91
  have h77:=all_next table (nodeOK domain) 77 7 part77Size7 h84
  have h70:=all_next table (nodeOK domain) 70 7 part70Size7 h77
  have h63:=all_next table (nodeOK domain) 63 7 part63Size7 h70
  have h56:=all_next table (nodeOK domain) 56 7 part56Size7 h63
  have h49:=all_next table (nodeOK domain) 49 7 part49Size7 h56
  have h42:=all_next table (nodeOK domain) 42 7 part42Size7 h49
  have h35:=all_next table (nodeOK domain) 35 7 part35Size7 h42
  have h28:=all_next table (nodeOK domain) 28 7 part28Size7 h35
  have h21:=all_next table (nodeOK domain) 21 7 part21Size7 h28
  have h14:=all_next table (nodeOK domain) 14 7 part14Size7 h21
  have h7:=all_next table (nodeOK domain) 7 7 part7Size7 h14
  have h0:=all_next table (nodeOK domain) 0 7 part0Size7 h7
  simpa only [List.drop_zero] using h0
theorem verifiedAt (j : Nat) (h : j<table.length) : SubRefute domain (table[j].mask) (table[j].budget) 1 :=
  derive domain table [] (by simp) connected allVerified _ (List.getElem_mem h)
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041
namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
theorem valid17 : SubRefute basis 20546163 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 17 (by decide +kernel)
theorem valid32 : SubRefute basis 11906400 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 32 (by decide +kernel)
theorem valid41 : SubRefute basis 20565600 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 41 (by decide +kernel)
theorem valid50 : SubRefute basis 372075 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 50 (by decide +kernel)
theorem valid66 : SubRefute basis 439725 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 66 (by decide +kernel)
theorem valid74 : SubRefute basis 913275 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 74 (by decide +kernel)
theorem valid82 : SubRefute basis 980925 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 82 (by decide +kernel)
theorem valid87 : SubRefute basis 29197179 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 87 (by decide +kernel)
theorem valid96 : SubRefute basis 24871671 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 96 (by decide +kernel)
theorem valid105 : SubRefute basis 16236000 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 105 (by decide +kernel)
theorem valid108 : SubRefute basis 24895200 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 108 (by decide +kernel)
theorem valid116 : SubRefute basis 16235535 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 116 (by decide +kernel)
theorem valid102 : SubRefute basis 16235520 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 102 (by decide +kernel)
theorem valid93 : SubRefute basis 24870935 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 93 (by decide +kernel)
theorem valid106 : SubRefute basis 24894464 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 106 (by decide +kernel)
theorem valid117 : SubRefute basis 32440350 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 117 (by decide +kernel)
theorem valid70 : SubRefute basis 885627 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 70 (by decide +kernel)
theorem valid79 : SubRefute basis 951229 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 79 (by decide +kernel)
theorem valid71 : SubRefute basis 845625 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 71 (by decide +kernel)
theorem valid112 : SubRefute basis 15153166 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 112 (by decide +kernel)
theorem valid94 : SubRefute basis 22708917 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 94 (by decide +kernel)
theorem valid103 : SubRefute basis 14071200 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 103 (by decide +kernel)
theorem valid107 : SubRefute basis 22730400 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 107 (by decide +kernel)
theorem valid113 : SubRefute basis 14070797 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 113 (by decide +kernel)
theorem valid85 : SubRefute basis 28115802 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 85 (by decide +kernel)
theorem valid72 : SubRefute basis 912411 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 72 (by decide +kernel)
theorem valid80 : SubRefute basis 979997 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 80 (by decide +kernel)
theorem valid118 : SubRefute basis 28141594 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 118 (by decide +kernel)
theorem valid73 : SubRefute basis 642675 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 73 (by decide +kernel)
theorem valid81 : SubRefute basis 710325 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 81 (by decide +kernel)
theorem valid86 : SubRefute basis 11895147 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 86 (by decide +kernel)
theorem valid114 : SubRefute basis 16220175 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 114 (by decide +kernel)
theorem valid115 : SubRefute basis 506895 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 115 (by decide +kernel)
theorem valid95 : SubRefute basis 7569639 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 95 (by decide +kernel)
theorem valid104 : SubRefute basis 7576800 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 104 (by decide +kernel)
theorem valid119 : SubRefute basis 492015 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 119 (by decide +kernel)
theorem valid23 : SubRefute basis 372064 5 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 23 (by decide +kernel)
theorem valid54 : SubRefute basis 439712 5 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 54 (by decide +kernel)
theorem valid5 : SubRefute basis 623219 5 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 5 (by decide +kernel)
theorem valid36 : SubRefute basis 642656 5 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4041.verifiedAt 36 (by decide +kernel)
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def cuts120 : List (Nat×Nat) := [(0x1398273,8),(0xb5ad60,8),(0x139ce60,8),(0x5ad6b,8),(0x6b5ad,8),(0xdef7b,9),(0xef7bd,9),(0x1bd837b,9),(0x17b82f7,9),(0xf7bde0,9),(0x17bdee0,9),(0xf7bc0f,9),(0xf7bc00,7),(0x17b8017,7),(0x17bdc00,7),(0x1ef001e,7),(0xd837b,7),(0xe83bd,7),(0xce739,7),(0xe7380e,7),(0x15a82b5,7),(0xd6b5a0,7),(0x15ad6a0,7),(0xd6b40d,7),(0x1ad035a,7),(0xdec1b,7),(0xef41d,7),(0x1ad681a,7),(0x9ce73,7),(0xad6b5,7),(0xb5816b,7),(0xf7800f,7),(0x7bc0f,7),(0x7380e7,7),(0x739ce0,7),(0x781ef,7),(0x5ad60,6),(0x6b5a0,6),(0x98273,6),(0x9ce60,6)]
def input120 := mkInpw basis 33554431 2947126 cuts120
abbrev rejects120 (s : St) := !noptF 33554431 2947126 30607305 (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+63*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) 11 1 s.ls s.pz s.ws
abbrev roots120 : List St := (input120.sublists.filter (okRoot (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+63*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) (596523235*2^0+579479714*2^30+613566626*2^60+613566756*2^90+613566756*2^120+613566756*2^150+613566756*2^180+630610276*2^210) 11)).map
    (fun l=>⟨0,Nat.sub (596523235*2^0+579479714*2^30+613566626*2^60+613566756*2^90+613566756*2^120+613566756*2^150+613566756*2^180+630610276*2^210) (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem config120 : checkNode basis 33554431 2947126 30607305 (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+63*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) (596523235*2^0+579479714*2^30+613566626*2^60+613566756*2^90+613566756*2^120+613566756*2^150+613566756*2^180+630610276*2^210) 11 cuts120 input120=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
def cell : Nat := 33554431
def goal : Nat := 2947126
def opposite : Nat := 30607305
def flags : Nat := 2^156-1
def guard : Nat := packedGuard 40
def reject (k nu : Nat) (s : St) := !noptF cell goal opposite flags guard k nu s.ls s.pz s.ws
def initial := roots120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem agrees : rejects120=reject 11 1 := rfl
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At0N1 : (((initial).drop 0).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At1N1 : (((initial).drop 1).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At2N1 : (((initial).drop 2).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At3N1 : (((initial).drop 3).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At4N1 : (((initial).drop 4).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At5N1 : (((initial).drop 5).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At6N1 : (((initial).drop 6).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At7N1 : (((initial).drop 7).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At8N1 : (((initial).drop 8).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At9N1 : (((initial).drop 9).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At10N1 : (((initial).drop 10).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At11N1 : (((initial).drop 11).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At12N1 : (((initial).drop 12).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At13N1 : (((initial).drop 13).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At14N1 : (((initial).drop 14).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At15N1 : (((initial).drop 15).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At16N1 : (((initial).drop 16).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At17N1 : (((initial).drop 17).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At18N1 : (((initial).drop 18).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At19N1 : (((initial).drop 19).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At20N1 : (((initial).drop 20).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At21N1 : (((initial).drop 21).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At22N1 : (((initial).drop 22).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At23N1 : (((initial).drop 23).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At24N1 : (((initial).drop 24).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At25N1 : (((initial).drop 25).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At26N1 : (((initial).drop 26).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At27N1 : (((initial).drop 27).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At28N1 : (((initial).drop 28).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At29N1 : (((initial).drop 29).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At30N1 : (((initial).drop 30).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At31N1 : (((initial).drop 31).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At32N1 : (((initial).drop 32).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At33N1 : (((initial).drop 33).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At34N1 : (((initial).drop 34).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120At35N1 : (((initial).drop 35).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R4041N120Done : (initial).all (reject 11 1)=true := by
  have tail36 : ((initial).drop 36).all (reject 11 1)=true := by decide +kernel
  have tail35:=all_next (initial) (reject 11 1) 35 1 R4041N120At35N1 tail36
  have tail34:=all_next (initial) (reject 11 1) 34 1 R4041N120At34N1 tail35
  have tail33:=all_next (initial) (reject 11 1) 33 1 R4041N120At33N1 tail34
  have tail32:=all_next (initial) (reject 11 1) 32 1 R4041N120At32N1 tail33
  have tail31:=all_next (initial) (reject 11 1) 31 1 R4041N120At31N1 tail32
  have tail30:=all_next (initial) (reject 11 1) 30 1 R4041N120At30N1 tail31
  have tail29:=all_next (initial) (reject 11 1) 29 1 R4041N120At29N1 tail30
  have tail28:=all_next (initial) (reject 11 1) 28 1 R4041N120At28N1 tail29
  have tail27:=all_next (initial) (reject 11 1) 27 1 R4041N120At27N1 tail28
  have tail26:=all_next (initial) (reject 11 1) 26 1 R4041N120At26N1 tail27
  have tail25:=all_next (initial) (reject 11 1) 25 1 R4041N120At25N1 tail26
  have tail24:=all_next (initial) (reject 11 1) 24 1 R4041N120At24N1 tail25
  have tail23:=all_next (initial) (reject 11 1) 23 1 R4041N120At23N1 tail24
  have tail22:=all_next (initial) (reject 11 1) 22 1 R4041N120At22N1 tail23
  have tail21:=all_next (initial) (reject 11 1) 21 1 R4041N120At21N1 tail22
  have tail20:=all_next (initial) (reject 11 1) 20 1 R4041N120At20N1 tail21
  have tail19:=all_next (initial) (reject 11 1) 19 1 R4041N120At19N1 tail20
  have tail18:=all_next (initial) (reject 11 1) 18 1 R4041N120At18N1 tail19
  have tail17:=all_next (initial) (reject 11 1) 17 1 R4041N120At17N1 tail18
  have tail16:=all_next (initial) (reject 11 1) 16 1 R4041N120At16N1 tail17
  have tail15:=all_next (initial) (reject 11 1) 15 1 R4041N120At15N1 tail16
  have tail14:=all_next (initial) (reject 11 1) 14 1 R4041N120At14N1 tail15
  have tail13:=all_next (initial) (reject 11 1) 13 1 R4041N120At13N1 tail14
  have tail12:=all_next (initial) (reject 11 1) 12 1 R4041N120At12N1 tail13
  have tail11:=all_next (initial) (reject 11 1) 11 1 R4041N120At11N1 tail12
  have tail10:=all_next (initial) (reject 11 1) 10 1 R4041N120At10N1 tail11
  have tail9:=all_next (initial) (reject 11 1) 9 1 R4041N120At9N1 tail10
  have tail8:=all_next (initial) (reject 11 1) 8 1 R4041N120At8N1 tail9
  have tail7:=all_next (initial) (reject 11 1) 7 1 R4041N120At7N1 tail8
  have tail6:=all_next (initial) (reject 11 1) 6 1 R4041N120At6N1 tail7
  have tail5:=all_next (initial) (reject 11 1) 5 1 R4041N120At5N1 tail6
  have tail4:=all_next (initial) (reject 11 1) 4 1 R4041N120At4N1 tail5
  have tail3:=all_next (initial) (reject 11 1) 3 1 R4041N120At3N1 tail4
  have tail2:=all_next (initial) (reject 11 1) 2 1 R4041N120At2N1 tail3
  have tail1:=all_next (initial) (reject 11 1) 1 1 R4041N120At1N1 tail2
  have tail0:=all_next (initial) (reject 11 1) 0 1 R4041N120At0N1 tail1
  simpa only [List.drop_zero] using tail0
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.Parts120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dead120 : roots120.all rejects120=true := by rw [agrees];exact R4041N120Done
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid120 : SubRefute basis 33554431 11 1 := prove_submat basis config120 (ball_cons valid17 (ball_cons valid32 (ball_cons valid41 (ball_cons valid50 (ball_cons valid66 (ball_cons valid74 (ball_cons valid82 (ball_cons valid87 (ball_cons valid96 (ball_cons valid105 (ball_cons valid108 (ball_cons valid116 (ball_cons valid102 (ball_cons valid93 (ball_cons valid106 (ball_cons valid117 (ball_cons valid70 (ball_cons valid79 (ball_cons valid71 (ball_cons valid112 (ball_cons valid94 (ball_cons valid103 (ball_cons valid107 (ball_cons valid113 (ball_cons valid85 (ball_cons valid72 (ball_cons valid80 (ball_cons valid118 (ball_cons valid73 (ball_cons valid81 (ball_cons valid86 (ball_cons valid114 (ball_cons valid115 (ball_cons valid95 (ball_cons valid104 (ball_cons valid119 (ball_cons valid23 (ball_cons valid54 (ball_cons valid5 (ball_cons valid36 (ball_nil))))))))))))))))))))))))))))))))))))))))) dead120
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
abbrev domain := PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005.basis
def table : List Entry := [
⟨0xa000005,3,[]⟩,
⟨0xa001400,3,[]⟩,
⟨0x1800000c,3,[]⟩,
⟨0xa001405,4,[]⟩,
⟨0x1800300c,4,[]⟩,
⟨0x1a00340d,6,[(0xa000005,4),(0xa001400,4),(0x1800000c,4),(0xa001405,5),(0x1800300c,5)]⟩,
⟨0x1a0035ad,7,[(0x1a00340d,7),(0xa000005,4),(0xa001400,4),(0x1800000c,4),(0xa001405,5)]⟩,
⟨0x1600016b,5,[]⟩,
⟨0x2000401,1,[]⟩,
⟨0x10000108,1,[]⟩,
⟨0x6000063,3,[]⟩,
⟨0x6000c60,3,[]⟩,
⟨0x16002d6b,7,[(0x1600016b,6),(0x2000401,2),(0x10000108,2),(0x6000063,4),(0x6000c60,4)]⟩,
⟨0x1e003c0f,7,[(0x1a00340d,7),(0xa000005,4),(0xa001400,4),(0x1800000c,4),(0xa001405,5)]⟩,
⟨0x1800018c,4,[]⟩,
⟨0x1a003400,4,[]⟩,
⟨0xe000007,4,[]⟩,
⟨0xe001c00,4,[]⟩,
⟨0x1c00000e,4,[]⟩,
⟨0x1e003def,9,[(0x1a00340d,7),(0x1a0035ad,8),(0x16002d6b,8),(0x1e003c0f,8),(0xa001405,5),(0x1800018c,5),(0x1800300c,5),(0x1a003400,5),(0xe000007,5),(0xe001c00,5),(0x1c00000e,5),(0xa000005,4)]⟩,
⟨0x22000011,3,[]⟩,
⟨0x22004400,3,[]⟩,
⟨0x30000018,3,[]⟩,
⟨0x22004411,4,[]⟩,
⟨0x30006018,4,[]⟩,
⟨0x32006419,6,[(0x22000011,4),(0x22004400,4),(0x30000018,4),(0x22004411,5),(0x30006018,5)]⟩,
⟨0x32006739,7,[(0x32006419,7),(0x22000011,4),(0x22004400,4),(0x30000018,4),(0x22004411,5)]⟩,
⟨0x36006c1b,7,[(0x32006419,7),(0x22000011,4),(0x22004400,4),(0x30000018,4),(0x22004411,5)]⟩,
⟨0x30000318,4,[]⟩,
⟨0x26000013,4,[]⟩,
⟨0x26004c00,4,[]⟩,
⟨0x32006400,4,[]⟩,
⟨0x3400001a,4,[]⟩,
⟨0x36006f7b,9,[(0x32006419,7),(0x32006739,8),(0x16002d6b,8),(0x36006c1b,8),(0x22004411,5),(0x30000318,5),(0x30006018,5),(0x26000013,5),(0x26004c00,5),(0x32006400,5),(0x3400001a,5),(0x22000011,4)]⟩,
⟨0x4010040,1,[]⟩,
⟨0x6018003,3,[]⟩,
⟨0x1605816b,7,[(0x1600016b,6),(0x4010040,2),(0x10000108,2),(0x6000063,4),(0x6018003,4)]⟩,
⟨0x22088011,4,[]⟩,
⟨0x24090012,4,[]⟩,
⟨0x24090240,4,[]⟩,
⟨0x300c0018,4,[]⟩,
⟨0x26098000,4,[]⟩,
⟨0x340d0000,4,[]⟩,
⟨0x24090000,3,[]⟩,
⟨0x360d837b,9,[(0x1605816b,8),(0x22088011,5),(0x24090012,5),(0x24090240,5),(0x30000318,5),(0x300c0018,5),(0x26000013,5),(0x26098000,5),(0x3400001a,5),(0x340d0000,5),(0x22000011,4),(0x24090000,4)]⟩,
⟨0x320ce419,7,[(0x32006419,7),(0x22000011,4),(0x22004400,4),(0x30000018,4),(0x22004411,5)]⟩,
⟨0x2208c400,4,[]⟩,
⟨0x24094800,4,[]⟩,
⟨0x360dec1b,9,[(0x32006419,7),(0x320ce419,8),(0x36006c1b,8),(0x22004411,5),(0x22088011,5),(0x2208c400,5),(0x24090012,5),(0x24094800,5),(0x30006018,5),(0x300c0018,5),(0x26000013,5),(0x26004c00,5)]⟩,
⟨0x3a00741d,7,[(0x1a00340d,7),(0x32006419,7),(0xa000005,4),(0xa001400,4),(0x1800000c,4)]⟩,
⟨0xe0000e7,5,[]⟩,
⟨0xe038007,5,[]⟩,
⟨0x1c07000e,5,[]⟩,
⟨0x1c0001ce,5,[]⟩,
⟨0x1a0001ad,5,[]⟩,
⟨0x1e0781ef,8,[(0x1605816b,8),(0x1800018c,5),(0xe000007,5),(0x1c00000e,5),(0xa000005,4),(0x1800000c,4),(0x1600016b,6),(0xe0000e7,6),(0xe038007,6),(0x1c07000e,6),(0x1c0001ce,6),(0x1a0001ad,6)]⟩,
⟨0x1e07bc0f,8,[(0x1a00340d,7),(0x1e003c0f,8),(0xa001405,5),(0x1800300c,5),(0x1a003400,5),(0xe000007,5),(0xe001c00,5),(0x1c00000e,5),(0xa000005,4),(0xa001400,4),(0x1800000c,4),(0xe038007,6)]⟩,
⟨0x2609cc00,5,[]⟩,
⟨0x26004e60,5,[]⟩,
⟨0x32006720,5,[]⟩,
⟨0x360def60,8,[(0x2208c400,5),(0x24090240,5),(0x24094800,5),(0x26004c00,5),(0x26098000,5),(0x32006400,5),(0x340d0000,5),(0x22004400,4),(0x24090000,4),(0x2609cc00,6),(0x26004e60,6),(0x32006720,6)]⟩,
⟨0x3a0ef41d,8,[(0x1a00340d,7),(0x32006419,7),(0x320ce419,8),(0x3a00741d,8),(0xa001405,5),(0x22004411,5),(0x1800300c,5),(0x22088011,5),(0x2208c400,5),(0x30006018,5),(0x300c0018,5),(0x1a003400,5)]⟩,
⟨0xe001ce0,5,[]⟩,
⟨0xe039c00,5,[]⟩,
⟨0x1a0035a0,5,[]⟩,
⟨0xe039ce0,6,[(0xa001400,4),(0xe001c00,5),(0xe001ce0,6),(0xe039c00,6),(0x4010040,2)]⟩,
⟨0x6018c00,3,[]⟩,
⟨0x12002520,3,[]⟩,
⟨0x16002d60,4,[]⟩,
⟨0x1605ad60,6,[(0x4010040,2),(0x6000c60,4),(0x6018c00,4),(0x12002520,4),(0x16002d60,5)]⟩,
⟨0x1e003de0,6,[(0xa001400,4),(0x1a003400,5),(0xe001c00,5),(0xe001ce0,6),(0x1a0035a0,6)]⟩,
⟨0x1e07bc00,6,[(0xa001400,4),(0x1a003400,5),(0xe001c00,5),(0xe039c00,6),(0x6018c00,4)]⟩,
⟨0x1e07bde0,8,[(0x1a003400,5),(0xe001c00,5),(0xa001400,4),(0xe001ce0,6),(0xe039c00,6),(0x1a0035a0,6),(0xe039ce0,7),(0x1605ad60,7),(0x1e003de0,7),(0x1e07bc00,7),(0x6000c60,4),(0x6018c00,4)]⟩,
⟨0x3a0077bd,8,[(0x1a00340d,7),(0x32006419,7),(0x1a0035ad,8),(0x32006739,8),(0x3a00741d,8),(0xa001405,5),(0x22004411,5),(0x1800018c,5),(0x1800300c,5),(0x30000318,5),(0x30006018,5),(0x1a003400,5)]⟩,
⟨0x32000339,5,[]⟩,
⟨0x2a0a8015,5,[]⟩,
⟨0x380e001c,5,[]⟩,
⟨0x3a0e83bd,8,[(0x1800018c,5),(0x22088011,5),(0x30000318,5),(0x300c0018,5),(0xa000005,4),(0x1800000c,4),(0x22000011,4),(0x30000018,4),(0x32000339,6),(0x1a0001ad,6),(0x2a0a8015,6),(0x380e001c,6)]⟩,
⟨0x1405000a,3,[]⟩,
⟨0x1605800b,4,[]⟩,
⟨0x1605ac0b,6,[(0x2000401,2),(0x6018003,4),(0x6018c00,4),(0x1405000a,4),(0x1605800b,5)]⟩,
⟨0xc60,2,[]⟩,
⟨0x2520,2,[]⟩,
⟨0x18c00,2,[]⟩,
⟨0x4a520,3,[]⟩,
⟨0x5ac00,3,[]⟩,
⟨0x5ad60,5,[(0xc60,3),(0x2520,3),(0x18c00,3),(0x4a520,4),(0x5ac00,4)]⟩,
⟨0x18003,2,[]⟩,
⟨0x5000a,2,[]⟩,
⟨0x5280a,3,[]⟩,
⟨0x5ac0b,5,[(0x18003,3),(0x18c00,3),(0x5000a,3),(0x5280a,4),(0x5ac00,4)]⟩,
⟨0x63,2,[]⟩,
⟨0xc63,3,[]⟩,
⟨0x2d60,3,[]⟩,
⟨0x2d6b,5,[(0x63,3),(0xc60,3),(0x2520,3),(0xc63,4),(0x2d60,4)]⟩,
⟨0x18063,3,[]⟩,
⟨0x5800b,3,[]⟩,
⟨0x5816b,5,[(0x63,3),(0x18003,3),(0x5000a,3),(0x18063,4),(0x5800b,4)]⟩,
⟨0x5ad6b,7,[(0x5ad60,6),(0x5ac0b,6),(0x2d6b,6),(0x5816b,6),(0x63,3),(0xc60,3),(0x2520,3),(0x18003,3),(0x18c00,3),(0x5000a,3),(0x4a520,4),(0x5280a,4)]⟩,
⟨0x1605ad6b,8,[(0x1605816b,8),(0x16002d6b,8),(0x1600016b,6),(0x1605ad60,7),(0x1605ac0b,7),(0x5ad6b,8),(0x6000063,4),(0x6000c60,4),(0x6018003,4),(0x6018c00,4),(0x12002520,4),(0x1405000a,4)]⟩,
⟨0x320ce739,8,[(0x32006419,7),(0x32006739,8),(0x320ce419,8),(0x22004411,5),(0x22088011,5),(0x2208c400,5),(0x30000318,5),(0x30006018,5),(0x300c0018,5),(0x32006400,5),(0x22000011,4),(0x22004400,4)]⟩,
⟨0x3e007c1f,8,[(0x1a00340d,7),(0x32006419,7),(0x1e003c0f,8),(0x36006c1b,8),(0x3a00741d,8),(0xa001405,5),(0x22004411,5),(0x1800300c,5),(0x30006018,5),(0x1a003400,5),(0xe000007,5),(0xe001c00,5)]⟩,
⟨0x360def7b,9,[(0x36006f7b,10),(0x360d837b,10),(0x360dec1b,10),(0x32006419,7),(0x32006739,8),(0x1605816b,8),(0x16002d6b,8),(0x320ce419,8),(0x36006c1b,8),(0x360def60,9),(0x1605ad6b,9),(0x320ce739,9)]⟩,
⟨0x1e07bdef,9,[(0x1e003def,10),(0x1a00340d,7),(0x1a0035ad,8),(0x1605816b,8),(0x16002d6b,8),(0x1e003c0f,8),(0x1e0781ef,9),(0x1e07bc0f,9),(0x1e07bde0,9),(0x1605ad6b,9),(0x1600016b,6),(0xe0000e7,6)]⟩,
⟨0x26098013,5,[]⟩,
⟨0x340d001a,5,[]⟩,
⟨0x26000273,5,[]⟩,
⟨0x3400035a,5,[]⟩,
⟨0x3e0f83ff,9,[(0x360d837b,10),(0x1605816b,8),(0x1e0781ef,9),(0x3a0e83bd,9),(0x26098013,6),(0x340d001a,6),(0x1600016b,6),(0xe0000e7,6),(0xe038007,6),(0x1c07000e,6),(0x26000273,6),(0x3400035a,6)]⟩,
⟨0x3e0ffc1f,9,[(0x360dec1b,10),(0x1a00340d,7),(0x32006419,7),(0x320ce419,8),(0x1e003c0f,8),(0x36006c1b,8),(0x3a00741d,8),(0x1e07bc0f,9),(0x3a0ef41d,9),(0x3e007c1f,9),(0x26098013,6),(0x2609cc00,6)]⟩,
⟨0x3a0ef7bd,9,[(0x1a00340d,7),(0x32006419,7),(0x1a0035ad,8),(0x32006739,8),(0x320ce419,8),(0x3a00741d,8),(0x3a0ef41d,9),(0x3a0077bd,9),(0x3a0e83bd,9),(0x320ce739,9),(0x1a0035a0,6),(0x32006720,6)]⟩,
⟨0x340d0340,5,[]⟩,
⟨0x26098260,5,[]⟩,
⟨0x2a0ad400,5,[]⟩,
⟨0x320ce400,5,[]⟩,
⟨0x3e0fffe0,9,[(0x360def60,9),(0x1e07bde0,9),(0x2609cc00,6),(0xe001ce0,6),(0xe039c00,6),(0x1a0035a0,6),(0x26004e60,6),(0x32006720,6),(0x340d0340,6),(0x26098260,6),(0x2a0ad400,6),(0x320ce400,6)]⟩,
⟨0x3e007fff,9,[(0x1e003def,10),(0x36006f7b,10),(0x1a00340d,7),(0x32006419,7),(0x1a0035ad,8),(0x32006739,8),(0x16002d6b,8),(0x1e003c0f,8),(0x36006c1b,8),(0x3a00741d,8),(0x3a0077bd,9),(0x3e007c1f,9)]⟩,
⟨0x340d035a,6,[]⟩,
⟨0x26098273,6,[(0x22000011,4),(0x24090000,4),(0x22088011,5),(0x24090012,5),(0x24090240,5)]⟩,
⟨0x2609ce60,6,[(0x22004400,4),(0x24090000,4),(0x2208c400,5),(0x24090240,5),(0x24094800,5)]⟩,
⟨0x2609cc13,6,[(0x22000011,4),(0x22004400,4),(0x24090000,4),(0x22004411,5),(0x22088011,5)]⟩,
⟨0x3600037b,6,[(0x22000011,4),(0x30000018,4),(0x30000318,5),(0x26000013,5),(0x3400001a,5)]⟩,
⟨0x1c0701ce,6,[(0x1800000c,4),(0x1800018c,5),(0x1c00000e,5),(0x1c07000e,6),(0x1c0001ce,6)]⟩,
⟨0x1e0001ef,6,[(0xa000005,4),(0x1800000c,4),(0x1800018c,5),(0xe000007,5),(0x1c00000e,5)]⟩,
⟨0xe001ce7,6,[(0xa000005,4),(0xa001400,4),(0xa001405,5),(0xe000007,5),(0xe001c00,5)]⟩,
⟨0x26004e73,6,[(0x22000011,4),(0x22004400,4),(0x22004411,5),(0x26000013,5),(0x26004c00,5)]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem connected : linked [] table=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0Size7 : (((table.drop 0).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7Size7 : (((table.drop 7).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14Size7 : (((table.drop 14).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21Size7 : (((table.drop 21).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28Size7 : (((table.drop 28).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35Size7 : (((table.drop 35).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42Size7 : (((table.drop 42).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49Size7 : (((table.drop 49).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56Size7 : (((table.drop 56).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63Size7 : (((table.drop 63).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part70Size7 : (((table.drop 70).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part77Size7 : (((table.drop 77).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part84Size7 : (((table.drop 84).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part91Size7 : (((table.drop 91).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part98Size7 : (((table.drop 98).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part105Size7 : (((table.drop 105).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part112Size7 : (((table.drop 112).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part119Size7 : (((table.drop 119).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allVerified : table.all (nodeOK domain)=true := by
  have h126 : (table.drop 126).all (nodeOK domain)=true := by decide +kernel
  have h119:=all_next table (nodeOK domain) 119 7 part119Size7 h126
  have h112:=all_next table (nodeOK domain) 112 7 part112Size7 h119
  have h105:=all_next table (nodeOK domain) 105 7 part105Size7 h112
  have h98:=all_next table (nodeOK domain) 98 7 part98Size7 h105
  have h91:=all_next table (nodeOK domain) 91 7 part91Size7 h98
  have h84:=all_next table (nodeOK domain) 84 7 part84Size7 h91
  have h77:=all_next table (nodeOK domain) 77 7 part77Size7 h84
  have h70:=all_next table (nodeOK domain) 70 7 part70Size7 h77
  have h63:=all_next table (nodeOK domain) 63 7 part63Size7 h70
  have h56:=all_next table (nodeOK domain) 56 7 part56Size7 h63
  have h49:=all_next table (nodeOK domain) 49 7 part49Size7 h56
  have h42:=all_next table (nodeOK domain) 42 7 part42Size7 h49
  have h35:=all_next table (nodeOK domain) 35 7 part35Size7 h42
  have h28:=all_next table (nodeOK domain) 28 7 part28Size7 h35
  have h21:=all_next table (nodeOK domain) 21 7 part21Size7 h28
  have h14:=all_next table (nodeOK domain) 14 7 part14Size7 h21
  have h7:=all_next table (nodeOK domain) 7 7 part7Size7 h14
  have h0:=all_next table (nodeOK domain) 0 7 part0Size7 h7
  simpa only [List.drop_zero] using h0
theorem verifiedAt (j : Nat) (h : j<table.length) : SubRefute domain (table[j].mask) (table[j].budget) 1 :=
  derive domain table [] (by simp) connected allVerified _ (List.getElem_mem h)
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005
namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
theorem valid19 : SubRefute basis 503332335 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 19 (by decide +kernel)
theorem valid33 : SubRefute basis 905998203 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 33 (by decide +kernel)
theorem valid44 : SubRefute basis 906855291 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 44 (by decide +kernel)
theorem valid48 : SubRefute basis 906882075 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 48 (by decide +kernel)
theorem valid6 : SubRefute basis 436221357 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 6 (by decide +kernel)
theorem valid26 : SubRefute basis 838887225 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 26 (by decide +kernel)
theorem valid36 : SubRefute basis 369459563 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 36 (by decide +kernel)
theorem valid12 : SubRefute basis 369110379 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 12 (by decide +kernel)
theorem valid45 : SubRefute basis 839705625 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 45 (by decide +kernel)
theorem valid13 : SubRefute basis 503331855 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 13 (by decide +kernel)
theorem valid27 : SubRefute basis 905997339 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 27 (by decide +kernel)
theorem valid49 : SubRefute basis 973108253 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 49 (by decide +kernel)
theorem valid5 : SubRefute basis 436220941 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 5 (by decide +kernel)
theorem valid25 : SubRefute basis 838886425 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 25 (by decide +kernel)
theorem valid55 : SubRefute basis 503808495 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 55 (by decide +kernel)
theorem valid56 : SubRefute basis 503823375 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 56 (by decide +kernel)
theorem valid60 : SubRefute basis 906882912 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 60 (by decide +kernel)
theorem valid61 : SubRefute basis 974058525 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 61 (by decide +kernel)
theorem valid72 : SubRefute basis 503823840 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 72 (by decide +kernel)
theorem valid73 : SubRefute basis 973109181 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 73 (by decide +kernel)
theorem valid77 : SubRefute basis 974029757 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 77 (by decide +kernel)
theorem valid99 : SubRefute basis 369470827 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 99 (by decide +kernel)
theorem valid100 : SubRefute basis 839706425 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 100 (by decide +kernel)
theorem valid101 : SubRefute basis 1040219167 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 101 (by decide +kernel)
theorem valid102 : SubRefute basis 906882939 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 102 (by decide +kernel)
theorem valid103 : SubRefute basis 503823855 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 103 (by decide +kernel)
theorem valid108 : SubRefute basis 1041204223 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 108 (by decide +kernel)
theorem valid109 : SubRefute basis 1041234975 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 109 (by decide +kernel)
theorem valid110 : SubRefute basis 974059453 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 110 (by decide +kernel)
theorem valid115 : SubRefute basis 1041235936 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 115 (by decide +kernel)
theorem valid116 : SubRefute basis 1040220159 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 116 (by decide +kernel)
theorem valid117 : SubRefute basis 873268058 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 117 (by decide +kernel)
theorem valid118 : SubRefute basis 638157427 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 118 (by decide +kernel)
theorem valid119 : SubRefute basis 638176864 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 119 (by decide +kernel)
theorem valid120 : SubRefute basis 638176275 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 120 (by decide +kernel)
theorem valid121 : SubRefute basis 905970555 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 121 (by decide +kernel)
theorem valid122 : SubRefute basis 470221262 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 122 (by decide +kernel)
theorem valid123 : SubRefute basis 503316975 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 123 (by decide +kernel)
theorem valid124 : SubRefute basis 234888423 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 124 (by decide +kernel)
theorem valid125 : SubRefute basis 637554291 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact4005.verifiedAt 125 (by decide +kernel)
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def cuts126 : List (Nat×Nat) := [(0x1e003def,10),(0x36006f7b,10),(0x360d837b,10),(0x360dec1b,10),(0x1a0035ad,8),(0x32006739,8),(0x1605816b,8),(0x16002d6b,8),(0x320ce419,8),(0x1e003c0f,8),(0x36006c1b,8),(0x3a00741d,8),(0x1a00340d,7),(0x32006419,7),(0x1e0781ef,9),(0x1e07bc0f,9),(0x360def60,9),(0x3a0ef41d,9),(0x1e07bde0,9),(0x3a0077bd,9),(0x3a0e83bd,9),(0x1605ad6b,9),(0x320ce739,9),(0x3e007c1f,9),(0x360def7b,10),(0x1e07bdef,10),(0x3e0f83ff,10),(0x3e0ffc1f,10),(0x3a0ef7bd,10),(0x3e0fffe0,10),(0x3e007fff,10),(0x340d035a,7),(0x26098273,7),(0x2609ce60,7),(0x2609cc13,7),(0x3600037b,7),(0x1c0701ce,7),(0x1e0001ef,7),(0xe001ce7,7),(0x26004e73,7)]
def input126 := mkInpw basis 1041235967 369948726 cuts126
abbrev rejects126 (s : St) := !noptF 1041235967 369948726 671287241 (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+15*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) 11 1 s.ls s.pz s.ws
abbrev roots126 : List St := (input126.sublists.filter (okRoot (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+15*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) (595990625*2^0+596523235*2^30+580012259*2^60+579479714*2^90+562702498*2^120+562436193*2^150+613566753*2^180+613566756*2^210) 11)).map
    (fun l=>⟨0,Nat.sub (595990625*2^0+596523235*2^30+580012259*2^60+579479714*2^90+562702498*2^120+562436193*2^150+613566753*2^180+613566756*2^210) (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem config126 : checkNode basis 1041235967 369948726 671287241 (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+15*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) (595990625*2^0+596523235*2^30+580012259*2^60+579479714*2^90+562702498*2^120+562436193*2^150+613566753*2^180+613566756*2^210) 11 cuts126 input126=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dead126 : roots126.all rejects126=true := by decide +kernel
theorem valid126 : SubRefute basis 1041235967 11 1 := prove_submat basis config126 (ball_cons valid19 (ball_cons valid33 (ball_cons valid44 (ball_cons valid48 (ball_cons valid6 (ball_cons valid26 (ball_cons valid36 (ball_cons valid12 (ball_cons valid45 (ball_cons valid13 (ball_cons valid27 (ball_cons valid49 (ball_cons valid5 (ball_cons valid25 (ball_cons valid55 (ball_cons valid56 (ball_cons valid60 (ball_cons valid61 (ball_cons valid72 (ball_cons valid73 (ball_cons valid77 (ball_cons valid99 (ball_cons valid100 (ball_cons valid101 (ball_cons valid102 (ball_cons valid103 (ball_cons valid108 (ball_cons valid109 (ball_cons valid110 (ball_cons valid115 (ball_cons valid116 (ball_cons valid117 (ball_cons valid118 (ball_cons valid119 (ball_cons valid120 (ball_cons valid121 (ball_cons valid122 (ball_cons valid123 (ball_cons valid124 (ball_cons valid125 (ball_nil))))))))))))))))))))))))))))))))))))))))) dead126
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000
theorem valid238 : PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.SubRefute basis 1073741823 12 1 := TwoFaces.fromFaces PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4041.valid120 PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation4005.valid126
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def basis : Domain := ⟨30,239727708,[69273666, 138547332, 277094664, 554189328, 31, 992, 31744, 1015808, 32505856, 1040187392]⟩
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def basis : Domain := ⟨30,239727708,[69273666, 138547332, 277094664, 554189328, 31, 992, 31744, 1015808, 1040187392]⟩
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.TwoFaces
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
abbrev base := PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.basis
def cell : Nat := 1073741823
def goal : Nat := 239727708
def opposite : Nat := 834014115
def flags : Nat := 2^225-1
def inputs := mkInpw base cell goal []
def liveRoots : List St := (inputs.sublists.filter (okRoot flags 0 0 13)).map (fun l=>⟨0,0-sumC l,l⟩)
def state (j : Fin 7) : St := liveRoots.getD j.val ⟨0,0,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem correct : checkNode base cell goal opposite flags 0 0 13 [] inputs=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem count : liveRoots.length=7 := by decide +kernel
def canUse6 (s : St) : Prop :=
    (∀w∈(s.ws.map W.tt).toFinset,inAvailM 1041235967 (avM PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.basis 1041235967) (w &&& 1041235967)) ∧
    1≤((s.ws.map W.tt).toFinset.filter (fun w=>isFlatOn 1041235967 w=true)).card
theorem from6 (s : St) (fits : canUse6 s) (h : SubRefute PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.basis 1041235967 12 1) :
    RootProof cell goal opposite flags 0 13 1 s := by
  left
  exact impossibleOnFace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.basis cell goal 1041235967 13 1 1 s (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fits.1 fits.2 h
def canUse1 (s : St) : Prop :=
    (∀w∈(s.ws.map W.tt).toFinset,inAvailM 33554431 (avM PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.basis 33554431) (w &&& 33554431)) ∧
    1≤((s.ws.map W.tt).toFinset.filter (fun w=>isFlatOn 33554431 w=true)).card
theorem from1 (s : St) (fits : canUse1 s) (h : SubRefute PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.basis 33554431 12 1) :
    RootProof cell goal opposite flags 0 13 1 s := by
  left
  exact impossibleOnFace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.basis cell goal 33554431 13 1 1 s (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fits.1 fits.2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀j : Fin 7,canUse6 (state j) ∨ canUse1 (state j) := by
  unfold canUse6 canUse1 inAvailM
  decide +kernel
theorem fromFaces
    (h6 : SubRefute PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.basis 1041235967 12 1)
    (h1 : SubRefute PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.basis 33554431 12 1)
    : SubRefute base cell 13 1 := by
  apply proveFromStocks base correct (by simp)
  change ∀s∈liveRoots,RootProof cell goal opposite flags 0 13 1 s
  intro s hs
  obtain ⟨i,hi,eq⟩:=List.getElem_of_mem hs
  let j : Fin 7 := ⟨i,by rw [count] at hi;exact hi⟩
  have e : state j=s := by change liveRoots.getD i _=s;rw [List.getD_eq_getElem _ _ hi,eq]
  rw [←e]
  rcases cover j with leftCase|rightCase
  · exact from6 _ leftCase h6
  · exact from1 _ rightCase h1
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.TwoFaces

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
abbrev domain := PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.basis
def table : List Entry := [
⟨0x28005,3,[]⟩,
⟨0x48009,3,[]⟩,
⟨0x12000009,3,[]⟩,
⟨0x6800d,4,[]⟩,
⟨0x1a00000d,4,[]⟩,
⟨0x1a06800d,6,[(0x28005,4),(0x48009,4),(0x12000009,4),(0x6800d,5),(0x1a00000d,5)]⟩,
⟨0x22000011,3,[]⟩,
⟨0x32000019,4,[]⟩,
⟨0xc8019,4,[]⟩,
⟨0x320c8019,6,[(0x48009,4),(0x12000009,4),(0x22000011,4),(0x32000019,5),(0xc8019,5)]⟩,
⟨0xa8015,4,[]⟩,
⟨0x2a000015,4,[]⟩,
⟨0x3a0e801d,8,[(0x1a06800d,7),(0x320c8019,7),(0x28005,4),(0x48009,4),(0x12000009,4),(0x22000011,4),(0x6800d,5),(0x32000019,5),(0xa8015,5),(0xc8019,5),(0x1a00000d,5),(0x2a000015,5)]⟩,
⟨0x1a0681ad,7,[(0x1a06800d,7),(0x28005,4),(0x48009,4),(0x12000009,4),(0x6800d,5)]⟩,
⟨0x320c8339,7,[(0x320c8019,7),(0x48009,4),(0x12000009,4),(0x22000011,4),(0x32000019,5)]⟩,
⟨0xa028005,4,[]⟩,
⟨0x3a0e83bd,9,[(0x3a0e801d,9),(0x1a06800d,7),(0x320c8019,7),(0x1a0681ad,8),(0x320c8339,8),(0x6800d,5),(0x32000019,5),(0xa8015,5),(0xc8019,5),(0x1a00000d,5),(0x2a000015,5),(0xa028005,5)]⟩,
⟨0xc60,3,[]⟩,
⟨0x18c60,4,[]⟩,
⟨0x29405,4,[]⟩,
⟨0x39ce0,5,[]⟩,
⟨0x39ce7,7,[(0xc60,4),(0x28005,4),(0x18c60,5),(0x29405,5),(0x39ce0,6)]⟩,
⟨0x4a409,4,[]⟩,
⟨0x5ad60,5,[]⟩,
⟨0x5ad6b,7,[(0xc60,4),(0x48009,4),(0x18c60,5),(0x4a409,5),(0x5ad60,6)]⟩,
⟨0x6000c60,4,[]⟩,
⟨0x12002409,4,[]⟩,
⟨0x16002d60,5,[]⟩,
⟨0x16002d6b,7,[(0xc60,4),(0x12000009,4),(0x6000c60,5),(0x12002409,5),(0x16002d60,6)]⟩,
⟨0x22004411,4,[]⟩,
⟨0x26004e60,5,[]⟩,
⟨0x26004e73,7,[(0xc60,4),(0x22000011,4),(0x6000c60,5),(0x22004411,5),(0x26004e60,6)]⟩,
⟨0x1a06b40d,7,[(0x1a06800d,7),(0x28005,4),(0x48009,4),(0x12000009,4),(0x6800d,5)]⟩,
⟨0x320ce419,7,[(0x320c8019,7),(0x48009,4),(0x12000009,4),(0x22000011,4),(0x32000019,5)]⟩,
⟨0x380e7,5,[]⟩,
⟨0x7bdef,8,[(0x39ce7,8),(0x5ad6b,8),(0x6800d,5),(0x18c60,5),(0x29405,5),(0x4a409,5),(0xc60,4),(0x28005,4),(0x48009,4),(0x39ce0,6),(0x5ad60,6),(0x380e7,6)]⟩,
⟨0x1600016b,5,[]⟩,
⟨0x36006f7b,8,[(0x16002d6b,8),(0x26004e73,8),(0x32000019,5),(0x6000c60,5),(0x12002409,5),(0x22004411,5),(0xc60,4),(0x12000009,4),(0x22000011,4),(0x16002d60,6),(0x26004e60,6),(0x1600016b,6)]⟩,
⟨0x22088011,4,[]⟩,
⟨0x2a0a8015,5,[]⟩,
⟨0x26000273,5,[]⟩,
⟨0x2a0a82b5,6,[(0x28005,4),(0x22000011,4),(0xa8015,5),(0x2a000015,5),(0xa028005,5)]⟩,
⟨0x22000231,3,[]⟩,
⟨0x26000013,3,[]⟩,
⟨0x2e0002f7,6,[(0x22000011,4),(0x2a000015,5),(0x26000273,6),(0x22000231,4),(0x26000013,4)]⟩,
⟨0x280a5,3,[]⟩,
⟨0x38007,3,[]⟩,
⟨0xb82f7,6,[(0x28005,4),(0xa8015,5),(0x380e7,6),(0x280a5,4),(0x38007,4)]⟩,
⟨0x2e0b82f7,8,[(0xa8015,5),(0x2a000015,5),(0xa028005,5),(0x22088011,5),(0x28005,4),(0x22000011,4),(0x2a0a8015,6),(0x380e7,6),(0x26000273,6),(0x2a0a82b5,7),(0x2e0002f7,7),(0xb82f7,7)]⟩,
⟨0x1ce7,5,[]⟩,
⟨0x4e73,5,[]⟩,
⟨0x39c07,5,[]⟩,
⟨0xad415,5,[]⟩,
⟨0xbdef7,8,[(0x39ce7,8),(0xa8015,5),(0x18c60,5),(0x29405,5),(0xc60,4),(0x28005,4),(0x39ce0,6),(0x380e7,6),(0x1ce7,6),(0x4e73,6),(0x39c07,6),(0xad415,6)]⟩,
⟨0x5816b,5,[]⟩,
⟨0x2d6b,5,[]⟩,
⟨0x5ac0b,5,[]⟩,
⟨0xce419,5,[]⟩,
⟨0xdef7b,8,[(0x5ad6b,8),(0xc8019,5),(0x18c60,5),(0x4a409,5),(0xc60,4),(0x48009,4),(0x5ad60,6),(0x5816b,6),(0x2d6b,6),(0x4e73,6),(0x5ac0b,6),(0xce419,6)]⟩,
⟨0x16002c0b,5,[]⟩,
⟨0x1a00340d,5,[]⟩,
⟨0x1e003def,8,[(0x16002d6b,8),(0x1a00000d,5),(0x6000c60,5),(0x12002409,5),(0xc60,4),(0x12000009,4),(0x16002d60,6),(0x1600016b,6),(0x1ce7,6),(0x2d6b,6),(0x16002c0b,6),(0x1a00340d,6)]⟩,
⟨0x26004c13,5,[]⟩,
⟨0x2a005415,5,[]⟩,
⟨0x2e005ef7,8,[(0x26004e73,8),(0x2a000015,5),(0x6000c60,5),(0x22004411,5),(0xc60,4),(0x22000011,4),(0x26004e60,6),(0x26000273,6),(0x1ce7,6),(0x4e73,6),(0x26004c13,6),(0x2a005415,6)]⟩,
⟨0x6b40d,5,[]⟩,
⟨0x1e07bc0f,8,[(0x1a06800d,7),(0x1a06b40d,8),(0x6800d,5),(0x1a00000d,5),(0xa028005,5),(0x29405,5),(0x4a409,5),(0x12002409,5),(0x28005,4),(0x48009,4),(0x12000009,4),(0x6b40d,6)]⟩,
⟨0x3a0ef41d,8,[(0x3a0e801d,9),(0x1a06800d,7),(0x320c8019,7),(0x1a06b40d,8),(0x320ce419,8),(0x6800d,5),(0x32000019,5),(0xa8015,5),(0xc8019,5),(0x1a00000d,5),(0x2a000015,5),(0xa028005,5)]⟩,
⟨0x32006419,5,[]⟩,
⟨0x360dec1b,8,[(0x320c8019,7),(0x320ce419,8),(0x32000019,5),(0xc8019,5),(0x4a409,5),(0x12002409,5),(0x22004411,5),(0x22088011,5),(0x48009,4),(0x12000009,4),(0x22000011,4),(0x32006419,6)]⟩,
⟨0x12000129,3,[]⟩,
⟨0x1600000b,3,[]⟩,
⟨0x1e0001ef,6,[(0x12000009,4),(0x1a00000d,5),(0x1600016b,6),(0x12000129,4),(0x1600000b,4)]⟩,
⟨0x1e0781ef,8,[(0x1a06800d,7),(0x1a0681ad,8),(0x6800d,5),(0x1a00000d,5),(0xa028005,5),(0x28005,4),(0x48009,4),(0x12000009,4),(0x380e7,6),(0x5816b,6),(0x1600016b,6),(0x1e0001ef,7)]⟩,
⟨0x48129,3,[]⟩,
⟨0x5800b,3,[]⟩,
⟨0xd837b,6,[(0x48009,4),(0xc8019,5),(0x5816b,6),(0x48129,4),(0x5800b,4)]⟩,
⟨0x360d837b,8,[(0x320c8019,7),(0x320c8339,8),(0x32000019,5),(0xc8019,5),(0x22088011,5),(0x48009,4),(0x12000009,4),(0x22000011,4),(0x5816b,6),(0x1600016b,6),(0x26000273,6),(0xd837b,7)]⟩,
⟨0x2e0bdc17,8,[(0xa8015,5),(0x2a000015,5),(0xa028005,5),(0x29405,5),(0x22004411,5),(0x22088011,5),(0x28005,4),(0x22000011,4),(0x2a0a8015,6),(0x39c07,6),(0x26004c13,6),(0xad415,6)]⟩,
⟨0x32000000,1,[]⟩,
⟨0x36006f60,6,[(0xc60,4),(0x6000c60,5),(0x16002d60,6),(0x26004e60,6),(0x32000000,2)]⟩,
⟨0x5ac00,3,[]⟩,
⟨0x16002c00,3,[]⟩,
⟨0x26004c00,3,[]⟩,
⟨0x1605ac00,4,[]⟩,
⟨0x360dec00,6,[(0x32000000,2),(0x5ac00,4),(0x16002c00,4),(0x26004c00,4),(0x1605ac00,5)]⟩,
⟨0x1605ad60,6,[(0xc60,4),(0x18c60,5),(0x6000c60,5),(0x5ad60,6),(0x16002d60,6)]⟩,
⟨0x2609ce60,6,[(0xc60,4),(0x18c60,5),(0x6000c60,5),(0x26004e60,6),(0x26004c00,4)]⟩,
⟨0x360def60,8,[(0x18c60,5),(0x6000c60,5),(0xc60,4),(0x5ad60,6),(0x16002d60,6),(0x26004e60,6),(0x36006f60,7),(0x360dec00,7),(0x1605ad60,7),(0x2609ce60,7),(0x5ac00,4),(0x16002c00,4)]⟩,
⟨0x68000,1,[]⟩,
⟨0x7bde0,6,[(0xc60,4),(0x18c60,5),(0x39ce0,6),(0x5ad60,6),(0x68000,2)]⟩,
⟨0x39c00,3,[]⟩,
⟨0x1e07bc00,6,[(0x68000,2),(0x39c00,4),(0x5ac00,4),(0x16002c00,4),(0x1605ac00,5)]⟩,
⟨0xe039ce0,6,[(0xc60,4),(0x18c60,5),(0x6000c60,5),(0x39ce0,6),(0x39c00,4)]⟩,
⟨0x1e07bde0,8,[(0x18c60,5),(0x6000c60,5),(0xc60,4),(0x39ce0,6),(0x5ad60,6),(0x16002d60,6),(0x7bde0,7),(0x1e07bc00,7),(0x1605ad60,7),(0xe039ce0,7),(0x39c00,4),(0x5ac00,4)]⟩,
⟨0x2a0a8000,3,[]⟩,
⟨0x1ce0,3,[]⟩,
⟨0x4e60,3,[]⟩,
⟨0x2e0bdee0,8,[(0x18c60,5),(0x6000c60,5),(0xc60,4),(0x39ce0,6),(0x26004e60,6),(0xe039ce0,7),(0x2609ce60,7),(0x39c00,4),(0x26004c00,4),(0x2a0a8000,4),(0x1ce0,4),(0x4e60,4)]⟩,
⟨0xc63,3,[]⟩,
⟨0xe001ce7,6,[(0xc60,4),(0x6000c60,5),(0x1ce7,6),(0xc63,4),(0x1ce0,4)]⟩,
⟨0xe039ce7,8,[(0x39ce7,8),(0x18c60,5),(0x6000c60,5),(0xa028005,5),(0x29405,5),(0xc60,4),(0x28005,4),(0x39ce0,6),(0x380e7,6),(0x1ce7,6),(0x39c07,6),(0xe001ce7,7)]⟩,
⟨0x1605ad6b,8,[(0x5ad6b,8),(0x16002d6b,8),(0x18c60,5),(0x6000c60,5),(0x4a409,5),(0x12002409,5),(0xc60,4),(0x48009,4),(0x12000009,4),(0x5ad60,6),(0x16002d60,6),(0x5816b,6)]⟩,
⟨0x9ce73,6,[(0xc60,4),(0x18c60,5),(0x4e73,6),(0xc63,4),(0x4e60,4)]⟩,
⟨0x2609ce73,8,[(0x26004e73,8),(0x18c60,5),(0x6000c60,5),(0x22004411,5),(0x22088011,5),(0xc60,4),(0x22000011,4),(0x26004e60,6),(0x26000273,6),(0x4e73,6),(0x26004c13,6),(0x9ce73,7)]⟩,
⟨0x1a06b5ad,8,[(0x1a06800d,7),(0x1a0681ad,8),(0x1a06b40d,8),(0x6800d,5),(0x1a00000d,5),(0xa028005,5),(0x29405,5),(0x4a409,5),(0x12002409,5),(0x28005,4),(0x48009,4),(0x12000009,4)]⟩,
⟨0x320ce739,8,[(0x320c8019,7),(0x320c8339,8),(0x320ce419,8),(0x32000019,5),(0xc8019,5),(0x4a409,5),(0x12002409,5),(0x22004411,5),(0x22088011,5),(0x48009,4),(0x12000009,4),(0x22000011,4)]⟩,
⟨0x3e0f801f,8,[(0x3a0e801d,9),(0x1a06800d,7),(0x320c8019,7),(0x6800d,5),(0x32000019,5),(0xa8015,5),(0xc8019,5),(0x1a00000d,5),(0x2a000015,5),(0xa028005,5),(0x22088011,5),(0x28005,4)]⟩,
⟨0x3e0f83ff,9,[(0x3a0e801d,9),(0x3a0e83bd,10),(0x1a06800d,7),(0x320c8019,7),(0x1a0681ad,8),(0x320c8339,8),(0x2e0b82f7,9),(0x1e0781ef,9),(0x360d837b,9),(0x3e0f801f,9),(0x2a0a8015,6),(0x380e7,6)]⟩,
⟨0x1e07bdef,9,[(0x1a06800d,7),(0x39ce7,8),(0x5ad6b,8),(0x16002d6b,8),(0x1a0681ad,8),(0x1a06b40d,8),(0x7bdef,9),(0x1e003def,9),(0x1e07bc0f,9),(0x1e0781ef,9),(0x1e07bde0,9),(0xe039ce7,9)]⟩,
⟨0x360def7b,9,[(0x320c8019,7),(0x5ad6b,8),(0x16002d6b,8),(0x26004e73,8),(0x320c8339,8),(0x320ce419,8),(0x36006f7b,9),(0xdef7b,9),(0x360dec1b,9),(0x360d837b,9),(0x360def60,9),(0x1605ad6b,9)]⟩,
⟨0x3e0ffc1f,9,[(0x3a0e801d,9),(0x1a06800d,7),(0x320c8019,7),(0x1a06b40d,8),(0x320ce419,8),(0x1e07bc0f,9),(0x3a0ef41d,9),(0x360dec1b,9),(0x2e0bdc17,9),(0x3e0f801f,9),(0x2a0a8015,6),(0x6b40d,6)]⟩,
⟨0x2e0bdef7,9,[(0x39ce7,8),(0x26004e73,8),(0x2e0b82f7,9),(0xbdef7,9),(0x2e005ef7,9),(0x2e0bdc17,9),(0x2e0bdee0,9),(0xe039ce7,9),(0x2609ce73,9),(0x2a0a8015,6),(0x39ce0,6),(0x26004e60,6)]⟩,
⟨0x3a0ef7bd,9,[(0x3a0e801d,9),(0x3a0e83bd,10),(0x1a06800d,7),(0x320c8019,7),(0x1a0681ad,8),(0x320c8339,8),(0x1a06b40d,8),(0x320ce419,8),(0x3a0ef41d,9),(0x1a06b5ad,9),(0x320ce739,9),(0x2a0a8015,6)]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem connected : linked [] table=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0Size7 : (((table.drop 0).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7Size7 : (((table.drop 7).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14Size7 : (((table.drop 14).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21Size7 : (((table.drop 21).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28Size7 : (((table.drop 28).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35Size7 : (((table.drop 35).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42Size7 : (((table.drop 42).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49Size7 : (((table.drop 49).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56Size7 : (((table.drop 56).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63Size7 : (((table.drop 63).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part70Size7 : (((table.drop 70).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part77Size7 : (((table.drop 77).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part84Size7 : (((table.drop 84).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part91Size7 : (((table.drop 91).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part98Size7 : (((table.drop 98).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part105Size7 : (((table.drop 105).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part112Size2 : (((table.drop 112).take 2).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allVerified : table.all (nodeOK domain)=true := by
  have h114 : (table.drop 114).all (nodeOK domain)=true := by decide +kernel
  have h112:=all_next table (nodeOK domain) 112 2 part112Size2 h114
  have h105:=all_next table (nodeOK domain) 105 7 part105Size7 h112
  have h98:=all_next table (nodeOK domain) 98 7 part98Size7 h105
  have h91:=all_next table (nodeOK domain) 91 7 part91Size7 h98
  have h84:=all_next table (nodeOK domain) 84 7 part84Size7 h91
  have h77:=all_next table (nodeOK domain) 77 7 part77Size7 h84
  have h70:=all_next table (nodeOK domain) 70 7 part70Size7 h77
  have h63:=all_next table (nodeOK domain) 63 7 part63Size7 h70
  have h56:=all_next table (nodeOK domain) 56 7 part56Size7 h63
  have h49:=all_next table (nodeOK domain) 49 7 part49Size7 h56
  have h42:=all_next table (nodeOK domain) 42 7 part42Size7 h49
  have h35:=all_next table (nodeOK domain) 35 7 part35Size7 h42
  have h28:=all_next table (nodeOK domain) 28 7 part28Size7 h35
  have h21:=all_next table (nodeOK domain) 21 7 part21Size7 h28
  have h14:=all_next table (nodeOK domain) 14 7 part14Size7 h21
  have h7:=all_next table (nodeOK domain) 7 7 part7Size7 h14
  have h0:=all_next table (nodeOK domain) 0 7 part0Size7 h7
  simpa only [List.drop_zero] using h0
theorem verifiedAt (j : Nat) (h : j<table.length) : SubRefute domain (table[j].mask) (table[j].budget) 1 :=
  derive domain table [] (by simp) connected allVerified _ (List.getElem_mem h)
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006
namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
theorem valid12 : SubRefute basis 974028829 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 12 (by decide +kernel)
theorem valid16 : SubRefute basis 974029757 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 16 (by decide +kernel)
theorem valid21 : SubRefute basis 236775 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 21 (by decide +kernel)
theorem valid24 : SubRefute basis 372075 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 24 (by decide +kernel)
theorem valid28 : SubRefute basis 369110379 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 28 (by decide +kernel)
theorem valid31 : SubRefute basis 637554291 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 31 (by decide +kernel)
theorem valid13 : SubRefute basis 436634029 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 13 (by decide +kernel)
theorem valid14 : SubRefute basis 839680825 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 14 (by decide +kernel)
theorem valid32 : SubRefute basis 436646925 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 32 (by decide +kernel)
theorem valid33 : SubRefute basis 839705625 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 33 (by decide +kernel)
theorem valid5 : SubRefute basis 436633613 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 5 (by decide +kernel)
theorem valid9 : SubRefute basis 839680025 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 9 (by decide +kernel)
theorem valid35 : SubRefute basis 507375 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 35 (by decide +kernel)
theorem valid37 : SubRefute basis 905998203 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 37 (by decide +kernel)
theorem valid48 : SubRefute basis 772506359 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 48 (by decide +kernel)
theorem valid53 : SubRefute basis 777975 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 53 (by decide +kernel)
theorem valid58 : SubRefute basis 913275 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 58 (by decide +kernel)
theorem valid61 : SubRefute basis 503332335 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 61 (by decide +kernel)
theorem valid64 : SubRefute basis 771776247 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 64 (by decide +kernel)
theorem valid66 : SubRefute basis 503823375 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 66 (by decide +kernel)
theorem valid67 : SubRefute basis 974058525 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 67 (by decide +kernel)
theorem valid69 : SubRefute basis 906882075 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 69 (by decide +kernel)
theorem valid73 : SubRefute basis 503808495 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 73 (by decide +kernel)
theorem valid77 : SubRefute basis 906855291 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 77 (by decide +kernel)
theorem valid78 : SubRefute basis 772529175 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 78 (by decide +kernel)
theorem valid88 : SubRefute basis 906882912 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 88 (by decide +kernel)
theorem valid94 : SubRefute basis 503823840 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 94 (by decide +kernel)
theorem valid98 : SubRefute basis 772529888 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 98 (by decide +kernel)
theorem valid101 : SubRefute basis 235117799 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 101 (by decide +kernel)
theorem valid102 : SubRefute basis 369470827 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 102 (by decide +kernel)
theorem valid104 : SubRefute basis 638176883 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 104 (by decide +kernel)
theorem valid105 : SubRefute basis 436647341 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 105 (by decide +kernel)
theorem valid106 : SubRefute basis 839706425 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 106 (by decide +kernel)
theorem valid107 : SubRefute basis 1041203231 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 107 (by decide +kernel)
theorem valid108 : SubRefute basis 1041204223 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 108 (by decide +kernel)
theorem valid109 : SubRefute basis 503823855 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 109 (by decide +kernel)
theorem valid110 : SubRefute basis 906882939 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 110 (by decide +kernel)
theorem valid111 : SubRefute basis 1041234975 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 111 (by decide +kernel)
theorem valid112 : SubRefute basis 772529911 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 112 (by decide +kernel)
theorem valid113 : SubRefute basis 974059453 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3006.verifiedAt 113 (by decide +kernel)
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def cuts114 : List (Nat×Nat) := [(0x3a0e801d,9),(0x3a0e83bd,10),(0x39ce7,8),(0x5ad6b,8),(0x16002d6b,8),(0x26004e73,8),(0x1a0681ad,8),(0x320c8339,8),(0x1a06b40d,8),(0x320ce419,8),(0x1a06800d,7),(0x320c8019,7),(0x7bdef,9),(0x36006f7b,9),(0x2e0b82f7,9),(0xbdef7,9),(0xdef7b,9),(0x1e003def,9),(0x2e005ef7,9),(0x1e07bc0f,9),(0x3a0ef41d,9),(0x360dec1b,9),(0x1e0781ef,9),(0x360d837b,9),(0x2e0bdc17,9),(0x360def60,9),(0x1e07bde0,9),(0x2e0bdee0,9),(0xe039ce7,9),(0x1605ad6b,9),(0x2609ce73,9),(0x1a06b5ad,9),(0x320ce739,9),(0x3e0f801f,9),(0x3e0f83ff,10),(0x1e07bdef,10),(0x360def7b,10),(0x3e0ffc1f,10),(0x2e0bdef7,10),(0x3a0ef7bd,10)]
def input114 := mkInpw basis 1041235967 235533404 cuts114
abbrev rejects114 (s : St) := !noptF 1041235967 235533404 805702563 (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+15*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) 12 1 s.ls s.pz s.ws
abbrev roots114 : List St := (input114.sublists.filter (okRoot (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+15*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) (613566627*2^0+613566756*2^30+596523365*2^60+596523235*2^90+596523235*2^120+596523235*2^150+579746019*2^180+579479714*2^210) 12)).map
    (fun l=>⟨0,Nat.sub (613566627*2^0+613566756*2^30+596523365*2^60+596523235*2^90+596523235*2^120+596523235*2^150+579746019*2^180+579479714*2^210) (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem config114 : checkNode basis 1041235967 235533404 805702563 (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+15*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) (613566627*2^0+613566756*2^30+596523365*2^60+596523235*2^90+596523235*2^120+596523235*2^150+579746019*2^180+579479714*2^210) 12 cuts114 input114=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
def cell : Nat := 1041235967
def goal : Nat := 235533404
def opposite : Nat := 805702563
def flags : Nat := 2^154-1
def guard : Nat := packedGuard 40
def reject (k nu : Nat) (s : St) := !noptF cell goal opposite flags guard k nu s.ls s.pz s.ws
def initial := roots114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem agrees : rejects114=reject 12 1 := rfl
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114At0N1 : (((initial).drop 0).take 1).all (reject 12 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114At1N1 : (((initial).drop 1).take 1).all (reject 12 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114At3N1 : (((initial).drop 3).take 1).all (reject 12 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114At4N1 : (((initial).drop 4).take 1).all (reject 12 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
def R3006N114State2Stock := ((initial).drop 2).take 1
def R3006N114State2Binary := R3006N114State2Stock.flatMap (kidsLB cell flags guard 11)
def R3006N114State2Unary := R3006N114State2Stock.flatMap (kidsLU cell flags guard 11)
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt0N3 : (((R3006N114State2Binary).drop 0).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt3N3 : (((R3006N114State2Binary).drop 3).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt6N3 : (((R3006N114State2Binary).drop 6).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt9N3 : (((R3006N114State2Binary).drop 9).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt12N3 : (((R3006N114State2Binary).drop 12).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt15N3 : (((R3006N114State2Binary).drop 15).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt18N3 : (((R3006N114State2Binary).drop 18).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt21N3 : (((R3006N114State2Binary).drop 21).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt24N3 : (((R3006N114State2Binary).drop 24).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt27N3 : (((R3006N114State2Binary).drop 27).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt30N3 : (((R3006N114State2Binary).drop 30).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt33N3 : (((R3006N114State2Binary).drop 33).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt36N3 : (((R3006N114State2Binary).drop 36).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt39N3 : (((R3006N114State2Binary).drop 39).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt42N3 : (((R3006N114State2Binary).drop 42).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt45N3 : (((R3006N114State2Binary).drop 45).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryAt48N3 : (((R3006N114State2Binary).drop 48).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2BinaryDone : (R3006N114State2Binary).all (reject 11 1)=true := by
  have tail51 : ((R3006N114State2Binary).drop 51).all (reject 11 1)=true := by decide +kernel
  have tail48:=all_next (R3006N114State2Binary) (reject 11 1) 48 3 R3006N114State2BinaryAt48N3 tail51
  have tail45:=all_next (R3006N114State2Binary) (reject 11 1) 45 3 R3006N114State2BinaryAt45N3 tail48
  have tail42:=all_next (R3006N114State2Binary) (reject 11 1) 42 3 R3006N114State2BinaryAt42N3 tail45
  have tail39:=all_next (R3006N114State2Binary) (reject 11 1) 39 3 R3006N114State2BinaryAt39N3 tail42
  have tail36:=all_next (R3006N114State2Binary) (reject 11 1) 36 3 R3006N114State2BinaryAt36N3 tail39
  have tail33:=all_next (R3006N114State2Binary) (reject 11 1) 33 3 R3006N114State2BinaryAt33N3 tail36
  have tail30:=all_next (R3006N114State2Binary) (reject 11 1) 30 3 R3006N114State2BinaryAt30N3 tail33
  have tail27:=all_next (R3006N114State2Binary) (reject 11 1) 27 3 R3006N114State2BinaryAt27N3 tail30
  have tail24:=all_next (R3006N114State2Binary) (reject 11 1) 24 3 R3006N114State2BinaryAt24N3 tail27
  have tail21:=all_next (R3006N114State2Binary) (reject 11 1) 21 3 R3006N114State2BinaryAt21N3 tail24
  have tail18:=all_next (R3006N114State2Binary) (reject 11 1) 18 3 R3006N114State2BinaryAt18N3 tail21
  have tail15:=all_next (R3006N114State2Binary) (reject 11 1) 15 3 R3006N114State2BinaryAt15N3 tail18
  have tail12:=all_next (R3006N114State2Binary) (reject 11 1) 12 3 R3006N114State2BinaryAt12N3 tail15
  have tail9:=all_next (R3006N114State2Binary) (reject 11 1) 9 3 R3006N114State2BinaryAt9N3 tail12
  have tail6:=all_next (R3006N114State2Binary) (reject 11 1) 6 3 R3006N114State2BinaryAt6N3 tail9
  have tail3:=all_next (R3006N114State2Binary) (reject 11 1) 3 3 R3006N114State2BinaryAt3N3 tail6
  have tail0:=all_next (R3006N114State2Binary) (reject 11 1) 0 3 R3006N114State2BinaryAt0N3 tail3
  simpa only [List.drop_zero] using tail0
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2UnaryAt0N3 : (((R3006N114State2Unary).drop 0).take 3).all (reject 11 0)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2UnaryAt3N3 : (((R3006N114State2Unary).drop 3).take 3).all (reject 11 0)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2UnaryAt6N2 : (((R3006N114State2Unary).drop 6).take 2).all (reject 11 0)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State2UnaryDone : (R3006N114State2Unary).all (reject 11 0)=true := by
  have tail8 : ((R3006N114State2Unary).drop 8).all (reject 11 0)=true := by decide +kernel
  have tail6:=all_next (R3006N114State2Unary) (reject 11 0) 6 2 R3006N114State2UnaryAt6N2 tail8
  have tail3:=all_next (R3006N114State2Unary) (reject 11 0) 3 3 R3006N114State2UnaryAt3N3 tail6
  have tail0:=all_next (R3006N114State2Unary) (reject 11 0) 0 3 R3006N114State2UnaryAt0N3 tail3
  simpa only [List.drop_zero] using tail0
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114At2N1Expanded : (R3006N114State2Stock).all (reject 12 1)=true := by
  apply expand_refute cell goal opposite flags guard 9 1 R3006N114State2Stock (by decide +kernel)
  · exact R3006N114State2BinaryDone
  · exact R3006N114State2UnaryDone
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
def R3006N114State5Stock := ((initial).drop 5).take 1
def R3006N114State5Binary := R3006N114State5Stock.flatMap (kidsLB cell flags guard 11)
def R3006N114State5Unary := R3006N114State5Stock.flatMap (kidsLU cell flags guard 11)
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt0N3 : (((R3006N114State5Binary).drop 0).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt3N3 : (((R3006N114State5Binary).drop 3).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt6N3 : (((R3006N114State5Binary).drop 6).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt9N3 : (((R3006N114State5Binary).drop 9).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt12N3 : (((R3006N114State5Binary).drop 12).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt15N3 : (((R3006N114State5Binary).drop 15).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt18N3 : (((R3006N114State5Binary).drop 18).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt21N3 : (((R3006N114State5Binary).drop 21).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt24N3 : (((R3006N114State5Binary).drop 24).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt27N3 : (((R3006N114State5Binary).drop 27).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt30N3 : (((R3006N114State5Binary).drop 30).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt33N3 : (((R3006N114State5Binary).drop 33).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt36N3 : (((R3006N114State5Binary).drop 36).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt39N3 : (((R3006N114State5Binary).drop 39).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt42N3 : (((R3006N114State5Binary).drop 42).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt45N3 : (((R3006N114State5Binary).drop 45).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt48N3 : (((R3006N114State5Binary).drop 48).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt51N3 : (((R3006N114State5Binary).drop 51).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryAt54N1 : (((R3006N114State5Binary).drop 54).take 1).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5BinaryDone : (R3006N114State5Binary).all (reject 11 1)=true := by
  have tail55 : ((R3006N114State5Binary).drop 55).all (reject 11 1)=true := by decide +kernel
  have tail54:=all_next (R3006N114State5Binary) (reject 11 1) 54 1 R3006N114State5BinaryAt54N1 tail55
  have tail51:=all_next (R3006N114State5Binary) (reject 11 1) 51 3 R3006N114State5BinaryAt51N3 tail54
  have tail48:=all_next (R3006N114State5Binary) (reject 11 1) 48 3 R3006N114State5BinaryAt48N3 tail51
  have tail45:=all_next (R3006N114State5Binary) (reject 11 1) 45 3 R3006N114State5BinaryAt45N3 tail48
  have tail42:=all_next (R3006N114State5Binary) (reject 11 1) 42 3 R3006N114State5BinaryAt42N3 tail45
  have tail39:=all_next (R3006N114State5Binary) (reject 11 1) 39 3 R3006N114State5BinaryAt39N3 tail42
  have tail36:=all_next (R3006N114State5Binary) (reject 11 1) 36 3 R3006N114State5BinaryAt36N3 tail39
  have tail33:=all_next (R3006N114State5Binary) (reject 11 1) 33 3 R3006N114State5BinaryAt33N3 tail36
  have tail30:=all_next (R3006N114State5Binary) (reject 11 1) 30 3 R3006N114State5BinaryAt30N3 tail33
  have tail27:=all_next (R3006N114State5Binary) (reject 11 1) 27 3 R3006N114State5BinaryAt27N3 tail30
  have tail24:=all_next (R3006N114State5Binary) (reject 11 1) 24 3 R3006N114State5BinaryAt24N3 tail27
  have tail21:=all_next (R3006N114State5Binary) (reject 11 1) 21 3 R3006N114State5BinaryAt21N3 tail24
  have tail18:=all_next (R3006N114State5Binary) (reject 11 1) 18 3 R3006N114State5BinaryAt18N3 tail21
  have tail15:=all_next (R3006N114State5Binary) (reject 11 1) 15 3 R3006N114State5BinaryAt15N3 tail18
  have tail12:=all_next (R3006N114State5Binary) (reject 11 1) 12 3 R3006N114State5BinaryAt12N3 tail15
  have tail9:=all_next (R3006N114State5Binary) (reject 11 1) 9 3 R3006N114State5BinaryAt9N3 tail12
  have tail6:=all_next (R3006N114State5Binary) (reject 11 1) 6 3 R3006N114State5BinaryAt6N3 tail9
  have tail3:=all_next (R3006N114State5Binary) (reject 11 1) 3 3 R3006N114State5BinaryAt3N3 tail6
  have tail0:=all_next (R3006N114State5Binary) (reject 11 1) 0 3 R3006N114State5BinaryAt0N3 tail3
  simpa only [List.drop_zero] using tail0
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5UnaryAt0N3 : (((R3006N114State5Unary).drop 0).take 3).all (reject 11 0)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5UnaryAt3N3 : (((R3006N114State5Unary).drop 3).take 3).all (reject 11 0)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114State5UnaryDone : (R3006N114State5Unary).all (reject 11 0)=true := by
  have tail6 : ((R3006N114State5Unary).drop 6).all (reject 11 0)=true := by decide +kernel
  have tail3:=all_next (R3006N114State5Unary) (reject 11 0) 3 3 R3006N114State5UnaryAt3N3 tail6
  have tail0:=all_next (R3006N114State5Unary) (reject 11 0) 0 3 R3006N114State5UnaryAt0N3 tail3
  simpa only [List.drop_zero] using tail0
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114At5N1Expanded : (R3006N114State5Stock).all (reject 12 1)=true := by
  apply expand_refute cell goal opposite flags guard 9 1 R3006N114State5Stock (by decide +kernel)
  · exact R3006N114State5BinaryDone
  · exact R3006N114State5UnaryDone
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3006N114Done : (initial).all (reject 12 1)=true := by
  have tail6 : ((initial).drop 6).all (reject 12 1)=true := by decide +kernel
  have tail5:=all_next (initial) (reject 12 1) 5 1 R3006N114At5N1Expanded tail6
  have tail4:=all_next (initial) (reject 12 1) 4 1 R3006N114At4N1 tail5
  have tail3:=all_next (initial) (reject 12 1) 3 1 R3006N114At3N1 tail4
  have tail2:=all_next (initial) (reject 12 1) 2 1 R3006N114At2N1Expanded tail3
  have tail1:=all_next (initial) (reject 12 1) 1 1 R3006N114At1N1 tail2
  have tail0:=all_next (initial) (reject 12 1) 0 1 R3006N114At0N1 tail1
  simpa only [List.drop_zero] using tail0
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.Parts114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dead114 : roots114.all rejects114=true := by rw [agrees];exact R3006N114Done
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid114 : SubRefute basis 1041235967 12 1 := prove_submat basis config114 (ball_cons valid12 (ball_cons valid16 (ball_cons valid21 (ball_cons valid24 (ball_cons valid28 (ball_cons valid31 (ball_cons valid13 (ball_cons valid14 (ball_cons valid32 (ball_cons valid33 (ball_cons valid5 (ball_cons valid9 (ball_cons valid35 (ball_cons valid37 (ball_cons valid48 (ball_cons valid53 (ball_cons valid58 (ball_cons valid61 (ball_cons valid64 (ball_cons valid66 (ball_cons valid67 (ball_cons valid69 (ball_cons valid73 (ball_cons valid77 (ball_cons valid78 (ball_cons valid88 (ball_cons valid94 (ball_cons valid98 (ball_cons valid101 (ball_cons valid102 (ball_cons valid104 (ball_cons valid105 (ball_cons valid106 (ball_cons valid107 (ball_cons valid108 (ball_cons valid109 (ball_cons valid110 (ball_cons valid111 (ball_cons valid112 (ball_cons valid113 (ball_nil))))))))))))))))))))))))))))))))))))))))) dead114
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
abbrev domain := PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.basis
def table : List Entry := [
⟨0x7380e0,6,[]⟩,
⟨0x528000,3,[]⟩,
⟨0x529400,4,[]⟩,
⟨0x5280a0,4,[]⟩,
⟨0x701ce0,5,[]⟩,
⟨0x739c00,5,[]⟩,
⟨0x5294a0,5,[]⟩,
⟨0x300c60,3,[]⟩,
⟨0x7000e0,3,[]⟩,
⟨0x738000,3,[]⟩,
⟨0xc60,3,[]⟩,
⟨0x6000c0,3,[]⟩,
⟨0x739ce0,8,[(0x7380e0,7),(0x528000,4),(0x529400,5),(0x5280a0,5),(0x701ce0,6),(0x739c00,6),(0x5294a0,6),(0x300c60,4),(0x7000e0,4),(0x738000,4),(0xc60,4),(0x6000c0,4)]⟩,
⟨0xb5ac00,5,[]⟩,
⟨0x318c60,4,[]⟩,
⟨0x18c60,4,[]⟩,
⟨0xb5ad60,7,[(0xb5ac00,6),(0x300c60,4),(0xc60,4),(0x318c60,5),(0x18c60,5)]⟩,
⟨0xd68000,4,[]⟩,
⟨0xd681a0,5,[]⟩,
⟨0xf781e0,7,[(0x7380e0,7),(0x528000,4),(0x5280a0,5),(0xd68000,5),(0xd681a0,6)]⟩,
⟨0xd6b400,5,[]⟩,
⟨0xf7bde0,9,[(0x739ce0,9),(0x7380e0,7),(0xb5ad60,8),(0xf781e0,8),(0x529400,5),(0x5280a0,5),(0xd68000,5),(0x528000,4),(0x701ce0,6),(0xb5ac00,6),(0x739c00,6),(0xd6b400,6)]⟩,
⟨0x948009,3,[]⟩,
⟨0x48009,3,[]⟩,
⟨0x94a409,4,[]⟩,
⟨0x4a409,4,[]⟩,
⟨0xb5ac0b,7,[(0xb5ac00,6),(0x948009,4),(0x48009,4),(0x94a409,5),(0x4a409,5)]⟩,
⟨0x5ad60,5,[]⟩,
⟨0x5ad6b,7,[(0xc60,4),(0x48009,4),(0x18c60,5),(0x4a409,5),(0x5ad60,6)]⟩,
⟨0xb5ad6b,9,[(0xb5ad60,8),(0xb5ac0b,8),(0xb5ac00,6),(0x5ad6b,8),(0x300c60,4),(0x948009,4),(0xc60,4),(0x48009,4),(0x318c60,5),(0x94a409,5),(0x18c60,5),(0x4a409,5)]⟩,
⟨0xd6800d,6,[]⟩,
⟨0x15a8015,5,[]⟩,
⟨0x1de801d,7,[(0xd6800d,7),(0x528000,4),(0xd68000,5),(0x15a8015,6),(0x948009,4)]⟩,
⟨0xd6b40d,7,[(0xd6800d,7),(0x528000,4),(0x529400,5),(0xd68000,5),(0xd6b400,6)]⟩,
⟨0xd681ad,7,[(0xd6800d,7),(0x528000,4),(0x5280a0,5),(0xd68000,5),(0xd681a0,6)]⟩,
⟨0x19c8019,4,[]⟩,
⟨0x1bdec1b,8,[(0xb5ac0b,8),(0xb5ac00,6),(0x948009,4),(0x48009,4),(0x19c8019,5)]⟩,
⟨0x1def41d,8,[(0xd6800d,7),(0x1de801d,8),(0xd6b40d,8),(0x529400,5),(0xd68000,5)]⟩,
⟨0xf7bc0f,8,[(0xd6800d,7),(0xd6b40d,8),(0xb5ac0b,8),(0x529400,5),(0xd68000,5)]⟩,
⟨0xf781ef,8,[(0xd6800d,7),(0x7380e0,7),(0xd681ad,8),(0xf781e0,8),(0x5280a0,5)]⟩,
⟨0x1de83bd,8,[(0xd6800d,7),(0x1de801d,8),(0xd681ad,8),(0x5280a0,5),(0xd68000,5)]⟩,
⟨0x15a82b5,6,[]⟩,
⟨0x528005,3,[]⟩,
⟨0x7380e7,6,[(0x7380e0,7),(0x528000,4),(0x5280a0,5),(0x7000e0,4),(0x528005,4)]⟩,
⟨0x630000,3,[]⟩,
⟨0x14a0000,3,[]⟩,
⟨0x6300c0,4,[]⟩,
⟨0x14a0280,4,[]⟩,
⟨0x16b02c0,6,[(0x6000c0,4),(0x630000,4),(0x14a0000,4),(0x6300c0,5),(0x14a0280,5)]⟩,
⟨0x17b82e0,6,[(0x7380e0,7),(0x528000,4),(0x5280a0,5),(0x16b02c0,7),(0x7000e0,4)]⟩,
⟨0x16b02d6,7,[(0x16b02c0,7),(0x6000c0,4),(0x630000,4),(0x14a0000,4),(0x6300c0,5)]⟩,
⟨0x17b82f7,8,[(0x7380e0,7),(0x5280a0,5),(0x528000,4),(0x15a8015,6),(0x15a82b5,7),(0x7380e7,7),(0x17b82e0,7),(0x16b02c0,7),(0x16b02d6,8),(0x7000e0,4),(0x528005,4),(0x738000,4)]⟩,
⟨0x16b5ac0,7,[(0x16b02c0,7),(0x6000c0,4),(0x630000,4),(0x14a0000,4),(0x6300c0,5)]⟩,
⟨0x17bdee0,8,[(0x739ce0,9),(0x7380e0,7),(0x529400,5),(0x5280a0,5),(0x528000,4),(0x701ce0,6),(0x739c00,6),(0x5294a0,6),(0x17b82e0,7),(0x16b02c0,7),(0x16b5ac0,8),(0x300c60,4)]⟩,
⟨0xd6b5ad,8,[(0xd6800d,7),(0xd6b40d,8),(0xd681ad,8),(0x529400,5),(0x5280a0,5)]⟩,
⟨0x28005,3,[]⟩,
⟨0x29405,4,[]⟩,
⟨0x39ce0,5,[]⟩,
⟨0x39ce7,7,[(0xc60,4),(0x28005,4),(0x18c60,5),(0x29405,5),(0x39ce0,6)]⟩,
⟨0x739ce7,8,[(0x739ce0,9),(0x7380e0,7),(0x529400,5),(0x5280a0,5),(0x528000,4),(0x701ce0,6),(0x739c00,6),(0x5294a0,6),(0x7380e7,7),(0x39ce7,8),(0x300c60,4),(0x7000e0,4)]⟩,
⟨0xf7bdef,9,[(0x739ce0,9),(0xf7bde0,10),(0xb5ad6b,10),(0xd6800d,7),(0x7380e0,7),(0xd6b40d,8),(0xb5ad60,8),(0xb5ac0b,8),(0xd681ad,8),(0xf781e0,8),(0xf7bc0f,9),(0xf781ef,9)]⟩,
⟨0x1fffc1f,9,[(0xd6800d,7),(0x1de801d,8),(0xd6b40d,8),(0xb5ac0b,8),(0x1bdec1b,9),(0x1def41d,9),(0xf7bc0f,9),(0xb5ac00,6),(0x739c00,6),(0xd6b400,6),(0x15a8015,6),(0x529400,5)]⟩,
⟨0x1ff83ff,9,[(0xd6800d,7),(0x7380e0,7),(0x1de801d,8),(0xd681ad,8),(0xf781e0,8),(0xf781ef,9),(0x1de83bd,9),(0x17b82f7,9),(0x15a8015,6),(0xd681a0,6),(0x5280a0,5),(0xd68000,5)]⟩,
⟨0x1bdef60,7,[(0xb5ad60,8),(0xb5ac00,6),(0x300c60,4),(0xc60,4),(0x318c60,5)]⟩,
⟨0xc8019,4,[]⟩,
⟨0x5816b,5,[]⟩,
⟨0x2d6b,5,[]⟩,
⟨0x4e73,5,[]⟩,
⟨0x5ac0b,5,[]⟩,
⟨0xce419,5,[]⟩,
⟨0xdef7b,8,[(0x5ad6b,8),(0xc8019,5),(0x18c60,5),(0x4a409,5),(0xc60,4),(0x48009,4),(0x5ad60,6),(0x5816b,6),(0x2d6b,6),(0x4e73,6),(0x5ac0b,6),(0xce419,6)]⟩,
⟨0x1bdef7b,9,[(0xb5ad6b,10),(0xb5ad60,8),(0xb5ac0b,8),(0x1bdec1b,9),(0xb5ac00,6),(0x1bdef60,8),(0x5ad6b,8),(0xdef7b,9),(0x19c8019,5),(0x318c60,5),(0x94a409,5),(0xc8019,5)]⟩,
⟨0x1def7bd,9,[(0xd6800d,7),(0x1de801d,8),(0xd6b40d,8),(0xd681ad,8),(0x1def41d,9),(0x1de83bd,9),(0xd6b5ad,9),(0xd6b400,6),(0x15a8015,6),(0xd681a0,6),(0x5294a0,6),(0x529400,5)]⟩,
⟨0x17bdef7,9,[(0x739ce0,9),(0x7380e0,7),(0x17b82f7,9),(0x17bdee0,9),(0x739ce7,9),(0x701ce0,6),(0x739c00,6),(0x15a8015,6),(0x5294a0,6),(0x529400,5),(0x5280a0,5),(0x528000,4)]⟩,
⟨0x1ffffe0,9,[(0x739ce0,9),(0xf7bde0,10),(0x7380e0,7),(0xb5ad60,8),(0xf781e0,8),(0x17bdee0,9),(0x701ce0,6),(0xb5ac00,6),(0x739c00,6),(0xd6b400,6),(0xd681a0,6),(0x5294a0,6)]⟩,
⟨0xf7bc00,6,[]⟩,
⟨0xd6b5a0,6,[]⟩,
⟨0x15ad415,6,[]⟩,
⟨0xf7800f,6,[(0xd6800d,7),(0x528000,4),(0xd68000,5),(0x948009,4),(0x528005,4)]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem connected : linked [] table=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0Size7 : (((table.drop 0).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7Size7 : (((table.drop 7).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14Size7 : (((table.drop 14).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21Size7 : (((table.drop 21).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28Size7 : (((table.drop 28).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35Size7 : (((table.drop 35).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42Size7 : (((table.drop 42).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49Size7 : (((table.drop 49).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56Size7 : (((table.drop 56).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63Size7 : (((table.drop 63).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part70Size7 : (((table.drop 70).take 7).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part77Size2 : (((table.drop 77).take 2).all (nodeOK domain))=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allVerified : table.all (nodeOK domain)=true := by
  have h79 : (table.drop 79).all (nodeOK domain)=true := by decide +kernel
  have h77:=all_next table (nodeOK domain) 77 2 part77Size2 h79
  have h70:=all_next table (nodeOK domain) 70 7 part70Size7 h77
  have h63:=all_next table (nodeOK domain) 63 7 part63Size7 h70
  have h56:=all_next table (nodeOK domain) 56 7 part56Size7 h63
  have h49:=all_next table (nodeOK domain) 49 7 part49Size7 h56
  have h42:=all_next table (nodeOK domain) 42 7 part42Size7 h49
  have h35:=all_next table (nodeOK domain) 35 7 part35Size7 h42
  have h28:=all_next table (nodeOK domain) 28 7 part28Size7 h35
  have h21:=all_next table (nodeOK domain) 21 7 part21Size7 h28
  have h14:=all_next table (nodeOK domain) 14 7 part14Size7 h21
  have h7:=all_next table (nodeOK domain) 7 7 part7Size7 h14
  have h0:=all_next table (nodeOK domain) 0 7 part0Size7 h7
  simpa only [List.drop_zero] using h0
theorem verifiedAt (j : Nat) (h : j<table.length) : SubRefute domain (table[j].mask) (table[j].budget) 1 :=
  derive domain table [] (by simp) connected allVerified _ (List.getElem_mem h)
end PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001
namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
theorem valid12 : SubRefute basis 7576800 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 12 (by decide +kernel)
theorem valid21 : SubRefute basis 16236000 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 21 (by decide +kernel)
theorem valid29 : SubRefute basis 11906411 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 29 (by decide +kernel)
theorem valid32 : SubRefute basis 31359005 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 32 (by decide +kernel)
theorem valid33 : SubRefute basis 14070797 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 33 (by decide +kernel)
theorem valid16 : SubRefute basis 11906400 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 16 (by decide +kernel)
theorem valid26 : SubRefute basis 11906059 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 26 (by decide +kernel)
theorem valid34 : SubRefute basis 14057901 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 34 (by decide +kernel)
theorem valid19 : SubRefute basis 16220640 7 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 19 (by decide +kernel)
theorem valid30 : SubRefute basis 14057485 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 30 (by decide +kernel)
theorem valid0 : SubRefute basis 7569632 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 0 (by decide +kernel)
theorem valid36 : SubRefute basis 29223963 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 36 (by decide +kernel)
theorem valid37 : SubRefute basis 31388701 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 37 (by decide +kernel)
theorem valid38 : SubRefute basis 16235535 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 38 (by decide +kernel)
theorem valid39 : SubRefute basis 16220655 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 39 (by decide +kernel)
theorem valid40 : SubRefute basis 31359933 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 40 (by decide +kernel)
theorem valid51 : SubRefute basis 24871671 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 51 (by decide +kernel)
theorem valid53 : SubRefute basis 24895200 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 53 (by decide +kernel)
theorem valid54 : SubRefute basis 14071213 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 54 (by decide +kernel)
theorem valid59 : SubRefute basis 7576807 8 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 59 (by decide +kernel)
theorem valid60 : SubRefute basis 16236015 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 60 (by decide +kernel)
theorem valid61 : SubRefute basis 33553439 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 61 (by decide +kernel)
theorem valid62 : SubRefute basis 33522687 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 62 (by decide +kernel)
theorem valid71 : SubRefute basis 29224827 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 71 (by decide +kernel)
theorem valid72 : SubRefute basis 31389629 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 72 (by decide +kernel)
theorem valid73 : SubRefute basis 24895223 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 73 (by decide +kernel)
theorem valid74 : SubRefute basis 33554400 9 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 74 (by decide +kernel)
theorem valid75 : SubRefute basis 16235520 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 75 (by decide +kernel)
theorem valid76 : SubRefute basis 14071200 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 76 (by decide +kernel)
theorem valid41 : SubRefute basis 22708917 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 41 (by decide +kernel)
theorem valid77 : SubRefute basis 22729749 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 77 (by decide +kernel)
theorem valid78 : SubRefute basis 16220175 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 78 (by decide +kernel)
theorem valid43 : SubRefute basis 7569639 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 43 (by decide +kernel)
theorem valid49 : SubRefute basis 24871648 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 49 (by decide +kernel)
theorem valid48 : SubRefute basis 23790272 6 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 48 (by decide +kernel)
theorem valid4 : SubRefute basis 7347424 5 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 4 (by decide +kernel)
theorem valid13 : SubRefute basis 11906048 5 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 13 (by decide +kernel)
theorem valid5 : SubRefute basis 7576576 5 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 5 (by decide +kernel)
theorem valid20 : SubRefute basis 14070784 5 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 20 (by decide +kernel)
theorem valid31 : SubRefute basis 22708245 5 1 := PEqualNP.Outside.V_meta_125011__k14_aux.Compact3001.verifiedAt 31 (by decide +kernel)
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes
def cuts79 : List (Nat×Nat) := [(0x739ce0,9),(0xf7bde0,10),(0xb5ad6b,10),(0x1de801d,8),(0xd6b40d,8),(0xb5ad60,8),(0xb5ac0b,8),(0xd681ad,8),(0xf781e0,8),(0xd6800d,7),(0x7380e0,7),(0x1bdec1b,9),(0x1def41d,9),(0xf7bc0f,9),(0xf781ef,9),(0x1de83bd,9),(0x17b82f7,9),(0x17bdee0,9),(0xd6b5ad,9),(0x739ce7,9),(0xf7bdef,10),(0x1fffc1f,10),(0x1ff83ff,10),(0x1bdef7b,10),(0x1def7bd,10),(0x17bdef7,10),(0x1ffffe0,10),(0xf7bc00,7),(0xd6b5a0,7),(0x15a82b5,7),(0x15ad415,7),(0xf7800f,7),(0x7380e7,7),(0x17b82e0,7),(0x16b02c0,7),(0x701ce0,6),(0xb5ac00,6),(0x739c00,6),(0xd6b400,6),(0x15a8015,6)]
def input79 := mkInpw basis 33554431 4846684 cuts79
abbrev rejects79 (s : St) := !noptF 33554431 4846684 28707747 (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+63*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) 12 1 s.ls s.pz s.ws
abbrev roots79 : List St := (input79.sublists.filter (okRoot (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+63*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) (613558435*2^0+630343972*2^30+596523237*2^60+596523235*2^90+579479714*2^120+630610082*2^150+630610277*2^180+647653798*2^210) 12)).map
    (fun l=>⟨0,Nat.sub (613558435*2^0+630343972*2^30+596523237*2^60+596523235*2^90+579479714*2^120+630610082*2^150+630610277*2^180+647653798*2^210) (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem config79 : checkNode basis 33554431 4846684 28707747 (1073741823*2^0+1073741823*2^30+1073741823*2^60+1073741823*2^90+1073741823*2^120+63*2^150) (545392672*2^0+545392672*2^30+545392672*2^60+545392672*2^90+545392672*2^120+545392672*2^150+545392672*2^180+545392672*2^210) (613558435*2^0+630343972*2^30+596523237*2^60+596523235*2^90+579479714*2^120+630610082*2^150+630610277*2^180+647653798*2^210) 12 cuts79 input79=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
def cell : Nat := 33554431
def goal : Nat := 4846684
def opposite : Nat := 28707747
def flags : Nat := 2^156-1
def guard : Nat := packedGuard 40
def reject (k nu : Nat) (s : St) := !noptF cell goal opposite flags guard k nu s.ls s.pz s.ws
def initial := roots79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem agrees : rejects79=reject 12 1 := rfl
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
def R3001N79State0Stock := ((initial).drop 0).take 1
def R3001N79State0Binary := R3001N79State0Stock.flatMap (kidsLB cell flags guard 11)
def R3001N79State0Unary := R3001N79State0Stock.flatMap (kidsLU cell flags guard 11)
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryAt0N3 : (((R3001N79State0Binary).drop 0).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryAt3N3 : (((R3001N79State0Binary).drop 3).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryAt6N3 : (((R3001N79State0Binary).drop 6).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryAt9N3 : (((R3001N79State0Binary).drop 9).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryAt12N3 : (((R3001N79State0Binary).drop 12).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryAt15N3 : (((R3001N79State0Binary).drop 15).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryAt18N3 : (((R3001N79State0Binary).drop 18).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryAt21N3 : (((R3001N79State0Binary).drop 21).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryAt24N3 : (((R3001N79State0Binary).drop 24).take 3).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryAt27N2 : (((R3001N79State0Binary).drop 27).take 2).all (reject 11 1)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0BinaryDone : (R3001N79State0Binary).all (reject 11 1)=true := by
  have tail29 : ((R3001N79State0Binary).drop 29).all (reject 11 1)=true := by decide +kernel
  have tail27:=all_next (R3001N79State0Binary) (reject 11 1) 27 2 R3001N79State0BinaryAt27N2 tail29
  have tail24:=all_next (R3001N79State0Binary) (reject 11 1) 24 3 R3001N79State0BinaryAt24N3 tail27
  have tail21:=all_next (R3001N79State0Binary) (reject 11 1) 21 3 R3001N79State0BinaryAt21N3 tail24
  have tail18:=all_next (R3001N79State0Binary) (reject 11 1) 18 3 R3001N79State0BinaryAt18N3 tail21
  have tail15:=all_next (R3001N79State0Binary) (reject 11 1) 15 3 R3001N79State0BinaryAt15N3 tail18
  have tail12:=all_next (R3001N79State0Binary) (reject 11 1) 12 3 R3001N79State0BinaryAt12N3 tail15
  have tail9:=all_next (R3001N79State0Binary) (reject 11 1) 9 3 R3001N79State0BinaryAt9N3 tail12
  have tail6:=all_next (R3001N79State0Binary) (reject 11 1) 6 3 R3001N79State0BinaryAt6N3 tail9
  have tail3:=all_next (R3001N79State0Binary) (reject 11 1) 3 3 R3001N79State0BinaryAt3N3 tail6
  have tail0:=all_next (R3001N79State0Binary) (reject 11 1) 0 3 R3001N79State0BinaryAt0N3 tail3
  simpa only [List.drop_zero] using tail0
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0UnaryAt0N3 : (((R3001N79State0Unary).drop 0).take 3).all (reject 11 0)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0UnaryAt3N2 : (((R3001N79State0Unary).drop 3).take 2).all (reject 11 0)=true := by decide +kernel
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79State0UnaryDone : (R3001N79State0Unary).all (reject 11 0)=true := by
  have tail5 : ((R3001N79State0Unary).drop 5).all (reject 11 0)=true := by decide +kernel
  have tail3:=all_next (R3001N79State0Unary) (reject 11 0) 3 2 R3001N79State0UnaryAt3N2 tail5
  have tail0:=all_next (R3001N79State0Unary) (reject 11 0) 0 3 R3001N79State0UnaryAt0N3 tail3
  simpa only [List.drop_zero] using tail0
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79At0N1Expanded : (R3001N79State0Stock).all (reject 12 1)=true := by
  apply expand_refute cell goal opposite flags guard 9 1 R3001N79State0Stock (by decide +kernel)
  · exact R3001N79State0BinaryDone
  · exact R3001N79State0UnaryDone
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R3001N79Done : (initial).all (reject 12 1)=true := by
  have tail1 : ((initial).drop 1).all (reject 12 1)=true := by decide +kernel
  have tail0:=all_next (initial) (reject 12 1) 0 1 R3001N79At0N1Expanded tail1
  simpa only [List.drop_zero] using tail0
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001
open PEqualNP.Outside.V_meta_125011__k14_aux.Lanes PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.Parts79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dead79 : roots79.all rejects79=true := by rw [agrees];exact R3001N79Done
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid79 : SubRefute basis 33554431 12 1 := prove_submat basis config79 (ball_cons valid12 (ball_cons valid21 (ball_cons valid29 (ball_cons valid32 (ball_cons valid33 (ball_cons valid16 (ball_cons valid26 (ball_cons valid34 (ball_cons valid19 (ball_cons valid30 (ball_cons valid0 (ball_cons valid36 (ball_cons valid37 (ball_cons valid38 (ball_cons valid39 (ball_cons valid40 (ball_cons valid51 (ball_cons valid53 (ball_cons valid54 (ball_cons valid59 (ball_cons valid60 (ball_cons valid61 (ball_cons valid62 (ball_cons valid71 (ball_cons valid72 (ball_cons valid73 (ball_cons valid74 (ball_cons valid75 (ball_cons valid76 (ball_cons valid41 (ball_cons valid77 (ball_cons valid78 (ball_cons valid43 (ball_cons valid49 (ball_cons valid48 (ball_cons valid4 (ball_cons valid13 (ball_cons valid5 (ball_cons valid20 (ball_cons valid31 (ball_nil))))))))))))))))))))))))))))))))))))))))) dead79
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001

namespace PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401
theorem valid186 : PEqualNP.Outside.V_meta_125011__k14_aux.Lanes.SubRefute basis 1073741823 13 1 := TwoFaces.fromFaces PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3006.valid114 PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation3001.valid79
end PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401

theorem PEqualNP.Outside.V_meta_125011__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C →
  14 ≤ C.size)) :=
  PEqualNP.Outside.V_meta_125011__k14_aux.Duplicate.exactFromTwo
    (PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.OrdinaryQuotient.applies PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation2000.valid238)
    (PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.SparseQuotient.applies PEqualNP.Outside.V_meta_125011__k14_aux.LaneObligation1401.valid186)