import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119534

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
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

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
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

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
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

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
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

set_option maxRecDepth 4000 in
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


def mops (x y : W) : List W := [x &&& y, x ||| y]
abbrev mbasic (a b : W) : Finset W := (mops a b).toFinset

theorem mops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ mbasic a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [mbasic, mops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  rcases hz with rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, ha, hb]

theorem mcuts_full {k : ℕ} {ws : List W}
    (h : live mbasic (~~~goal) k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i (~~~goal) := by unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (mops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem mops_swap (a b : W) : mbasic a b = mbasic b a := by
  ext z
  simp only [mbasic, mops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

def mdispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (mops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def moptimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [~~~goal])
  | k + 1, extra, ws => (ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => mdispatch extra (moptimized k) a b r)

theorem mdispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ mbasic a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    mdispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem moptimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live mbasic (~~~goal) n ws.toFinset) :
    moptimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [moptimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [moptimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ mbasic a b) :
          mdispatch extra (moptimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live mbasic (~~~goal) k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply mdispatch_complete (k := k) (extra := extra) (moptimized k) hop hk (by omega) (by omega) (mcuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [moptimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (mops_swap a b ▸ hz)⟩

def msearch (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && moptimized n (n+1-ws.length) ws

theorem msearch_complete (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build mbasic (~~~goal) n inputs.toFinset) : msearch n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live mbasic (~~~goal) n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, mcuts_full hl', moptimized_complete n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

def mholds (av : Finset W) (z : W) : Prop := z = 0 ∨ z = ~~~0 ∨ z ∈ av

theorem mholds_insert {av : Finset W} {z a : W} (h : mholds av z) : mholds (insert a av) z := by
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def mreachable (av : Finset W) (z : W) : Prop :=
  mholds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ mbasic a b, mholds (insert w av) z

theorem mand_reach {av : Finset W} {x y : W} (hx : mholds av x) (hy : mholds av y) :
    mreachable av (x &&& y) := by
  have const : mholds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change mreachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change mreachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : x = y
  · subst h; rw [BitVec.and_self]; exact .inl oldx
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [mbasic, mops], .inr (.inr (Finset.mem_insert_self ..))⟩

theorem mor_reach {av : Finset W} {x y : W} (hx : mholds av x) (hy : mholds av y) :
    mreachable av (x ||| y) := by
  have ones : mholds av (~~~0 : W) := .inr (.inl rfl)
  have oldx := hx
  rcases hx with rfl|rfl|ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]; exact .inl hy
  · change mreachable av (BitVec.allOnes 256 ||| y)
    rw [BitVec.allOnes_or]; exact .inl ones
  rcases hy with rfl|rfl|hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]; exact .inl oldx
  · change mreachable av (x ||| BitVec.allOnes 256)
    rw [BitVec.or_allOnes]; exact .inl ones
  by_cases h : x = y
  · subst h; rw [BitVec.or_self]; exact .inl oldx
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [mbasic, mops], .inr (.inr (Finset.mem_insert_self ..))⟩

def mlegal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

theorem mlegal_legal {g : Gate} (h : mlegal g) : legal g := by
  rcases h with ⟨h | h, c⟩
  · exact ⟨.inl h, c⟩
  · exact ⟨.inr (.inl h), c⟩

theorem mavailable_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, mholds av u) (i : ℕ) :
    mholds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem mgate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, mholds av u)
    (g : Gate) (hg : mlegal g) : mreachable av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl <;> simp only [
    action,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (mavailable_read hw _)
    | exact mand_reach (mavailable_read hw _) (mavailable_read hw _)
    | exact mor_reach (mavailable_read hw _) (mavailable_read hw _)

set_option maxRecDepth 4000 in
theorem mcompile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, mlegal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, mholds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    build mbasic (~~~goal) gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ mavailable_read hw out
    rcases h with zero|ones|ht
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ht
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (mlegal_legal (hg g (by simp)))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, mholds A u) (new : mholds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    rcases mgate_reach w av hw g (hg g (by simp)) with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a,ha,b,hb,ne,new,op,cont (insert new av) (fun u hu => mholds_insert (hw u hu)) rep⟩

abbrev Z := ℕ × ℕ

def st (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def bor (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
def band (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x
def bnot (x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false x
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl
theorem bor_eq (x y : Bool) : bor x y = (x || y) := by cases x <;> rfl
theorem band_eq (x y : Bool) : band x y = (x && y) := by cases x <;> rfl
theorem bnot_eq (x : Bool) : bnot x = !x := by cases x <;> rfl

def sepN (P x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 128) x) P
def enc (w : W) : Z := (w.toNat, (sep w).toNat)
def cutsZ (zs : List Z) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun z _ ih => Nat.lor z.2 ih) zs
def isGoalZ (G M : ℕ) (zs : List Z) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z t _ => List.rec (motive := fun _ => Bool) (bor (Nat.beq z.1 G) (Nat.beq z.1 M)) (fun _ _ _ => false) t) zs
def revApp (pre t : List Z) : List Z :=
  List.rec (motive := fun _ => List Z → List Z) (fun acc => acc) (fun x _ ih acc => ih (x :: acc)) pre t
def stL (l : List Z) (k : List Z → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k []) (fun x t _ => k (x :: t)) l
def forceL (l : List Z) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun z _ ih k => st z.1 fun a => st z.2 fun b => ih (fun r => k ((a, b) :: r))) l
abbrev Z3 := Z × ℕ
def stripK (t : List Z3) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun p _ ih k => Prod.rec (motive := fun _ => Bool) (fun z _ => ih (fun r => k (z :: r))) p) t
def mkR (pre : List Z) (t : List Z3) (k : List Z → Bool) : Bool :=
  stripK t fun s => stL (revApp pre s) k
def sufFin (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c c' : ℕ) : Bool := k ((z, c) :: ts) c'
def sufStep (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c : ℕ) : Bool := st (Nat.lor z.2 c) (sufFin k z ts c)
def sufK (zs : List Z) : (List Z3 → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z3 → ℕ → Bool) → Bool) (fun k => k [] 0) (fun z _ ih k => ih (sufStep k z)) zs
def stepB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (zb : Z) (suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (zb :: pre) (Nat.lor zb.2 cp)) true (f zb pre t (Nat.lor cp suf))
def loopB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun b t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepB f t ih pre cp) b) t pre cp
def stepA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (za : Z) (_suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (za :: pre) (Nat.lor za.2 cp)) true (loopB (f za) t pre cp)
def loopA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (ws : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun a t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepA f t ih pre cp) a) ws pre cp
def tryZ (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (next extra ((w, sw) :: r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (next e ((w, sw) :: a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (next e ((w, sw) :: b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => next e ((w, sw) :: a :: b :: r)))))
def tryR (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (mkR pre t fun r => next extra ((w, sw) :: r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (mkR pre t fun r => next e ((w, sw) :: a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (mkR pre t fun r => next e ((w, sw) :: b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => mkR pre t fun r => next e ((w, sw) :: a :: b :: r)))))
def dispB (P M F extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryZ P M extra next base a b r))
    (bor (st (Nat.lor a.1 b.1) (tryZ P M extra next base a b r))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryZ P M extra next base a b r))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryZ P M extra next base a b r))))
def dispR (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryR P M extra next base a b pre t))
    (bor (st (Nat.lor a.1 b.1) (tryR P M extra next base a b pre t))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryR P M extra next base a b pre t))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryR P M extra next base a b pre t))))
def dispH (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  Bool.rec (motive := fun _ => Bool) (dispR P M F extra next a b base pre t)
    (mkR pre t fun r => dispB P M F extra next base a b r) (Nat.ble 2 extra)
def dispZ (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (r : List Z) : Bool :=
  st (cutsZ r) fun base => dispB P M F extra next base a b r
def dispHf (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  dispH P M F extra next a b base pre t
def try0d (nx : List Z → Bool) (w sw : ℕ) (r : List Z) : Bool := nx ((w, sw) :: r)
def try0e (nx : List Z → Bool) (pre : List Z) (t : List Z3) (w sw : ℕ) : Bool := mkR pre t (try0d nx w sw)
def try0c (P : ℕ) (nx : List Z → Bool) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) (try0e nx pre t w)
def disp0 (P M F : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land b.1 (Nat.sub F a.1)) (try0c P nx pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land b.1 (Nat.sub F a.1))) base) M))
        true
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 (Nat.sub F b.1)) (try0c P nx pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land a.1 (Nat.sub F b.1))) base) M)))
      true
      (Bool.rec (motive := fun _ => Bool) false (st (Nat.lor a.1 b.1) (try0c P nx pre t))
        (Nat.beq (Nat.lor (sepN P (Nat.lor a.1 b.1)) base) M)))
    true
    (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 b.1) (try0c P nx pre t))
      (Nat.beq (Nat.lor (sepN P (Nat.land a.1 b.1)) base) M))
def fastK (P M F : ℕ) (nx : List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool := loopA (disp0 P M F nx) ts [] 0
def genK (P M F extra : ℕ) (next : ℕ → List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool :=
  loopA (dispHf P M F extra next) ts [] 0
def optimizedZ (P M F G k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalZ G M zs)
    (fun _ ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra ih)) (sufK zs (fastK P M F (ih 0)))
        (Nat.beq extra 0))
      true (isGoalZ G M zs)) k
def zipK (P : ℕ) (ws : List ℕ) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => st w fun w' => st (sepN P w') fun s => ih (fun r => k ((w', s) :: r))) ws
def searchZ (n : ℕ) (inputs : List ℕ) : Bool :=
  st (Nat.pow 2 128) fun P => st (Nat.sub P 1) fun M => st (Nat.sub (Nat.pow 2 256) 1) fun F => st (Nat.mul M P) fun G =>
    zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedZ P M F G n e s)

theorem revApp_eq (pre t : List Z) : revApp pre t = pre.reverse ++ t := by
  induction pre generalizing t with
  | nil => rfl
  | cons x pre ih => show revApp pre (x :: t) = _; rw [ih]; simp

theorem stL_eq (l : List Z) (k : List Z → Bool) : stL l k = k l := by
  cases l <;> rfl

theorem forceL_eq (l : List Z) (k : List Z → Bool) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons z t ih =>
    show st z.1 (fun a => st z.2 fun b => forceL t (fun r => k ((a, b) :: r))) = _
    rw [st_eq, st_eq, ih]

def triples : List Z → List Z3
  | [] => []
  | z :: t => (z, cutsZ t) :: triples t

theorem strip_triples (t : List Z) : (triples t).map Prod.fst = t := by
  induction t with
  | nil => rfl
  | cons z t ih => simp [triples, ih]

theorem stripK_eq (t : List Z3) (k : List Z → Bool) : stripK t k = k (t.map Prod.fst) := by
  induction t generalizing k with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨z, c⟩ := p
    show stripK t (fun r => k (z :: r)) = _
    rw [ih]; rfl

theorem mkR_eq (pre : List Z) (t : List Z3) (k : List Z → Bool) :
    mkR pre t k = k (pre.reverse ++ t.map Prod.fst) := by
  unfold mkR
  rw [stripK_eq, stL_eq, revApp_eq]

theorem rec_or (x y : Bool) : Bool.rec (motive := fun _ => Bool) y true x = (x || y) := by cases x <;> rfl
theorem rec_and (x y : Bool) : Bool.rec (motive := fun _ => Bool) false y x = (x && y) := by cases x <;> rfl

theorem sufK_eq (zs : List Z) (k : List Z3 → ℕ → Bool) : sufK zs k = k (triples zs) (cutsZ zs) := by
  induction zs generalizing k with
  | nil => rfl
  | cons z t ih =>
    show sufK t (sufStep k z) = _
    rw [ih]; rfl

theorem cutsZ_append (x y : List Z) : cutsZ (x ++ y) = Nat.lor (cutsZ x) (cutsZ y) := by
  induction x with
  | nil => show cutsZ y = Nat.lor 0 (cutsZ y); simp
  | cons z t ih =>
    show Nat.lor z.2 (cutsZ (t ++ y)) = Nat.lor (Nat.lor z.2 (cutsZ t)) (cutsZ y)
    rw [ih]; exact (Nat.lor_assoc _ _ _).symm

theorem cutsZ_reverse (x : List Z) : cutsZ x.reverse = cutsZ x := by
  induction x with
  | nil => rfl
  | cons z t ih =>
    rw [List.reverse_cons, cutsZ_append, ih]
    show Nat.lor (cutsZ t) (Nat.lor z.2 0) = Nat.lor z.2 (cutsZ t)
    rw [show Nat.lor z.2 0 = z.2 from Nat.or_zero _]; exact Nat.lor_comm _ _

theorem loopB_eq (f : Z → List Z → List Z3 → ℕ → Bool) (g : Z → ℕ → List Z → Bool)
    (hf : ∀ b pre t base, f b pre t base = g b base (pre.reverse ++ t.map Prod.fst)) (t pre : List Z) :
    loopB f (triples t) pre (cutsZ pre) =
      (singles t).any (fun p => g p.1 (cutsZ (pre.reverse ++ p.2)) (pre.reverse ++ p.2)) := by
  induction t generalizing pre with
  | nil => rfl
  | cons b t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopB f (triples t) (b :: pre) (Nat.lor b.2 (cutsZ pre))) true
      (f b pre (triples t) (Nat.lor (cutsZ pre) (cutsZ t))) = _
    rw [rec_or, hf, strip_triples, show Nat.lor b.2 (cutsZ pre) = cutsZ (b :: pre) from rfl, ih,
      ← cutsZ_reverse pre, ← cutsZ_append]
    simp [singles, List.any_map, Function.comp_def]

theorem loopA_eq (f : Z → Z → List Z → List Z3 → ℕ → Bool) (g : Z → Z → ℕ → List Z → Bool)
    (hf : ∀ a b pre t base, f a b pre t base = g a b base (pre.reverse ++ t.map Prod.fst)) (ws pre : List Z) :
    loopA f (triples ws) pre (cutsZ pre) =
      (pairs ws).any (fun p => g p.1 p.2.1 (cutsZ (pre.reverse ++ p.2.2)) (pre.reverse ++ p.2.2)) := by
  induction ws generalizing pre with
  | nil => rfl
  | cons a t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopA f (triples t) (a :: pre) (Nat.lor a.2 (cutsZ pre))) true
      (loopB (f a) (triples t) pre (cutsZ pre)) = _
    rw [rec_or, loopB_eq (f a) (g a) (hf a), show Nat.lor a.2 (cutsZ pre) = cutsZ (a :: pre) from rfl, ih]
    simp [pairs, List.any_map, List.any_append, Function.comp_def]

theorem tryR_eq (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) :
    tryR P M extra next base a b pre t w = tryZ P M extra next base a b (pre.reverse ++ t.map Prod.fst) w := by
  unfold tryR tryZ
  simp only [mkR_eq]

theorem dispR_eq (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispR P M F extra next a b base pre t = dispB P M F extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispR dispB
  simp only [st_eq, tryR_eq]

theorem dispH_eq (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispH P M F extra next a b base pre t = dispB P M F extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispH
  cases Nat.ble 2 extra with
  | false => exact dispR_eq P M F extra next a b base pre t
  | true => exact mkR_eq pre t _

theorem tryZ_zero (P M : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) :
    tryZ P M 0 next base a b r w = (Nat.beq (Nat.lor (sepN P w) base) M && next 0 ((w, sepN P w) :: r)) := by
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  simp [show Nat.ble 2 0 = false from rfl]

theorem disp0_eq (P M F : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) :
    disp0 P M F (next 0) a b pre t base = dispB P M F 0 next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold disp0 dispB try0c try0e try0d
  simp only [st_eq, rec_or, rec_and, bor_eq, mkR_eq, tryZ_zero]

theorem optimizedZ_succ (P M F G k extra : ℕ) (zs : List Z) :
    optimizedZ P M F G (k + 1) extra zs =
      (isGoalZ G M zs || (pairs zs).any (fun p => dispZ P M F extra (optimizedZ P M F G k) p.1 p.2.1 p.2.2)) := by
  show Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra (optimizedZ P M F G k)))
        (sufK zs (fastK P M F (optimizedZ P M F G k 0))) (Nat.beq extra 0))
      true (isGoalZ G M zs) = _
  rw [rec_or]
  congr 1
  cases he : Nat.beq extra 0 with
  | true =>
    have e0 : extra = 0 := Nat.eq_of_beq_eq_true he
    subst e0
    show sufK zs (fastK P M F (optimizedZ P M F G k 0)) = _
    rw [sufK_eq]
    have h := loopA_eq (disp0 P M F (optimizedZ P M F G k 0))
      (fun a b base r => dispB P M F 0 (optimizedZ P M F G k) base a b r)
      (fun a b pre t base => disp0_eq P M F _ a b pre t base) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (disp0 P M F (optimizedZ P M F G k 0)) (triples zs) [] 0 = _
    rw [h]
    simp [dispZ, st_eq]
  | false =>
    show sufK zs (genK P M F extra (optimizedZ P M F G k)) = _
    rw [sufK_eq]
    have h := loopA_eq (dispHf P M F extra (optimizedZ P M F G k))
      (fun a b base r => dispB P M F extra (optimizedZ P M F G k) base a b r)
      (fun a b pre t base => dispH_eq P M F extra _ a b base pre t) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (dispHf P M F extra (optimizedZ P M F G k)) (triples zs) [] 0 = _
    rw [h]
    simp [dispZ, st_eq]

theorem singles_map {α β : Type} (g : α → β) (l : List α) :
    singles (l.map g) = (singles l).map (fun p => (g p.1, p.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [singles, ih, Function.comp_def]

theorem pairs_map {α β : Type} (g : α → β) (l : List α) :
    pairs (l.map g) = (pairs l).map (fun p => (g p.1, g p.2.1, p.2.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [pairs, ih, singles_map, Function.comp_def]

theorem sepN_enc (w : W) : sepN (2 ^ 128) w.toNat = (sep w).toNat := by
  show ((w.toNat >>> 128) ^^^ w.toNat) % 2 ^ 128 = _
  rw [Nat.xor_mod_two_pow]
  simp [sep]

theorem cutsZ_enc (ws : List W) : cutsZ (ws.map enc) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    show Nat.lor (sep w).toNat (cutsZ (t.map enc)) = _
    rw [ih]; simp [cuts]

theorem beq_full (x : BitVec 128) : Nat.beq x.toNat (2 ^ 128 - 1) = (x == -1) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem beq_word (x y : W) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem isGoalZ_enc (ws : List W) :
    isGoalZ goal.toNat (~~~goal).toNat (ws.map enc) = (ws == [goal] || ws == [~~~goal]) := by
  cases ws with
  | nil => rfl
  | cons w t =>
    cases t with
    | nil =>
      show bor (Nat.beq w.toNat goal.toNat) (Nat.beq w.toNat (~~~goal).toNat) = _
      rw [bor_eq, beq_word, beq_word]; simp
    | cons u t => simp [isGoalZ]

theorem tryZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b w : W) (r : List W) :
    tryZ (2 ^ 128) (2 ^ 128 - 1) extra nextN (cuts r).toNat (enc a) (enc b) (r.map enc) w.toNat =
      (((sep w ||| cuts r == -1) && next extra (w :: r)) ||
      ((extra != 0) && (((sep w ||| cuts r ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                         ((sep w ||| cuts r ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
      ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))) := by
  have e1 : ((w.toNat, (sep w).toNat) :: r.map enc) = (w :: r).map enc := rfl
  have e2 : ((w.toNat, (sep w).toNat) :: enc a :: r.map enc) = (w :: a :: r).map enc := rfl
  have e3 : ((w.toNat, (sep w).toNat) :: enc b :: r.map enc) = (w :: b :: r).map enc := rfl
  have e4 : ((w.toNat, (sep w).toNat) :: enc a :: enc b :: r.map enc) = (w :: a :: b :: r).map enc := rfl
  have o1 : Nat.lor (sep w).toNat (cuts r).toNat = (sep w ||| cuts r).toNat := by simp
  have o2 : Nat.lor (sep w ||| cuts r).toNat (enc a).2 = (sep w ||| cuts r ||| sep a).toNat := by simp [enc]
  have o3 : Nat.lor (sep w ||| cuts r).toNat (enc b).2 = (sep w ||| cuts r ||| sep b).toNat := by simp [enc]
  have o4 : Nat.lor (sep w ||| cuts r ||| sep a).toNat (enc b).2 = (sep w ||| cuts r ||| sep a ||| sep b).toNat := by simp [enc]
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  rw [sepN_enc, o1, o2, o3, o4, e1, e2, e3, e4, hn, hn, hn, hn, beq_full, beq_full, beq_full, beq_full]
  have hb : ∀ m : ℕ, Nat.beq (m + 1) 0 = false := fun _ => rfl
  have hl1 : Nat.ble 2 1 = false := rfl
  have hl2 : ∀ m : ℕ, Nat.ble 2 (m + 1 + 1) = true := fun m => by simp [Nat.ble_eq]
  cases extra with
  | zero => simp
  | succ m => cases m <;> simp [hb, hl1, hl2, Bool.or_assoc]

theorem dispZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b : W) (r : List W) :
    dispZ (2 ^ 128) (2 ^ 128 - 1) (2 ^ 256 - 1) extra nextN (enc a) (enc b) (r.map enc) = dispatch extra next a b r := by
  have a1 : Nat.land (enc a).1 (enc b).1 = (a &&& b).toNat := by simp [enc]
  have a2 : Nat.lor (enc a).1 (enc b).1 = (a ||| b).toNat := by simp [enc]
  have a3 : Nat.land (enc a).1 (Nat.sub (2 ^ 256 - 1) (enc b).1) = (a &&& ~~~b).toNat := by simp [enc]
  have a4 : Nat.land (enc b).1 (Nat.sub (2 ^ 256 - 1) (enc a).1) = (b &&& ~~~a).toNat := by simp [enc]
  unfold dispZ dispB
  simp only [st_eq, bor_eq]
  rw [cutsZ_enc, a1, a2, a3, a4, tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn,
    tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn]
  simp [dispatch, ops, Bool.or_assoc, BitVec.or_comm]

theorem optimizedZ_enc (k : ℕ) : ∀ (extra : ℕ) (ws : List W),
    optimizedZ (2 ^ 128) (2 ^ 128 - 1) (2 ^ 256 - 1) goal.toNat k extra (ws.map enc) = optimized k extra ws := by
  have gm : (2 ^ 128 - 1 : ℕ) = (~~~goal).toNat := by decide +kernel
  induction k with
  | zero =>
    intro extra ws
    show isGoalZ goal.toNat (2 ^ 128 - 1) (ws.map enc) = _
    rw [gm, isGoalZ_enc]; simp [optimized]
  | succ k ih =>
    intro extra ws
    rw [optimizedZ_succ, gm, isGoalZ_enc, pairs_map, List.any_map, ← gm]
    simp only [optimized]
    congr 1
    apply congrArg (fun f => List.any (pairs ws) f)
    funext p
    obtain ⟨a, b, r⟩ := p
    simpa using dispZ_enc extra _ _ ih a b r

theorem zipK_eq (P : ℕ) (ws : List ℕ) (k : List Z → Bool) :
    zipK P ws k = k (ws.map fun w => (w, sepN P w)) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w t ih =>
    show st w (fun w' => st (sepN P w') fun s => zipK P t (fun r => k ((w', s) :: r))) = _
    rw [st_eq, st_eq, ih]; rfl

theorem searchZ_enc (n : ℕ) (inputs : List W) : searchZ n (inputs.map BitVec.toNat) = search n inputs := by
  have gm : (Nat.mul (Nat.sub (Nat.pow 2 128) 1) (Nat.pow 2 128)) = goal.toNat := by decide +kernel
  have hz : ((inputs.map BitVec.toNat).map fun w => (w, sepN (2 ^ 128) w)) = inputs.map enc := by
    rw [List.map_map]; apply List.map_congr_left; intro w _
    show (w.toNat, sepN (2 ^ 128) w.toNat) = enc w
    rw [sepN_enc]; rfl
  unfold searchZ search
  simp only [st_eq]
  rw [zipK_eq, gm]
  show ((List.map (fun w => (w, sepN (2 ^ 128) w)) (List.map BitVec.toNat inputs)).sublists.any _) = _
  rw [hz, List.sublists_map, List.any_map]
  apply congrArg (fun f => List.any inputs.sublists f)
  funext s
  simp only [Function.comp, forceL_eq, List.length_map, cutsZ_enc]
  rw [show Nat.sub (Nat.pow 2 128) 1 = 2 ^ 128 - 1 from rfl, show Nat.sub (Nat.pow 2 256) 1 = 2 ^ 256 - 1 from rfl,
    show Nat.pow 2 128 = 2 ^ 128 from rfl, beq_full, optimizedZ_enc, Bool.and_assoc]

theorem search_of_fast (n : ℕ) (inputs : List W) (h : searchZ n (inputs.map BitVec.toNat) = false) :
    search n inputs = false := by
  rw [← searchZ_enc]; exact h

def cP : ℕ := Nat.pow 2 128
def cM : ℕ := Nat.sub cP 1
def cF : ℕ := Nat.sub (Nat.pow 2 256) 1
def cG : ℕ := Nat.mul cM cP

def eqL (x y : List Z) : Bool :=
  List.rec (motive := fun _ => List Z → Bool)
    (fun y => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) y)
    (fun a _ ih y => List.rec (motive := fun _ => Bool) false
      (fun b t _ => band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (ih t))) y) x y
def lookup (e : ℕ) (zs : List Z) (memo : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (band (Nat.beq m.1 e) (eqL m.2 zs)) ih) memo
def optimizedM (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalZ G M zs)
    (fun j ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra ih)) (sufK zs (fastK P M F (ih 0)))
          (Nat.beq extra 0))
        true (isGoalZ G M zs))
      false (band (Nat.beq j cut) (lookup extra zs memo))) k
def zipMemo (P : ℕ) (mw : List (ℕ × List ℕ)) : (List (ℕ × List Z) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (ℕ × List Z) → Bool) → Bool) (fun k => k [])
    (fun m _ ih k => st m.1 fun e => zipK P m.2 fun zs => ih (fun r => k ((e, zs) :: r))) mw
def anyRec (f : ℕ × List Z → Bool) (l : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (f m) ih) l
def runG (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ)) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipMemo P group fun grp =>
      anyRec (fun m => optimizedM P M F G memo cut k m.1 m.2) grp
def runS (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedM P M F G memo cut n e s)
def zl (ws : List ℕ) : List Z := ws.map fun w => (w, sepN cP w)
def Dead (k e : ℕ) (ws : List ℕ) : Prop := optimizedZ cP cM cF cG k e (zl ws) = false

theorem eqL_eq : ∀ (x y : List Z), eqL x y = true → x = y := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons b t => exact absurd (show false = true from h) (by decide)
  | cons a s ih =>
    intro y h
    cases y with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons b t =>
      have h' : band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (eqL s t)) = true := h
      rw [band_eq, band_eq] at h'
      simp only [Bool.and_eq_true] at h'
      obtain ⟨h1, h2, h3⟩ := h'
      rw [ih t h3, Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)]

theorem lookup_mem (e : ℕ) (zs : List Z) : ∀ memo : List (ℕ × List Z), lookup e zs memo = true → (e, zs) ∈ memo := by
  intro memo
  induction memo with
  | nil => intro h; exact absurd (show false = true from h) (by decide)
  | cons m t ih =>
    intro h
    have h' : bor (band (Nat.beq m.1 e) (eqL m.2 zs)) (lookup e zs t) = true := h
    rw [bor_eq, band_eq] at h'
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with ⟨h1, h2⟩ | h3
    · have hme : m = (e, zs) := Prod.ext (Nat.eq_of_beq_eq_true h1) (eqL_eq _ _ h2)
      rw [hme]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h3)

theorem optimizedM_eq (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut : ℕ)
    (hm : ∀ m ∈ memo, optimizedZ P M F G (cut + 1) m.1 m.2 = false) :
    ∀ (k e : ℕ) (zs : List Z), optimizedM P M F G memo cut k e zs = optimizedZ P M F G k e zs := by
  intro k
  induction k with
  | zero => intro e zs; rfl
  | succ j ih =>
    intro e zs
    have hfun : optimizedM P M F G memo cut j = optimizedZ P M F G j := funext fun e => funext fun zs => ih e zs
    show Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F e (optimizedM P M F G memo cut j)))
            (sufK zs (fastK P M F (optimizedM P M F G memo cut j 0))) (Nat.beq e 0))
          true (isGoalZ G M zs))
        false (band (Nat.beq j cut) (lookup e zs memo)) = optimizedZ P M F G (j + 1) e zs
    rw [hfun]
    cases hc : band (Nat.beq j cut) (lookup e zs memo) with
    | false => rfl
    | true =>
      rw [band_eq] at hc
      simp only [Bool.and_eq_true] at hc
      have hj := Nat.eq_of_beq_eq_true hc.1
      have hd := hm _ (lookup_mem e zs memo hc.2)
      subst hj
      exact hd.symm

theorem zipMemo_eq (P : ℕ) (mw : List (ℕ × List ℕ)) (k : List (ℕ × List Z) → Bool) :
    zipMemo P mw k = k (mw.map fun m => (m.1, m.2.map fun w => (w, sepN P w))) := by
  induction mw generalizing k with
  | nil => rfl
  | cons m t ih =>
    show st m.1 (fun e => zipK P m.2 fun zs => zipMemo P t (fun r => k ((e, zs) :: r))) = _
    rw [st_eq, zipK_eq, ih]; rfl

theorem anyRec_false (f : ℕ × List Z → Bool) : ∀ l : List (ℕ × List Z), anyRec f l = false → ∀ m ∈ l, f m = false := by
  intro l
  induction l with
  | nil => intro _ m hm; cases hm
  | cons a t ih =>
    intro h m hm
    have h' : bor (f a) (anyRec f t) = false := h
    rw [bor_eq] at h'
    simp only [Bool.or_eq_false_iff] at h'
    rcases List.mem_cons.mp hm with rfl | ht
    · exact h'.1
    · exact ih h'.2 m ht

theorem memo_dead (mw : List (ℕ × List ℕ)) (k : ℕ) (hm : ∀ m ∈ mw, Dead k m.1 m.2) :
    ∀ x ∈ (mw.map fun m => (m.1, m.2.map fun w => (w, sepN cP w))), optimizedZ cP cM cF cG k x.1 x.2 = false := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hm y hy

theorem dead_group (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ))
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runG mw cut k group = false) : ∀ m ∈ group, Dead k m.1 m.2 := by
  unfold runG at h
  simp only [st_eq, zipMemo_eq] at h
  intro m hmem
  have hd := anyRec_false _ _ h (m.1, m.2.map fun w => (w, sepN cP w)) (List.mem_map.mpr ⟨m, hmem, rfl⟩)
  rw [optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at hd
  exact hd

theorem searchZ_c (n : ℕ) (inputs : List ℕ) : searchZ n inputs = ((zl inputs).sublists.any fun s =>
    decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) cM && optimizedZ cP cM cF cG n (n + 1 - s.length) s)) := by
  unfold searchZ
  simp only [st_eq, zipK_eq, forceL_eq]
  rfl

theorem search_of_run (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ)
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runS mw cut n inputs = false) : searchZ n inputs = false := by
  rw [searchZ_c]
  unfold runS at h
  simp only [st_eq, zipMemo_eq, zipK_eq, forceL_eq, optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at h
  exact h

theorem all_nil {p : ℕ × List ℕ → Prop} : ∀ m ∈ ([] : List (ℕ × List ℕ)), p m := by
  intro m hm; cases hm

theorem all_append {p : ℕ × List ℕ → Prop} {l1 l2 : List (ℕ × List ℕ)} (h1 : ∀ m ∈ l1, p m) (h2 : ∀ m ∈ l2, p m) :
    ∀ m ∈ l1 ++ l2, p m := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 m h
  · exact h2 m h

def isGoalM (M : ℕ) (zs : List Z) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z t _ => List.rec (motive := fun _ => Bool) (Nat.beq z.1 M) (fun _ _ _ => false) t) zs
def mdispB (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryZ P M extra next base a b r))
      (st (Nat.lor a.1 b.1) (tryZ P M extra next base a b r))
def mdispR (P M extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryR P M extra next base a b pre t))
      (st (Nat.lor a.1 b.1) (tryR P M extra next base a b pre t))
def mdispH (P M extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  Bool.rec (motive := fun _ => Bool) (mdispR P M extra next a b base pre t)
    (mkR pre t fun r => mdispB P M extra next base a b r) (Nat.ble 2 extra)
def mdispZ (P M extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (r : List Z) : Bool :=
  st (cutsZ r) fun base => mdispB P M extra next base a b r
def mdispHf (P M extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  mdispH P M extra next a b base pre t
def mdisp0 (P M : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false (st (Nat.lor a.1 b.1) (try0c P nx pre t))
      (Nat.beq (Nat.lor (sepN P (Nat.lor a.1 b.1)) base) M))
    true
    (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 b.1) (try0c P nx pre t))
      (Nat.beq (Nat.lor (sepN P (Nat.land a.1 b.1)) base) M))
def mfastK (P M : ℕ) (nx : List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool := loopA (mdisp0 P M nx) ts [] 0
def mgenK (P M extra : ℕ) (next : ℕ → List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool :=
  loopA (mdispHf P M extra next) ts [] 0
def moptimizedZ (P M k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalM M zs)
    (fun _ ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (mgenK P M extra ih)) (sufK zs (mfastK P M (ih 0)))
        (Nat.beq extra 0))
      true (isGoalM M zs)) k
def msearchZ (n : ℕ) (inputs : List ℕ) : Bool :=
  st cP fun P => st cM fun M =>
    zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => moptimizedZ P M n e s)
def moptimizedM (P M : ℕ) (memo : List (ℕ × List Z)) (cut k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalM M zs)
    (fun j ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (sufK zs (mgenK P M extra ih)) (sufK zs (mfastK P M (ih 0)))
          (Nat.beq extra 0))
        true (isGoalM M zs))
      false (band (Nat.beq j cut) (lookup extra zs memo))) k
def mrunG (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ)) : Bool :=
  st cP fun P => st cM fun M =>
    zipMemo P mw fun memo => zipMemo P group fun grp =>
      anyRec (fun m => moptimizedM P M memo cut k m.1 m.2) grp
def mrunS (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ) : Bool :=
  st cP fun P => st cM fun M =>
    zipMemo P mw fun memo => zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => moptimizedM P M memo cut n e s)
def mDead (k e : ℕ) (ws : List ℕ) : Prop := moptimizedZ cP cM k e (zl ws) = false

theorem isGoalM_enc (ws : List W) :
    isGoalM (~~~goal).toNat (ws.map enc) = (ws == [~~~goal]) := by
  cases ws with
  | nil => rfl
  | cons w t =>
    cases t with
    | nil =>
      show Nat.beq w.toNat (~~~goal).toNat = _
      rw [beq_word]; simp
    | cons u t => simp [isGoalM]

theorem mdispR_eq (P M extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    mdispR P M extra next a b base pre t = mdispB P M extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold mdispR mdispB
  simp only [st_eq, tryR_eq]

theorem mdispH_eq (P M extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    mdispH P M extra next a b base pre t = mdispB P M extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold mdispH
  cases Nat.ble 2 extra with
  | false => exact mdispR_eq P M extra next a b base pre t
  | true => exact mkR_eq pre t _

theorem mdisp0_eq (P M : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) :
    mdisp0 P M (next 0) a b pre t base = mdispB P M 0 next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold mdisp0 mdispB try0c try0e try0d
  simp only [st_eq, rec_or, rec_and, bor_eq, mkR_eq, tryZ_zero]

theorem moptimizedZ_succ (P M k extra : ℕ) (zs : List Z) :
    moptimizedZ P M (k + 1) extra zs =
      (isGoalM M zs || (pairs zs).any (fun p => mdispZ P M extra (moptimizedZ P M k) p.1 p.2.1 p.2.2)) := by
  show Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (mgenK P M extra (moptimizedZ P M k)))
        (sufK zs (mfastK P M (moptimizedZ P M k 0))) (Nat.beq extra 0))
      true (isGoalM M zs) = _
  rw [rec_or]
  congr 1
  cases he : Nat.beq extra 0 with
  | true =>
    have e0 : extra = 0 := Nat.eq_of_beq_eq_true he
    subst e0
    show sufK zs (mfastK P M (moptimizedZ P M k 0)) = _
    rw [sufK_eq]
    have h := loopA_eq (mdisp0 P M (moptimizedZ P M k 0))
      (fun a b base r => mdispB P M 0 (moptimizedZ P M k) base a b r)
      (fun a b pre t base => mdisp0_eq P M _ a b pre t base) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (mdisp0 P M (moptimizedZ P M k 0)) (triples zs) [] 0 = _
    rw [h]
    simp [mdispZ, st_eq]
  | false =>
    show sufK zs (mgenK P M extra (moptimizedZ P M k)) = _
    rw [sufK_eq]
    have h := loopA_eq (mdispHf P M extra (moptimizedZ P M k))
      (fun a b base r => mdispB P M extra (moptimizedZ P M k) base a b r)
      (fun a b pre t base => mdispH_eq P M extra _ a b base pre t) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (mdispHf P M extra (moptimizedZ P M k)) (triples zs) [] 0 = _
    rw [h]
    simp [mdispZ, st_eq]

theorem mdispZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b : W) (r : List W) :
    mdispZ (2 ^ 128) (2 ^ 128 - 1) extra nextN (enc a) (enc b) (r.map enc) = mdispatch extra next a b r := by
  have a1 : Nat.land (enc a).1 (enc b).1 = (a &&& b).toNat := by simp [enc]
  have a2 : Nat.lor (enc a).1 (enc b).1 = (a ||| b).toNat := by simp [enc]
  unfold mdispZ mdispB
  simp only [st_eq, bor_eq]
  rw [cutsZ_enc, a1, a2, tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn]
  simp [mdispatch, mops, Bool.or_assoc, BitVec.or_comm]

theorem moptimizedZ_enc (k : ℕ) : ∀ (extra : ℕ) (ws : List W),
    moptimizedZ (2 ^ 128) (2 ^ 128 - 1) k extra (ws.map enc) = moptimized k extra ws := by
  have gm : (2 ^ 128 - 1 : ℕ) = (~~~goal).toNat := by decide +kernel
  induction k with
  | zero =>
    intro extra ws
    show isGoalM (2 ^ 128 - 1) (ws.map enc) = _
    rw [gm, isGoalM_enc]; simp [moptimized]
  | succ k ih =>
    intro extra ws
    rw [moptimizedZ_succ, gm, isGoalM_enc, pairs_map, List.any_map, ← gm]
    simp only [moptimized]
    congr 1
    apply congrArg (fun f => List.any (pairs ws) f)
    funext p
    obtain ⟨a, b, r⟩ := p
    simpa using mdispZ_enc extra _ _ ih a b r

theorem msearchZ_enc (n : ℕ) (inputs : List W) : msearchZ n (inputs.map BitVec.toNat) = msearch n inputs := by
  have hz : ((inputs.map BitVec.toNat).map fun w => (w, sepN (2 ^ 128) w)) = inputs.map enc := by
    rw [List.map_map]; apply List.map_congr_left; intro w _
    show (w.toNat, sepN (2 ^ 128) w.toNat) = enc w
    rw [sepN_enc]; rfl
  unfold msearchZ msearch
  simp only [st_eq]
  rw [zipK_eq]
  show ((List.map (fun w => (w, sepN (2 ^ 128) w)) (List.map BitVec.toNat inputs)).sublists.any _) = _
  rw [hz, List.sublists_map, List.any_map]
  apply congrArg (fun f => List.any inputs.sublists f)
  funext s
  simp only [Function.comp, forceL_eq, List.length_map, cutsZ_enc]
  rw [show cM = 2 ^ 128 - 1 from rfl, show cP = 2 ^ 128 from rfl, beq_full, moptimizedZ_enc, Bool.and_assoc]

theorem msearch_of_fast (n : ℕ) (inputs : List W) (h : msearchZ n (inputs.map BitVec.toNat) = false) :
    msearch n inputs = false := by
  rw [← msearchZ_enc]; exact h

theorem moptimizedM_eq (P M : ℕ) (memo : List (ℕ × List Z)) (cut : ℕ)
    (hm : ∀ m ∈ memo, moptimizedZ P M (cut + 1) m.1 m.2 = false) :
    ∀ (k e : ℕ) (zs : List Z), moptimizedM P M memo cut k e zs = moptimizedZ P M k e zs := by
  intro k
  induction k with
  | zero => intro e zs; rfl
  | succ j ih =>
    intro e zs
    have hfun : moptimizedM P M memo cut j = moptimizedZ P M j := funext fun e => funext fun zs => ih e zs
    show Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (sufK zs (mgenK P M e (moptimizedM P M memo cut j)))
            (sufK zs (mfastK P M (moptimizedM P M memo cut j 0))) (Nat.beq e 0))
          true (isGoalM M zs))
        false (band (Nat.beq j cut) (lookup e zs memo)) = moptimizedZ P M (j + 1) e zs
    rw [hfun]
    cases hc : band (Nat.beq j cut) (lookup e zs memo) with
    | false => rfl
    | true =>
      rw [band_eq] at hc
      simp only [Bool.and_eq_true] at hc
      have hj := Nat.eq_of_beq_eq_true hc.1
      have hd := hm _ (lookup_mem e zs memo hc.2)
      subst hj
      exact hd.symm

theorem mmemo_dead (mw : List (ℕ × List ℕ)) (k : ℕ) (hm : ∀ m ∈ mw, mDead k m.1 m.2) :
    ∀ x ∈ (mw.map fun m => (m.1, m.2.map fun w => (w, sepN cP w))), moptimizedZ cP cM k x.1 x.2 = false := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hm y hy

theorem mdead_group (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ))
    (hm : ∀ m ∈ mw, mDead (cut + 1) m.1 m.2) (h : mrunG mw cut k group = false) : ∀ m ∈ group, mDead k m.1 m.2 := by
  unfold mrunG at h
  simp only [st_eq, zipMemo_eq] at h
  intro m hmem
  have hd := anyRec_false _ _ h (m.1, m.2.map fun w => (w, sepN cP w)) (List.mem_map.mpr ⟨m, hmem, rfl⟩)
  rw [moptimizedM_eq _ _ _ _ (mmemo_dead mw (cut + 1) hm)] at hd
  exact hd

theorem msearchZ_c (n : ℕ) (inputs : List ℕ) : msearchZ n inputs = ((zl inputs).sublists.any fun s =>
    decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) cM && moptimizedZ cP cM n (n + 1 - s.length) s)) := by
  unfold msearchZ
  simp only [st_eq, zipK_eq, forceL_eq]
  rfl

theorem msearch_of_run (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ)
    (hm : ∀ m ∈ mw, mDead (cut + 1) m.1 m.2) (h : mrunS mw cut n inputs = false) : msearchZ n inputs = false := by
  rw [msearchZ_c]
  unfold mrunS at h
  simp only [st_eq, zipMemo_eq, zipK_eq, forceL_eq, moptimizedM_eq _ _ _ _ (mmemo_dead mw (cut + 1) hm)] at h
  exact h

def tbl : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xfffffffefffffefe) 64) 0xfffefffefffefffe) 64) 0xfffefffcaaaa0000

def target (x : Fin 8 → Bool) : Bool :=
  Nat.testBit tbl (∑ i : Fin 8, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 8)
    (nd : inputs.Nodup) (reject : search 9 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    9 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 8) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 9 inputs nd (lift low run)))

def rows : List W := [(0x1d6400041100434c#64 ++ 0x59f12640112c004c#64 ++ 0x9de400161108434c#64 ++ 0xd9f3a640932c9c5c#64 : BitVec 256), (0xba1cc6000d0a1166#64 ++ 0x50940481651880bd#64 ++ 0xba1de6084d1a1976#64 ++ 0x50940683651880bd#64 : BitVec 256), (0x06f2db8414aa05a4#64 ++ 0x90b104056104c188#64 ++ 0x06f2db8594aa25a5#64 ++ 0x92b10c756104c188#64 : BitVec 256), (0x68da5e909126d940#64 ++ 0x2993100c205480df#64 ++ 0x69da5e909366d940#64 ++ 0x2993110c285582df#64 : BitVec 256), (0xa08b0a316e4d34a0#64 ++ 0x8004102fa202c8b0#64 ++ 0xb8eb0a316e4db5a4#64 ++ 0x844c102fa222c8f0#64 : BitVec 256), (0x0100002a40502209#64 ++ 0x0008837202a32200#64 ++ 0x430646aa5dd07209#64 ++ 0x0038977206e36200#64 : BitVec 256), (0x0001002342410010#64 ++ 0x0000483088002600#64 ++ 0x0019186742450652#64 ++ 0x61854831d9902782#64 : BitVec 256), (0x4000204880008801#64 ++ 0x260a800000811000#64 ++ 0x6400a168a02388a9#64 ++ 0x3e0ae08c208f302d#64 : BitVec 256)]

def witness : Circuit := ⟨[⟨.or, [0, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 14]⟩], 18⟩

def x0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1d6400041100434c) 64) 0x59f12640112c004c) 64) 0x9de400161108434c) 64) 0xd9f3a640932c9c5c
def x1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xba1cc6000d0a1166) 64) 0x50940481651880bd) 64) 0xba1de6084d1a1976) 64) 0x50940683651880bd
def x2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6f2db8414aa05a4) 64) 0x90b104056104c188) 64) 0x6f2db8594aa25a5) 64) 0x92b10c756104c188
def x3 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x68da5e909126d940) 64) 0x2993100c205480df) 64) 0x69da5e909366d940) 64) 0x2993110c285582df
def x4 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa08b0a316e4d34a0) 64) 0x8004102fa202c8b0) 64) 0xb8eb0a316e4db5a4) 64) 0x844c102fa222c8f0
def x5 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x100002a40502209) 64) 0x8837202a32200) 64) 0x430646aa5dd07209) 64) 0x38977206e36200
def x6 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1002342410010) 64) 0x483088002600) 64) 0x19186742450652) 64) 0x61854831d9902782
def x7 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4000204880008801) 64) 0x260a800000811000) 64) 0x6400a168a02388a9) 64) 0x3e0ae08c208f302d
def x8 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbefedf841daa15e6) 64) 0xd0b50485651cc1bd) 64) 0xbeffff8dddba3df7) 64) 0xd2b50ef7651cc1bd
def x9 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x101002b42512219) 64) 0x8cb728aa32600) 64) 0x431f5eef5fd5765b) 64) 0x61bddf73dff36782
def x10 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa08b0a336e4d34b0) 64) 0x8004583faa02eeb0) 64) 0xb8fb1a776e4db7f6) 64) 0xe5cd583ffbb2eff2
def x11 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfadede909d2ed966) 64) 0x7997148d655c80ff) 64) 0xfbdffe98df7ed976) 64) 0x7997178f6d5d82ff
def x12 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6efadf9495aedde4) 64) 0xb9b3140d6154c1df) 64) 0x6ffadf9597eefde5) 64) 0xbbb31d7d6955c3df
def x13 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x6000010000) 64) 0x2000400000802000
def x14 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x400000000000008) 64) 0x1802a000000c100c
def x15 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x98e0001000080104) 64) 0x8040000082208850
def x16 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x600000240) 64) 0x4181000091000400
def x17 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x2000a00800020820) 64) 0x100000802008002d
def x18 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x4008100802200a1) 64) 0x1200000420040008
def x19 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x20000020200180a0) 64) 0x408000c20020020
def x20 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa08a0a102c0c34a0) 64) 0x8004100f2202c8b0) 64) 0xb8e202102c08b1a4) 64) 0x8448100e2222c870

def rowsN : List ℕ := [x0, x1, x2, x3, x4, x5, x6, x7]

theorem rows_nat : rows.map BitVec.toNat = rowsN := by
  decide +kernel

def g1 : List (ℕ × List ℕ) := [(2, [x8, x0, x3, x4, x5, x6, x7]), (1, [x9, x6, x0, x1, x2, x3, x4, x7]), (1, [x8, x1, x0, x3, x4, x5, x6, x7]), (1, [x8, x2, x0, x3, x4, x5, x6, x7]), (1, [x10, x6, x0, x1, x2, x3, x5, x7]), (1, [x11, x1, x0, x2, x4, x5, x6, x7]), (1, [x12, x2, x0, x1, x4, x5, x6, x7]), (0, [x13, x6, x7, x0, x1, x2, x3, x4, x5]), (0, [x14, x0, x7, x1, x2, x3, x4, x5, x6]), (0, [x15, x0, x4, x1, x2, x3, x5, x6, x7]), (0, [x16, x0, x6, x1, x2, x3, x4, x5, x7]), (0, [x17, x1, x7, x0, x2, x3, x4, x5, x6]), (0, [x18, x2, x7, x0, x1, x3, x4, x5, x6]), (0, [x19, x4, x7, x0, x1, x2, x3, x5, x6]), (1, [x20, x6, x0, x1, x2, x3, x5, x7])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1 : ∀ m ∈ g1, Dead 8 m.1 m.2 :=
  dead_group [] 0 8 g1 all_nil (by decide +kernel)

def g2 : List (ℕ × List ℕ) := [(2, [x0, x1, x2, x3, x4, x5, x6, x7])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2 : ∀ m ∈ g2, Dead 9 m.1 m.2 :=
  dead_group g1 7 9 g2 d1 (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rejectN : searchZ 9 rowsN = false :=
  search_of_run g2 8 9 rowsN d2 (by decide +kernel)

theorem reject : search 9 rows = false :=
  search_of_fast 9 rows (by rw [rows_nat]; exact rejectN)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 8 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel


def mx0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x5d64204c9100cb4d) 64) 0x7ffba64011ad104c) 64) 0xfde4a17eb12bcbed) 64) 0xfffbe6ccb3afbc7d
def mx1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1d6400041100434c) 64) 0x59f12640112c004c) 64) 0x9de400161108434c) 64) 0xd9f3a640932c9c5c
def mx2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4000204880008801) 64) 0x260a800000811000) 64) 0x6400a168a02388a9) 64) 0x3e0ae08c208f302d
def mx3 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xba1cc6000d0a1166) 64) 0x50940481651880bd) 64) 0xba1de6084d1a1976) 64) 0x50940683651880bd
def mx4 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6f2db8414aa05a4) 64) 0x90b104056104c188) 64) 0x6f2db8594aa25a5) 64) 0x92b10c756104c188
def mx5 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x68da5e909126d940) 64) 0x2993100c205480df) 64) 0x69da5e909366d940) 64) 0x2993110c285582df
def mx6 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa08b0a316e4d34a0) 64) 0x8004102fa202c8b0) 64) 0xb8eb0a316e4db5a4) 64) 0x844c102fa222c8f0
def mx7 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x100002a40502209) 64) 0x8837202a32200) 64) 0x430646aa5dd07209) 64) 0x38977206e36200
def mx8 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1002342410010) 64) 0x483088002600) 64) 0x19186742450652) 64) 0x61854831d9902782
def mx9 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x4102468011405000) 64) 0x10110000410200
def mx10 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x600000240) 64) 0x4181000091000400
def mx11 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x18180002440040) 64) 0x2181000008100282
def mx12 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x20000020200180a0) 64) 0x408000c20020020
def mx13 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x2000a00800020820) 64) 0x100000802008002d
def mx14 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x4008100802200a1) 64) 0x1200000420040008
def mx15 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4001206bc2418811) 64) 0x260ac83088813600) 64) 0x6419b96fe2678efb) 64) 0x7f8fe8bdf99f37af
def mx16 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x19000040000052) 64) 0x4084000141100080
def mx17 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x10180500000400) 64) 0x81083141000180
def mx18 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1d6500275341435c) 64) 0x59f16e70992c264c) 64) 0x9dfd1877534d475e) 64) 0xf9f7ee71dbbcbfde
def mx19 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x20446084d101000) 64) 0x10060204000000
def mx20 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x202428014802001) 64) 0x30047000004000
def mx21 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbdef0a357f4d77ec) 64) 0xd9f5366fb32ec8fc) 64) 0xbdef0a377f4df7ec) 64) 0xddffb66fb32edcfc
def mx22 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xba1dc6234f4b1176) 64) 0x50944cb1ed18a6bd) 64) 0xba1dfe6f4f5f1f76) 64) 0x71954eb3fd98a7bf
def mx23 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6f3dba756eb05b4) 64) 0x90b14c35e904e788) 64) 0x6fbdbe7d6ef27f7) 64) 0xf3b54c75f994e78a
def mx24 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2240400000) 64) 0x3000002200) 64) 0x2240400200) 64) 0x3000802200
def mx25 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe08b2a79ee4dbca1) 64) 0xa60e902fa283d8b0) 64) 0xfcebab79ee6fbdad) 64) 0xbe4ef0afa2aff8fd
def mx26 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2040402000) 64) 0x2202020000) 64) 0x202204c403000) 64) 0x8102202224000
def mx27 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfadede909d2ed966) 64) 0x7997148d655c80ff) 64) 0xfbdffe98df7ed976) 64) 0x7997178f6d5d82ff
def mx28 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6efadf9495aedde4) 64) 0xb9b3140d6154c1df) 64) 0x6ffadf9597eefde5) 64) 0xbbb31d7d6955c3df
def mx29 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1002142410000) 64) 0x2080000000) 64) 0x9082142450400) 64) 0x4002180000080
def mx30 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x68db5eb3d367d950) 64) 0x2993583ca854a6df) 64) 0x69db5ef7d367df52) 64) 0x6997593df9d5a7df
def mx31 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4100206ac050aa09) 64) 0x260a837202a33200) 64) 0x6706e7eafdf3faa9) 64) 0x3e3af7fe26ef722d
def mx32 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa18b0a3b6e5d36a9) 64) 0x800c937fa2a3eab0) 64) 0xfbef4ebb7fddf7ad) 64) 0x847c977fa6e3eaf0
def mx33 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x840000011004140) 64) 0x99100000004004c) 64) 0x9c0001011004140) 64) 0x99300000004805c
def mx34 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x68da7ed89126d941) 64) 0x2f9b900c20d590df) 64) 0x6ddafff8b367d9e9) 64) 0x3f9bf18c28dfb2ff
def mx35 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbf7cc6041d0a536e) 64) 0x59f526c1753c80fd) 64) 0xbffde61e5d1a5b7e) 64) 0xd9f7a6c3f73c9cfd
def mx36 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ff6db8415aa47ec) 64) 0xd9f12645712cc1cc) 64) 0x9ff6db9795aa67ed) 64) 0xdbf3ae75f32cdddc
def mx37 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x208a0a1000041000) 64) 0x100c20008090) 64) 0x28ca0a1002449100) 64) 0x100c200080d0
def mx38 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7dfe5e949126db4c) 64) 0x79f3364c317c80df) 64) 0xfdfe5e96936edb4c) 64) 0xf9f3b74cbb7d9edf
def mx39 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4000000080008800) 64) 0x2002000000000000) 64) 0x6000000080228800) 64) 0x2802000c2005000d
def mx40 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1804000001000144) 64) 0x509004000108000c) 64) 0x9804000001080144) 64) 0x509006000108801c
def mx41 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x460000410000104) 64) 0x10b1040001040008) 64) 0x4e0000410080104) 64) 0x90b1044001048008
def mx42 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa00802000c081020) 64) 0x40001200080b0) 64) 0xb80902004c081124) 64) 0x40003200080b0
def mx43 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x820a00040804a0) 64) 0x800000052000c080) 64) 0xe20a01040825a4) 64) 0x800000252000c080
def mx44 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xba9fce316f4f35e6) 64) 0xd09414afe71ac8bd) 64) 0xbaffee396f5fbdf6) 64) 0xd4dc16afe73ac8fd
def mx45 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa6fbdbb57eef35a4) 64) 0x90b5142fe306c9b8) 64) 0xbefbdbb5feefb5a5) 64) 0x96fd1c7fe326c9f8
def mx46 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1d64002e5150634d) 64) 0x59f9a77213af224c) 64) 0xdfe646be5dd8734d) 64) 0xd9fbb77297effe5c
def mx47 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2818460001021140) 64) 0x9000002010809d) 64) 0x2818460001021940) 64) 0x9000002010809d
def mx48 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xd25a8010220100) 64) 0x91000420048088) 64) 0xd25a8090220100) 64) 0x91000420048088
def mx49 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfa1ce6488d0a9967) 64) 0x769e8481659990bd) 64) 0xfe1de768ed3b99ff) 64) 0x7e9ee68f659fb0bd
def mx50 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x46f2fbcc94aa8da5) 64) 0xb6bb84056185d188) 64) 0x66f2fbedb4abadad) 64) 0xbebbecfd618ff1ad
def mx51 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x800000001) 64) 0x8800000810000) 64) 0x4000002800000009) 64) 0x8800000832000
def mx52 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe8db5eb1ff6ffde0) 64) 0xa997102fa256c8ff) 64) 0xf9fb5eb1ff6ffde4) 64) 0xaddf112faa77caff
def mx53 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x69da5ebad176fb49) 64) 0x299b937e22f7a2df) 64) 0x6bde5ebadff6fb49) 64) 0x29bb977e2ef7e2df
def mx54 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x101002b42512219) 64) 0x8cb728aa32600) 64) 0x431f5eef5fd5765b) 64) 0x61bddf73dff36782
def mx55 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbefedf841daa15e6) 64) 0xd0b50485651cc1bd) 64) 0xbeffff8dddba3df7) 64) 0xd2b50ef7651cc1bd
def mx56 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfefedf949daedde6) 64) 0xf9b7148d655cc1ff) 64) 0xffffff9ddffefdf7) 64) 0xfbb71fff6d5dc3ff
def mx57 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa08b0a336e4d34b0) 64) 0x8004583faa02eeb0) 64) 0xb8fb1a776e4db7f6) 64) 0xe5cd583ffbb2eff2
def mx58 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x2400a108802208a1) 64) 0x12000084200c002d
def mx59 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x98e0001000080104) 64) 0x8040000082208850
def mx60 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x400000000000008) 64) 0x1802a000000c100c
def mx61 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbeffdfa75feb15f6) 64) 0xd0b54cb5ed1ce7bd) 64) 0xbeffffefdfff3ff7) 64) 0xf3b54ef7fd9ce7bf
def mx62 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x6000010000) 64) 0x2000400000802000
def mx63 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x19180540000452) 64) 0x4085083141100180
def mx64 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x20646885d903001) 64) 0x30067204004000
def mx65 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbffedf841daa57ee) 64) 0xd9f526c5753cc1fd) 64) 0xbfffff9fddba7fff) 64) 0xdbf7aef7f73cddfd
def mx66 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbeffdfb57fef35e6) 64) 0xd0b514afe71ec9bd) 64) 0xbeffffbdffffbdf7) 64) 0xd6fd1effe73ec9fd
def mx67 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfefeffcc9daa9de7) 64) 0xf6bf8485659dd1bd) 64) 0xfeffffedfdbbbdff) 64) 0xfebfeeff659ff1bd
def mx68 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbffedfae5dfa37ef) 64) 0xd0bd87f767bfe3bd) 64) 0xffffffafddfa7fff) 64) 0xd2bd9ff767ffe3bd
def mx69 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x411a5e8013445040) 64) 0x2191110008510282
def mx70 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4101206bc251aa19) 64) 0x260acb728aa33600) 64) 0x671fffeffff7fefb) 64) 0x7fbfffffffff77af
def mx71 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x21d46084d101052) 64) 0x4094060345100080
def mx72 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x98e0001600080344) 64) 0xc1c1000093208c50
def mx73 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0) 64) 0x0) 64) 0x20000060200180a0) 64) 0x2408400c20822020

def mg1 : List (ℕ × List ℕ) := [(1, [mx0, mx1, mx2, mx3, mx4, mx5, mx6, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md1 : ∀ m ∈ mg1, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg1 all_nil (by decide +kernel)

def mg2 : List (ℕ × List ℕ) := [(1, [mx9, mx5, mx7, mx1, mx3, mx4, mx6, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md2 : ∀ m ∈ mg2, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg2 all_nil (by decide +kernel)

def mg3 : List (ℕ × List ℕ) := [(1, [mx10, mx1, mx8, mx3, mx4, mx5, mx6, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md3 : ∀ m ∈ mg3, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg3 all_nil (by decide +kernel)

def mg4 : List (ℕ × List ℕ) := [(1, [mx11, mx5, mx8, mx1, mx3, mx4, mx6, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md4 : ∀ m ∈ mg4, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg4 all_nil (by decide +kernel)

def mg5 : List (ℕ × List ℕ) := [(1, [mx12, mx6, mx2, mx1, mx3, mx4, mx5, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md5 : ∀ m ∈ mg5, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg5 all_nil (by decide +kernel)

def mg6 : List (ℕ × List ℕ) := [(1, [mx13, mx3, mx2, mx1, mx4, mx5, mx6, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md6 : ∀ m ∈ mg6, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg6 all_nil (by decide +kernel)

def mg7 : List (ℕ × List ℕ) := [(1, [mx14, mx4, mx2, mx1, mx3, mx5, mx6, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md7 : ∀ m ∈ mg7, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg7 all_nil (by decide +kernel)

def mg8 : List (ℕ × List ℕ) := [(1, [mx15, mx8, mx2, mx1, mx3, mx4, mx5, mx6, mx7])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md8 : ∀ m ∈ mg8, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg8 all_nil (by decide +kernel)

def mg9 : List (ℕ × List ℕ) := [(1, [mx16, mx3, mx8, mx1, mx4, mx5, mx6, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md9 : ∀ m ∈ mg9, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg9 all_nil (by decide +kernel)

def mg10 : List (ℕ × List ℕ) := [(1, [mx17, mx4, mx8, mx1, mx3, mx5, mx6, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md10 : ∀ m ∈ mg10, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg10 all_nil (by decide +kernel)

def mg11 : List (ℕ × List ℕ) := [(1, [mx18, mx1, mx8, mx3, mx4, mx5, mx6, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md11 : ∀ m ∈ mg11, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg11 all_nil (by decide +kernel)

def mg12 : List (ℕ × List ℕ) := [(1, [mx19, mx3, mx7, mx1, mx4, mx5, mx6, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md12 : ∀ m ∈ mg12, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg12 all_nil (by decide +kernel)

def mg13 : List (ℕ × List ℕ) := [(1, [mx20, mx4, mx7, mx1, mx3, mx5, mx6, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md13 : ∀ m ∈ mg13, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg13 all_nil (by decide +kernel)

def mg14 : List (ℕ × List ℕ) := [(1, [mx21, mx1, mx6, mx3, mx4, mx5, mx7, mx8, mx2]), (1, [mx22, mx3, mx8, mx1, mx4, mx5, mx6, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md14 : ∀ m ∈ mg14, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg14 all_nil (by decide +kernel)

def mg15 : List (ℕ × List ℕ) := [(1, [mx23, mx4, mx8, mx1, mx3, mx5, mx6, mx7, mx2]), (1, [mx24, mx7, mx8, mx1, mx3, mx4, mx5, mx6, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md15 : ∀ m ∈ mg15, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg15 all_nil (by decide +kernel)

def mg16 : List (ℕ × List ℕ) := [(1, [mx25, mx6, mx2, mx1, mx3, mx4, mx5, mx7, mx8]), (1, [mx26, mx6, mx7, mx1, mx3, mx4, mx5, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md16 : ∀ m ∈ mg16, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg16 all_nil (by decide +kernel)

def mg17 : List (ℕ × List ℕ) := [(1, [mx27, mx3, mx5, mx1, mx4, mx6, mx7, mx8, mx2]), (1, [mx28, mx4, mx5, mx1, mx3, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md17 : ∀ m ∈ mg17, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg17 all_nil (by decide +kernel)

def mg18 : List (ℕ × List ℕ) := [(1, [mx29, mx6, mx8, mx1, mx3, mx4, mx5, mx7, mx2]), (1, [mx30, mx5, mx8, mx1, mx3, mx4, mx6, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md18 : ∀ m ∈ mg18, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg18 all_nil (by decide +kernel)

def mg19 : List (ℕ × List ℕ) := [(1, [mx31, mx7, mx2, mx1, mx3, mx4, mx5, mx6, mx8]), (1, [mx32, mx6, mx7, mx1, mx3, mx4, mx5, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md19 : ∀ m ∈ mg19, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg19 all_nil (by decide +kernel)

def mg20 : List (ℕ × List ℕ) := [(1, [mx33, mx1, mx5, mx3, mx4, mx6, mx7, mx8, mx2]), (1, [mx34, mx5, mx2, mx1, mx3, mx4, mx6, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md20 : ∀ m ∈ mg20, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg20 all_nil (by decide +kernel)

def mg21 : List (ℕ × List ℕ) := [(1, [mx35, mx1, mx3, mx4, mx5, mx6, mx7, mx8, mx2]), (1, [mx36, mx1, mx4, mx3, mx5, mx6, mx7, mx8, mx2]), (1, [mx37, mx5, mx6, mx1, mx3, mx4, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md21 : ∀ m ∈ mg21, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg21 all_nil (by decide +kernel)

def mg22 : List (ℕ × List ℕ) := [(1, [mx38, mx1, mx5, mx3, mx4, mx6, mx7, mx8, mx2]), (1, [mx39, mx5, mx2, mx1, mx3, mx4, mx6, mx7, mx8]), (1, [mx40, mx1, mx3, mx4, mx5, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md22 : ∀ m ∈ mg22, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg22 all_nil (by decide +kernel)

def mg23 : List (ℕ × List ℕ) := [(1, [mx41, mx1, mx4, mx3, mx5, mx6, mx7, mx8, mx2]), (1, [mx42, mx3, mx6, mx1, mx4, mx5, mx7, mx8, mx2]), (1, [mx43, mx4, mx6, mx1, mx3, mx5, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md23 : ∀ m ∈ mg23, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg23 all_nil (by decide +kernel)

def mg24 : List (ℕ × List ℕ) := [(1, [mx44, mx3, mx6, mx1, mx4, mx5, mx7, mx8, mx2]), (1, [mx45, mx4, mx6, mx1, mx3, mx5, mx7, mx8, mx2]), (1, [mx46, mx1, mx7, mx3, mx4, mx5, mx6, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md24 : ∀ m ∈ mg24, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg24 all_nil (by decide +kernel)

def mg25 : List (ℕ × List ℕ) := [(1, [mx47, mx3, mx5, mx1, mx4, mx6, mx7, mx8, mx2]), (1, [mx48, mx4, mx5, mx1, mx3, mx6, mx7, mx8, mx2]), (1, [mx49, mx3, mx2, mx1, mx4, mx5, mx6, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md25 : ∀ m ∈ mg25, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg25 all_nil (by decide +kernel)

def mg26 : List (ℕ × List ℕ) := [(1, [mx50, mx4, mx2, mx1, mx3, mx5, mx6, mx7, mx8]), (1, [mx51, mx7, mx2, mx1, mx3, mx4, mx5, mx6, mx8]), (1, [mx52, mx5, mx6, mx1, mx3, mx4, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md26 : ∀ m ∈ mg26, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg26 all_nil (by decide +kernel)

def mg27 : List (ℕ × List ℕ) := [(1, [mx53, mx5, mx7, mx1, mx3, mx4, mx6, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md27 : ∀ m ∈ mg27, mDead 9 m.1 m.2 :=
  mdead_group [] 0 9 mg27 all_nil (by decide +kernel)

def mg28 : List (ℕ × List ℕ) := [(2, [mx54, mx8, mx55, mx1, mx5, mx6, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md28 : ∀ m ∈ mg28, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg28 all_nil (by decide +kernel)

def mg29 : List (ℕ × List ℕ) := [(2, [mx56, mx55, mx1, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md29 : ∀ m ∈ mg29, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg29 all_nil (by decide +kernel)

def mg30 : List (ℕ × List ℕ) := [(2, [mx57, mx8, mx55, mx1, mx5, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md30 : ∀ m ∈ mg30, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg30 all_nil (by decide +kernel)

def mg31 : List (ℕ × List ℕ) := [(1, [mx58, mx55, mx2, mx1, mx5, mx6, mx7, mx8]), (1, [mx54, mx7, mx8, mx55, mx1, mx5, mx6, mx2]), (1, [mx59, mx1, mx6, mx55, mx5, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md31 : ∀ m ∈ mg31, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg31 all_nil (by decide +kernel)

def mg32 : List (ℕ × List ℕ) := [(1, [mx57, mx6, mx8, mx55, mx1, mx5, mx7, mx2]), (1, [mx60, mx1, mx2, mx55, mx5, mx6, mx7, mx8]), (1, [mx61, mx55, mx8, mx1, mx5, mx6, mx7, mx2]), (1, [mx56, mx55, mx5, mx1, mx6, mx7, mx8, mx2]), (1, [mx0, mx1, mx2, mx55, mx5, mx6, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md32 : ∀ m ∈ mg32, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg32 all_nil (by decide +kernel)

def mg33 : List (ℕ × List ℕ) := [(1, [mx62, mx8, mx2, mx55, mx1, mx5, mx6, mx7]), (1, [mx9, mx5, mx7, mx55, mx1, mx6, mx8, mx2]), (1, [mx11, mx5, mx8, mx55, mx1, mx6, mx7, mx2]), (1, [mx10, mx1, mx8, mx55, mx5, mx6, mx7, mx2]), (1, [mx12, mx6, mx2, mx55, mx1, mx5, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md33 : ∀ m ∈ mg33, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg33 all_nil (by decide +kernel)

def mg34 : List (ℕ × List ℕ) := [(1, [mx63, mx55, mx8, mx1, mx5, mx6, mx7, mx2]), (1, [mx64, mx55, mx7, mx1, mx5, mx6, mx8, mx2]), (1, [mx65, mx55, mx1, mx5, mx6, mx7, mx8, mx2]), (1, [mx15, mx8, mx2, mx55, mx1, mx5, mx6, mx7]), (1, [mx66, mx55, mx6, mx1, mx5, mx7, mx8, mx2]), (1, [mx18, mx1, mx8, mx55, mx5, mx6, mx7, mx2]), (1, [mx67, mx55, mx2, mx1, mx5, mx6, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md34 : ∀ m ∈ mg34, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg34 all_nil (by decide +kernel)

def mg35 : List (ℕ × List ℕ) := [(1, [mx21, mx1, mx6, mx55, mx5, mx7, mx8, mx2]), (1, [mx25, mx6, mx2, mx55, mx1, mx5, mx7, mx8]), (1, [mx68, mx55, mx7, mx1, mx5, mx6, mx8, mx2]), (1, [mx26, mx6, mx7, mx55, mx1, mx5, mx8, mx2]), (1, [mx24, mx7, mx8, mx55, mx1, mx5, mx6, mx2]), (1, [mx30, mx5, mx8, mx55, mx1, mx6, mx7, mx2]), (1, [mx31, mx7, mx2, mx55, mx1, mx5, mx6, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md35 : ∀ m ∈ mg35, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg35 all_nil (by decide +kernel)

def mg36 : List (ℕ × List ℕ) := [(3, [mx55, mx1, mx5, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md36 : ∀ m ∈ mg36, mDead 9 m.1 m.2 :=
  mdead_group (mg28 ++ (mg29 ++ (mg30 ++ (mg31 ++ (mg32 ++ (mg33 ++ (mg34 ++ mg35))))))) 7 9 mg36 (all_append md28 (all_append md29 (all_append md30 (all_append md31 (all_append md32 (all_append md33 (all_append md34 md35))))))) (by decide +kernel)

def mg37 : List (ℕ × List ℕ) := [(2, [mx55, mx54, mx8, mx1, mx5, mx6, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md37 : ∀ m ∈ mg37, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg37 all_nil (by decide +kernel)

def mg38 : List (ℕ × List ℕ) := [(2, [mx57, mx54, mx1, mx3, mx4, mx5, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md38 : ∀ m ∈ mg38, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg38 all_nil (by decide +kernel)

def mg39 : List (ℕ × List ℕ) := [(1, [mx69, mx54, mx8, mx1, mx3, mx4, mx6, mx2]), (1, [mx55, mx3, mx54, mx8, mx1, mx5, mx6, mx2]), (1, [mx55, mx4, mx54, mx8, mx1, mx5, mx6, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md39 : ∀ m ∈ mg39, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg39 all_nil (by decide +kernel)

def mg40 : List (ℕ × List ℕ) := [(1, [mx57, mx8, mx54, mx1, mx3, mx4, mx5, mx2]), (1, [mx57, mx6, mx54, mx1, mx3, mx4, mx5, mx2]), (1, [mx27, mx3, mx54, mx8, mx1, mx4, mx6, mx2]), (1, [mx28, mx4, mx54, mx8, mx1, mx3, mx6, mx2]), (0, [mx55, mx3, mx4, mx54, mx8, mx1, mx5, mx6, mx2]), (0, [mx70, mx54, mx2, mx8, mx1, mx3, mx4, mx5, mx6]), (0, [mx69, mx54, mx5, mx8, mx1, mx3, mx4, mx6, mx2]), (0, [mx60, mx1, mx2, mx54, mx8, mx3, mx4, mx5, mx6]), (1, [mx8, mx54, mx1, mx3, mx4, mx5, mx6, mx2]), (1, [mx54, mx8, mx1, mx3, mx4, mx5, mx6, mx2]), (0, [mx13, mx3, mx2, mx54, mx8, mx1, mx4, mx5, mx6])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md40 : ∀ m ∈ mg40, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg40 all_nil (by decide +kernel)

def mg41 : List (ℕ × List ℕ) := [(0, [mx14, mx4, mx2, mx54, mx8, mx1, mx3, mx5, mx6]), (0, [mx54, mx54, mx8, mx1, mx3, mx4, mx5, mx6, mx2]), (0, [mx10, mx8, mx1, mx54, mx3, mx4, mx5, mx6, mx2]), (0, [mx11, mx8, mx5, mx54, mx1, mx3, mx4, mx6, mx2]), (0, [mx62, mx8, mx2, mx54, mx1, mx3, mx4, mx5, mx6]), (1, [mx22, mx3, mx54, mx1, mx4, mx5, mx6, mx2]), (1, [mx23, mx4, mx54, mx1, mx3, mx5, mx6, mx2]), (0, [mx71, mx54, mx3, mx8, mx1, mx4, mx5, mx6, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md41 : ∀ m ∈ mg41, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg41 all_nil (by decide +kernel)

def mg42 : List (ℕ × List ℕ) := [(2, [mx54, mx8, mx1, mx3, mx4, mx5, mx6, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md42 : ∀ m ∈ mg42, mDead 9 m.1 m.2 :=
  mdead_group (mg37 ++ (mg38 ++ (mg39 ++ (mg40 ++ mg41)))) 7 9 mg42 (all_append md37 (all_append md38 (all_append md39 (all_append md40 md41)))) (by decide +kernel)

def mg43 : List (ℕ × List ℕ) := [(2, [mx55, mx57, mx8, mx1, mx5, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md43 : ∀ m ∈ mg43, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg43 all_nil (by decide +kernel)

def mg44 : List (ℕ × List ℕ) := [(2, [mx54, mx57, mx1, mx3, mx4, mx5, mx2]), (1, [mx54, mx8, mx57, mx1, mx3, mx4, mx5, mx2]), (1, [mx55, mx3, mx57, mx8, mx1, mx5, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md44 : ∀ m ∈ mg44, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg44 all_nil (by decide +kernel)

def mg45 : List (ℕ × List ℕ) := [(1, [mx55, mx4, mx57, mx8, mx1, mx5, mx7, mx2]), (1, [mx54, mx7, mx57, mx1, mx3, mx4, mx5, mx2]), (0, [mx72, mx57, mx1, mx8, mx3, mx4, mx5, mx7, mx2]), (0, [mx73, mx57, mx2, mx8, mx1, mx3, mx4, mx5, mx7]), (1, [mx27, mx3, mx57, mx8, mx1, mx4, mx7, mx2]), (1, [mx28, mx4, mx57, mx8, mx1, mx3, mx7, mx2]), (0, [mx60, mx1, mx2, mx57, mx8, mx3, mx4, mx5, mx7]), (0, [mx13, mx3, mx2, mx57, mx8, mx1, mx4, mx5, mx7]), (0, [mx14, mx4, mx2, mx57, mx8, mx1, mx3, mx5, mx7]), (0, [mx10, mx8, mx1, mx57, mx3, mx4, mx5, mx7, mx2]), (0, [mx62, mx8, mx2, mx57, mx1, mx3, mx4, mx5, mx7]), (0, [mx55, mx3, mx4, mx57, mx8, mx1, mx5, mx7, mx2]), (0, [mx54, mx8, mx7, mx57, mx1, mx3, mx4, mx5, mx2]), (0, [mx0, mx1, mx2, mx57, mx8, mx3, mx4, mx5, mx7]), (0, [mx11, mx8, mx5, mx57, mx1, mx3, mx4, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md45 : ∀ m ∈ mg45, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg45 all_nil (by decide +kernel)

def mg46 : List (ℕ × List ℕ) := [(2, [mx57, mx8, mx1, mx3, mx4, mx5, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md46 : ∀ m ∈ mg46, mDead 9 m.1 m.2 :=
  mdead_group (mg43 ++ (mg44 ++ mg45)) 7 9 mg46 (all_append md43 (all_append md44 md45)) (by decide +kernel)

def mg47 : List (ℕ × List ℕ) := [(1, [mx54, mx8, mx55, mx3, mx1, mx5, mx6, mx2]), (2, [mx55, mx1, mx5, mx6, mx7, mx8, mx2]), (2, [mx27, mx55, mx1, mx6, mx7, mx8, mx2]), (1, [mx57, mx8, mx55, mx3, mx1, mx5, mx7, mx2]), (1, [mx55, mx55, mx1, mx5, mx6, mx7, mx8, mx2]), (1, [mx56, mx55, mx3, mx1, mx6, mx7, mx8, mx2]), (1, [mx19, mx7, mx55, mx1, mx5, mx6, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md47 : ∀ m ∈ mg47, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg47 all_nil (by decide +kernel)

def mg48 : List (ℕ × List ℕ) := [(1, [mx16, mx8, mx55, mx1, mx5, mx6, mx7, mx2]), (1, [mx13, mx2, mx55, mx1, mx5, mx6, mx7, mx8]), (1, [mx27, mx5, mx55, mx1, mx6, mx7, mx8, mx2]), (0, [mx58, mx55, mx2, mx3, mx1, mx5, mx6, mx7, mx8]), (1, [mx22, mx8, mx55, mx1, mx5, mx6, mx7, mx2]), (1, [mx42, mx6, mx55, mx1, mx5, mx7, mx8, mx2]), (1, [mx40, mx1, mx55, mx5, mx6, mx7, mx8, mx2]), (0, [mx54, mx7, mx8, mx55, mx3, mx1, mx5, mx6, mx2]), (1, [mx35, mx1, mx55, mx5, mx6, mx7, mx8, mx2]), (1, [mx49, mx2, mx55, mx1, mx5, mx6, mx7, mx8]), (1, [mx44, mx6, mx55, mx1, mx5, mx7, mx8, mx2]), (1, [mx3, mx55, mx1, mx5, mx6, mx7, mx8, mx2]), (1, [mx55, mx3, mx1, mx5, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md48 : ∀ m ∈ mg48, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg48 all_nil (by decide +kernel)

def mg49 : List (ℕ × List ℕ) := [(2, [mx55, mx3, mx1, mx5, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md49 : ∀ m ∈ mg49, mDead 9 m.1 m.2 :=
  mdead_group (mg47 ++ mg48) 7 9 mg49 (all_append md47 md48) (by decide +kernel)

def mg50 : List (ℕ × List ℕ) := [(1, [mx54, mx8, mx55, mx4, mx1, mx5, mx6, mx2]), (2, [mx55, mx1, mx5, mx6, mx7, mx8, mx2]), (2, [mx28, mx55, mx1, mx6, mx7, mx8, mx2]), (1, [mx57, mx8, mx55, mx4, mx1, mx5, mx7, mx2]), (1, [mx55, mx55, mx1, mx5, mx6, mx7, mx8, mx2]), (1, [mx56, mx55, mx4, mx1, mx6, mx7, mx8, mx2]), (1, [mx20, mx7, mx55, mx1, mx5, mx6, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md50 : ∀ m ∈ mg50, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg50 all_nil (by decide +kernel)

def mg51 : List (ℕ × List ℕ) := [(1, [mx17, mx8, mx55, mx1, mx5, mx6, mx7, mx2]), (1, [mx14, mx2, mx55, mx1, mx5, mx6, mx7, mx8]), (1, [mx28, mx5, mx55, mx1, mx6, mx7, mx8, mx2]), (0, [mx58, mx55, mx2, mx4, mx1, mx5, mx6, mx7, mx8]), (1, [mx23, mx8, mx55, mx1, mx5, mx6, mx7, mx2]), (1, [mx43, mx6, mx55, mx1, mx5, mx7, mx8, mx2]), (1, [mx41, mx1, mx55, mx5, mx6, mx7, mx8, mx2]), (0, [mx54, mx7, mx8, mx55, mx4, mx1, mx5, mx6, mx2]), (1, [mx36, mx1, mx55, mx5, mx6, mx7, mx8, mx2]), (1, [mx50, mx2, mx55, mx1, mx5, mx6, mx7, mx8]), (1, [mx45, mx6, mx55, mx1, mx5, mx7, mx8, mx2]), (1, [mx4, mx55, mx1, mx5, mx6, mx7, mx8, mx2]), (1, [mx55, mx4, mx1, mx5, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md51 : ∀ m ∈ mg51, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg51 all_nil (by decide +kernel)

def mg52 : List (ℕ × List ℕ) := [(2, [mx55, mx4, mx1, mx5, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md52 : ∀ m ∈ mg52, mDead 9 m.1 m.2 :=
  mdead_group (mg50 ++ mg51) 7 9 mg52 (all_append md50 md51) (by decide +kernel)

def mg53 : List (ℕ × List ℕ) := [(1, [mx55, mx54, mx7, mx8, mx1, mx5, mx6, mx2]), (1, [mx57, mx54, mx7, mx1, mx3, mx4, mx5, mx2]), (1, [mx69, mx7, mx8, mx1, mx3, mx4, mx6, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md53 : ∀ m ∈ mg53, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg53 all_nil (by decide +kernel)

def mg54 : List (ℕ × List ℕ) := [(1, [mx54, mx7, mx8, mx1, mx3, mx4, mx5, mx6, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md54 : ∀ m ∈ mg54, mDead 9 m.1 m.2 :=
  mdead_group mg53 7 9 mg54 md53 (by decide +kernel)

def mg55 : List (ℕ × List ℕ) := [(1, [mx55, mx55, mx1, mx5, mx6, mx7, mx8, mx2]), (0, [mx54, mx8, mx55, mx3, mx4, mx1, mx5, mx6, mx2]), (1, [mx27, mx55, mx4, mx1, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md55 : ∀ m ∈ mg55, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg55 all_nil (by decide +kernel)

def mg56 : List (ℕ × List ℕ) := [(1, [mx55, mx3, mx4, mx1, mx5, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md56 : ∀ m ∈ mg56, mDead 9 m.1 m.2 :=
  mdead_group mg55 7 9 mg56 md55 (by decide +kernel)

def mg57 : List (ℕ × List ℕ) := [(2, [mx55, mx27, mx1, mx6, mx7, mx8, mx2]), (1, [mx54, mx8, mx27, mx3, mx1, mx4, mx6, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md57 : ∀ m ∈ mg57, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg57 all_nil (by decide +kernel)

def mg58 : List (ℕ × List ℕ) := [(2, [mx27, mx3, mx1, mx4, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md58 : ∀ m ∈ mg58, mDead 9 m.1 m.2 :=
  mdead_group mg57 7 9 mg58 md57 (by decide +kernel)

def mg59 : List (ℕ × List ℕ) := [(2, [mx55, mx28, mx1, mx6, mx7, mx8, mx2]), (1, [mx54, mx8, mx28, mx4, mx1, mx3, mx6, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md59 : ∀ m ∈ mg59, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg59 all_nil (by decide +kernel)

def mg60 : List (ℕ × List ℕ) := [(2, [mx28, mx4, mx1, mx3, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md60 : ∀ m ∈ mg60, mDead 9 m.1 m.2 :=
  mdead_group mg59 7 9 mg60 md59 (by decide +kernel)

def mg61 : List (ℕ × List ℕ) := [(1, [mx55, mx60, mx1, mx2, mx5, mx6, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md61 : ∀ m ∈ mg61, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg61 all_nil (by decide +kernel)

def mg62 : List (ℕ × List ℕ) := [(1, [mx60, mx1, mx2, mx3, mx4, mx5, mx6, mx7, mx8])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md62 : ∀ m ∈ mg62, mDead 9 m.1 m.2 :=
  mdead_group mg61 7 9 mg62 md61 (by decide +kernel)

def mg63 : List (ℕ × List ℕ) := [(1, [mx55, mx59, mx1, mx6, mx5, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md63 : ∀ m ∈ mg63, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg63 all_nil (by decide +kernel)

def mg64 : List (ℕ × List ℕ) := [(1, [mx59, mx1, mx6, mx3, mx4, mx5, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md64 : ∀ m ∈ mg64, mDead 9 m.1 m.2 :=
  mdead_group mg63 7 9 mg64 md63 (by decide +kernel)

def mg65 : List (ℕ × List ℕ) := [(1, [mx55, mx62, mx8, mx2, mx1, mx5, mx6, mx7])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md65 : ∀ m ∈ mg65, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg65 all_nil (by decide +kernel)

def mg66 : List (ℕ × List ℕ) := [(1, [mx62, mx8, mx2, mx1, mx3, mx4, mx5, mx6, mx7])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md66 : ∀ m ∈ mg66, mDead 9 m.1 m.2 :=
  mdead_group mg65 7 9 mg66 md65 (by decide +kernel)

def mg67 : List (ℕ × List ℕ) := [(1, [mx55, mx57, mx6, mx8, mx1, mx5, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md67 : ∀ m ∈ mg67, mDead 8 m.1 m.2 :=
  mdead_group [] 0 8 mg67 all_nil (by decide +kernel)

def mg68 : List (ℕ × List ℕ) := [(1, [mx57, mx6, mx8, mx1, mx3, mx4, mx5, mx7, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md68 : ∀ m ∈ mg68, mDead 9 m.1 m.2 :=
  mdead_group mg67 7 9 mg68 md67 (by decide +kernel)

def mg69 : List (ℕ × List ℕ) := [(3, [mx1, mx3, mx4, mx5, mx6, mx7, mx8, mx2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem md69 : ∀ m ∈ mg69, mDead 10 m.1 m.2 :=
  mdead_group (mg1 ++ (mg2 ++ (mg3 ++ (mg4 ++ (mg5 ++ (mg6 ++ (mg7 ++ (mg8 ++ (mg9 ++ (mg10 ++ (mg11 ++ (mg12 ++ (mg13 ++ (mg14 ++ (mg15 ++ (mg16 ++ (mg17 ++ (mg18 ++ (mg19 ++ (mg20 ++ (mg21 ++ (mg22 ++ (mg23 ++ (mg24 ++ (mg25 ++ (mg26 ++ (mg27 ++ (mg36 ++ (mg42 ++ (mg46 ++ (mg49 ++ (mg52 ++ (mg54 ++ (mg56 ++ (mg58 ++ (mg60 ++ (mg62 ++ (mg64 ++ (mg66 ++ mg68))))))))))))))))))))))))))))))))))))))) 8 10 mg69 (all_append md1 (all_append md2 (all_append md3 (all_append md4 (all_append md5 (all_append md6 (all_append md7 (all_append md8 (all_append md9 (all_append md10 (all_append md11 (all_append md12 (all_append md13 (all_append md14 (all_append md15 (all_append md16 (all_append md17 (all_append md18 (all_append md19 (all_append md20 (all_append md21 (all_append md22 (all_append md23 (all_append md24 (all_append md25 (all_append md26 (all_append md27 (all_append md36 (all_append md42 (all_append md46 (all_append md49 (all_append md52 (all_append md54 (all_append md56 (all_append md58 (all_append md60 (all_append md62 (all_append md64 (all_append md66 md68))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mrejectN : msearchZ 10 rowsN = false :=
  msearch_of_run mg69 9 10 rowsN md69 (by decide +kernel)

theorem mreject : msearch 10 rows = false :=
  msearch_of_fast 10 rows (by rw [rows_nat]; exact mrejectN)

def plain (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or


theorem split_not (gs : List Gate) (hl : ∀ g ∈ gs, legal g) :
    (∀ g ∈ gs, plain g) ∨
    (binaryCost gs + 1 ≤ gs.length ∧ ∃ pre g post, gs = pre ++ g :: post ∧ g.op = GateOp.not ∧
      (∀ t ∈ pre, plain t) ∧ (∀ t ∈ post, plain t)) ∨
    binaryCost gs + 2 ≤ gs.length := by
  induction gs with
  | nil => exact .inl (by simp)
  | cons a t ih =>
    have cap : binaryCost t ≤ t.length := List.length_filter_le _ _
    rcases (hl a List.mem_cons_self).1 with op | op | op
    all_goals have ih := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inl op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inl op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inr op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inr (.inl ⟨by rw [cost, List.length_cons]; omega, [], a, t, rfl, op, by simp, h0⟩)
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))


theorem mbound_from_search (inputs : List W) (width : inputs.length = 8)
    (nd : inputs.Nodup) (reject : msearch 10 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, mlegal g)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    10 < gs.length := by
  by_contra! low
  have init : ∀ u ∈ inputs, mholds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr (List.mem_toFinset.mpr hu))
  have evaluate (k : Fin 256) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 8) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  have run := mcompile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build mbasic (~~~goal) a inputs.toFinset) :
      build mbasic (~~~goal) b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (msearch_complete 10 inputs nd (lift low run)))

theorem spec : ∀ x : Fin 8 → Bool, target x = decide (∃ i < ([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  decide +kernel

theorem witness_plain : ∀ g ∈ witness.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  simp [witness]

theorem checked : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ he
  have he' : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = target x := fun x => (he x).trans (spec x).symm
  have low := bound_from_search rows rfl (by decide) reject sample_ok gates o hg he'
  have cap : binaryCost gates ≤ gates.length := List.length_filter_le _ _
  have len : witness.gates.length = 11 := rfl
  have big : 11 ≤ gates.length := by
    rcases split_not gates hg with h0 | ⟨c, -⟩ | h2
    · have ml := mbound_from_search rows rfl (by decide) mreject sample_ok gates o
        (fun g hm => ⟨h0 g hm, (hg g hm).2⟩) he'
      omega
    · omega
    · omega
  refine ⟨witness.gates, witness.output, witness_plain, by omega, fun x => ?_⟩
  rw [← spec x]
  exact witness_ok x

end PEqualNP.Outside.L_meta_119534

theorem PEqualNP.Outside.L_meta_119534 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) :=
  PEqualNP.Outside.L_meta_119534.checked
