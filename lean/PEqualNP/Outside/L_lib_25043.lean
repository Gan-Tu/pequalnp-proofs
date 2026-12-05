import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions


namespace PEqualNP.Outside.L_lib_25043_aux.Clock

theorem stable_after_card {α : Type*} [Fintype α] (s : ℕ → Finset α)
    (inc : ∀ i, s i ⊆ s (i+1))
    (det : ∀ i, s i = s (i+1) → s (i+1) = s (i+2))
    {k : ℕ} (hk : Fintype.card α ≤ k) : s k = s (k+1) := by
  have persists : ∀ i j, i ≤ j → s i = s (i+1) → s j = s (j+1) := by
    intro i j hij hi
    induction j, hij using Nat.le_induction with
    | base => exact hi
    | succ j _ ih => exact det j ih
  by_contra h
  have strict : ∀ i, i ≤ k → s i ⊂ s (i+1) := by
    intro i hi
    exact Finset.ssubset_iff_subset_ne.mpr ⟨inc i, fun he => h (persists i k hi he)⟩
  have grow : ∀ i, i ≤ k+1 → i ≤ (s i).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have small : i ≤ k := by omega
      have a := ih (by omega)
      have b := Finset.card_lt_card (strict i small)
      omega
  have a := grow (k+1) (by omega)
  have b := Finset.card_le_univ (s (k+1))
  omega

theorem clock_room (n : ℕ) (hn : 1 ≤ n) : 3*n*n + 1 ≤ 71 * n^3 := by
  have h₁ : 0 < n^2 := pow_pos (by omega) _
  have h₂ : n^2 ≤ n^3 := by
    rw [show n^3 = n^2*n by ring]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n^2) hn
  nlinarith

theorem three_relations_stable (n : ℕ) (hn : 1 ≤ n)
    (s : ℕ → Finset (Fin 3 × Fin n × Fin n))
    (inc : ∀ i, s i ⊆ s (i+1))
    (det : ∀ i, s i = s (i+1) → s (i+1) = s (i+2)) :
    s (71 * n^3 - 1) = s (71 * n^3 - 1 + 1) := by
  apply stable_after_card s inc det
  have h := clock_room n hn
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← Nat.mul_assoc]
  omega

end PEqualNP.Outside.L_lib_25043_aux.Clock

namespace PEqualNP.Outside.L_lib_25043_aux.Parity

open PEqualNP.UniformTemplate

def conn (n m x y : ℕ) : Prop :=
  ∀ S : ℕ → Bool, S x = true →
    (∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v → adj m u v = false → S v = true) →
    S y = true

theorem adj_swap (m u v : ℕ) : adj m u v = adj m v u := by
  by_cases h : u = v
  · subst v
    rfl
  · have huv : (u != v) = true := bne_iff_ne.mpr h
    have hvu : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [adj, pairIdx, huv, hvu, min_comm, max_comm]

theorem conn_symm {n m x y : ℕ} (h : conn n m x y) : conn n m y x := by
  intro S hy hc
  by_contra hx
  have hnx : (!S x) = true := by simpa using hx
  have hny := h (fun i => !S i) hnx (by
    intro u v hu hv hnu huv ha
    by_contra hnv
    have hsv : S v = true := by simpa using hnv
    have hsu := hc v u hv hu hsv (Ne.symm huv) (by simpa only [adj_swap m v u] using ha)
    simp [hsu] at hnu)
  simp [hy] at hny

def classGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := conn n m u v ∧ adj m u v = true
  symm := by
    constructor
    intro u v h
    exact ⟨conn_symm h.1, (adj_swap m v u).trans h.2⟩
  loopless := by
    constructor
    intro u h
    have he := h.2
    simp [adj] at he

def bitOfColor (a : Fin 2) : Bool := decide (a = 1)

theorem bitOfColor_injective : Function.Injective bitOfColor := by decide +kernel

theorem coloring_iff (n m : ℕ) :
    (∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → conn n m u v →
      adj m u v = true → c u ≠ c v) ↔ (classGraph n m).IsBipartite := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun u : Fin n => if c u then (1 : Fin 2) else 0) ?_⟩
    intro u v h
    have hne := hc u v u.isLt v.isLt h.1 h.2
    cases hu : c u <;> cases hv : c v <;> simp_all
  · rintro ⟨color⟩
    refine ⟨fun u => if hu : u < n then bitOfColor (color ⟨u, hu⟩) else false, ?_⟩
    intro u v hu hv hc he
    simp only [dite_eq_left hu, dite_eq_left hv]
    exact fun h => color.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) ⟨hc, he⟩ (bitOfColor_injective h)

theorem coloring_iff_even_closed_walks (n m : ℕ) :
    (∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → conn n m u v →
      adj m u v = true → c u ≠ c v) ↔
    ∀ (v : Fin n) (w : (classGraph n m).Walk v v), Even w.length :=
  (coloring_iff n m).trans SimpleGraph.isBipartite_iff_forall_walk_even_length

theorem walks_at_fixed_parities {V : Type*} (G : SimpleGraph V) (e o : V → V → Prop)
    (diag : ∀ u, e u u)
    (oe : ∀ {x y z}, o x y → G.Adj y z → e x z)
    (eo : ∀ {x y z}, e x y → G.Adj y z → o x z)
    {x y : V} (w : G.Walk x y) :
    (w.length % 2 = 0 → e x y) ∧ (w.length % 2 = 1 → o x y) := by
  refine SimpleGraph.Walk.concatRec (motive := fun a b (p : G.Walk a b) =>
    (p.length % 2 = 0 → e a b) ∧ (p.length % 2 = 1 → o a b)) ?_ ?_ w
  · intro u
    exact ⟨fun _ => diag u, by simp⟩
  · intro a b c p h ih
    simp only [SimpleGraph.Walk.length_concat]
    constructor
    · intro even
      exact oe (ih.2 (by omega)) h
    · intro odd
      exact eo (ih.1 (by omega)) h

theorem coloring_iff_no_odd_mark (n m : ℕ) (e o : Fin n → Fin n → Prop)
    (diag : ∀ u, e u u)
    (oe : ∀ {x y z}, o x y → (classGraph n m).Adj y z → e x z)
    (eo : ∀ {x y z}, e x y → (classGraph n m).Adj y z → o x z)
    (sound : ∀ u, o u u → ∃ w : (classGraph n m).Walk u u, w.length % 2 = 1) :
    (∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → conn n m u v →
      adj m u v = true → c u ≠ c v) ↔ ¬ ∃ u, o u u := by
  rw [coloring_iff_even_closed_walks]
  constructor
  · rintro he ⟨u, hu⟩
    obtain ⟨w, hw⟩ := sound u hu
    have h := Nat.even_iff.mp (he u w)
    omega
  · intro h u w
    apply Nat.even_iff.mpr
    by_contra hw
    exact h ⟨u, (walks_at_fixed_parities (classGraph n m) e o diag oe eo w).2 (by omega)⟩

end PEqualNP.Outside.L_lib_25043_aux.Parity

namespace PEqualNP.Outside.L_lib_25043_aux.Counts

def rules : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 13, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 2 3, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.and 4 10, PEqualNP.UniformTemplate.Rule.ex 3 11, PEqualNP.UniformTemplate.Rule.or 5 12, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 13 14, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 13 17, PEqualNP.UniformTemplate.Rule.ex 2 18, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 13 21, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 3 25, PEqualNP.UniformTemplate.Rule.and 13 26, PEqualNP.UniformTemplate.Rule.ex 2 27, PEqualNP.UniformTemplate.Rule.and 5 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 13 31, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 41, PEqualNP.UniformTemplate.Rule.and 2 33, PEqualNP.UniformTemplate.Rule.ex 2 35, PEqualNP.UniformTemplate.Rule.and 2 34, PEqualNP.UniformTemplate.Rule.ex 2 37, PEqualNP.UniformTemplate.Rule.and 25 36, PEqualNP.UniformTemplate.Rule.ex 3 39, PEqualNP.UniformTemplate.Rule.or 32 40, PEqualNP.UniformTemplate.Rule.and 25 38, PEqualNP.UniformTemplate.Rule.ex 3 42, PEqualNP.UniformTemplate.Rule.or 5 43, PEqualNP.UniformTemplate.Rule.and 5 41, PEqualNP.UniformTemplate.Rule.ex 3 45, PEqualNP.UniformTemplate.Rule.ex 2 46, PEqualNP.UniformTemplate.Rule.ex 1 47, PEqualNP.UniformTemplate.Rule.and 17 24, PEqualNP.UniformTemplate.Rule.ex 2 49, PEqualNP.UniformTemplate.Rule.and 20 50, PEqualNP.UniformTemplate.Rule.and 21 51, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 24 53, PEqualNP.UniformTemplate.Rule.and 17 54, PEqualNP.UniformTemplate.Rule.ex 2 55, PEqualNP.UniformTemplate.Rule.and 20 56, PEqualNP.UniformTemplate.Rule.ex 1 57, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.and 24 30, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 59 61, PEqualNP.UniformTemplate.Rule.and 20 28, PEqualNP.UniformTemplate.Rule.and 17 60, PEqualNP.UniformTemplate.Rule.ex 2 64, PEqualNP.UniformTemplate.Rule.and 63 65, PEqualNP.UniformTemplate.Rule.ex 1 66, PEqualNP.UniformTemplate.Rule.or 48 58, PEqualNP.UniformTemplate.Rule.or 62 68, PEqualNP.UniformTemplate.Rule.or 67 69, PEqualNP.UniformTemplate.Rule.not 70]

theorem wellFormed : PEqualNP.UniformTemplate.WellFormed 3 true rules = true := by
  decide +kernel

theorem ruleCount : rules.length = 71 := by decide

def before (n x : ℕ) (rep : ℕ → Prop) : Prop :=
  ∃ y : ℕ, y < n ∧ y < x ∧ rep y

def second (n x : ℕ) (rep : ℕ → Prop) : Prop :=
  ∃ y : ℕ, y < n ∧ y < x ∧ rep y ∧ before n y rep

theorem count58 (n : ℕ) (rep : ℕ → Prop) :
    (∃ a : ℕ, a < n ∧ rep a ∧ ∃ b : ℕ, b < n ∧ b < a ∧ rep b ∧ second n b rep) ↔
    ∃ a b d e : ℕ, e < d ∧ d < b ∧ b < a ∧ a < n ∧ rep a ∧ rep b ∧ rep d ∧ rep e := by
  constructor
  · rintro ⟨a, han, ha, b, _, hba, hb, d, _, hdb, hd, e, _, hed, he⟩
    exact ⟨a, b, d, e, hed, hdb, hba, han, ha, hb, hd, he⟩
  · rintro ⟨a, b, d, e, hed, hdb, hba, han, ha, hb, hd, he⟩
    exact ⟨a, han, ha, b, by omega, hba, hb, d, by omega, hdb, hd, e, by omega, hed, he⟩

theorem count62 (n : ℕ) (rep edgeful : ℕ → Prop) :
    ((∃ a : ℕ, a < n ∧ rep a ∧ second n a rep) ∧ (∃ e : ℕ, e < n ∧ rep e ∧ edgeful e)) ↔
    ∃ a b d e : ℕ, d < b ∧ b < a ∧ a < n ∧ e < n ∧ rep a ∧ rep b ∧ rep d ∧ rep e ∧ edgeful e := by
  constructor
  · rintro ⟨⟨a, han, ha, b, _, hba, hb, d, _, hdb, hd⟩, ⟨e, hen, he, hx⟩⟩
    exact ⟨a, b, d, e, hdb, hba, han, hen, ha, hb, hd, he, hx⟩
  · rintro ⟨a, b, d, e, hdb, hba, han, hen, ha, hb, hd, he, hx⟩
    exact ⟨⟨a, han, ha, b, by omega, hba, hb, d, by omega, hdb, hd⟩, ⟨e, hen, he, hx⟩⟩

theorem count67 (n : ℕ) (rep edgeful : ℕ → Prop) :
    (∃ a : ℕ, a < n ∧ (rep a ∧ edgeful a) ∧ ∃ b : ℕ, b < n ∧ b < a ∧ rep b ∧ edgeful b) ↔
    ∃ a b : ℕ, b < a ∧ a < n ∧ rep a ∧ rep b ∧ edgeful a ∧ edgeful b := by
  constructor
  · rintro ⟨a, han, ⟨ha, e₁⟩, b, _, hba, hb, e₂⟩
    exact ⟨a, b, hba, han, ha, hb, e₁, e₂⟩
  · rintro ⟨a, b, hba, han, ha, hb, e₁, e₂⟩
    exact ⟨a, han, ⟨ha, e₁⟩, b, by omega, hba, hb, e₂⟩

end PEqualNP.Outside.L_lib_25043_aux.Counts
namespace PEqualNP.Outside.L_lib_25043_aux.Orbit

open PEqualNP.UniformTemplate
open PEqualNP.Outside.L_lib_25043_aux.Parity PEqualNP.Outside.L_lib_25043_aux.Clock

abbrev State (n : ℕ) := Finset (Fin 3 × Fin n × Fin n)

def nextJoin {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) : Prop :=
  x = y ∨ ∃ z : Fin n, ((0 : Fin 3), x, z) ∈ s ∧ z ≠ y ∧ adj m z y = false

def edgeIn {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) : Prop :=
  nextJoin m s x y ∧ adj m x y = true

def nextOdd {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) : Prop :=
  edgeIn m s x y ∨ ∃ z : Fin n, ((2 : Fin 3), x, z) ∈ s ∧ edgeIn m s z y

def nextEven {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) : Prop :=
  x = y ∨ ∃ z : Fin n, ((1 : Fin 3), x, z) ∈ s ∧ edgeIn m s z y

noncomputable def update {n : ℕ} (m : ℕ) (s : State n) : State n := by
  classical
  exact Finset.univ.filter (fun (p : Fin 3 × Fin n × Fin n) =>
    if p.1 = 0 then nextJoin m s p.2.1 p.2.2
    else if p.1 = 1 then nextOdd m s p.2.1 p.2.2 else nextEven m s p.2.1 p.2.2)

theorem join_mem {n m : ℕ} (s : State n) (x y : Fin n) :
    ((0 : Fin 3), x, y) ∈ update m s ↔ nextJoin m s x y := by classical simp [update]

theorem odd_mem {n m : ℕ} (s : State n) (x y : Fin n) :
    ((1 : Fin 3), x, y) ∈ update m s ↔ nextOdd m s x y := by classical simp [update]

theorem even_mem {n m : ℕ} (s : State n) (x y : Fin n) :
    ((2 : Fin 3), x, y) ∈ update m s ↔ nextEven m s x y := by classical simp [update]

theorem join_mono {n m : ℕ} {s t : State n} (sub : s ⊆ t) {x y : Fin n} :
    nextJoin m s x y → nextJoin m t x y := by
  rintro (h | ⟨z, hz, hne, he⟩)
  · exact Or.inl h
  · exact Or.inr ⟨z, sub hz, hne, he⟩

theorem edge_mono {n m : ℕ} {s t : State n} (sub : s ⊆ t) {x y : Fin n}
    (h : edgeIn m s x y) : edgeIn m t x y := ⟨join_mono sub h.1, h.2⟩

theorem monotone {n m : ℕ} {s t : State n} (sub : s ⊆ t) : update m s ⊆ update m t := by
  rintro ⟨i, x, y⟩ h
  fin_cases i
  · exact (join_mem _ _ _).mpr (join_mono sub ((join_mem _ _ _).mp h))
  · apply (odd_mem _ _ _).mpr
    rcases (odd_mem _ _ _).mp h with he | ⟨z, hz, he⟩
    · exact Or.inl (edge_mono sub he)
    · exact Or.inr ⟨z, sub hz, edge_mono sub he⟩
  · apply (even_mem _ _ _).mpr
    rcases (even_mem _ _ _).mp h with he | ⟨z, hz, he⟩
    · exact Or.inl he
    · exact Or.inr ⟨z, sub hz, edge_mono sub he⟩

noncomputable def orbit (n m : ℕ) : ℕ → State n
  | 0 => ∅
  | k+1 => update m (orbit n m k)

theorem orbit_grows (n m : ℕ) (k : ℕ) : orbit n m k ⊆ orbit n m (k+1) := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih => exact monotone ih

theorem orbit_is_fixed (n m : ℕ) (hn : 1 ≤ n) :
    update m (orbit n m (71*n^3-1)) = orbit n m (71*n^3-1) := by
  apply Eq.symm
  apply three_relations_stable n hn (orbit n m) (orbit_grows n m)
  intro i hi
  exact congrArg (update m) hi

def Sound {n : ℕ} (m : ℕ) (s : State n) : Prop :=
  (∀ x y : Fin n, ((0 : Fin 3), x, y) ∈ s → conn n m x y) ∧
  (∀ x y : Fin n, ((1 : Fin 3), x, y) ∈ s → ∃ w : (classGraph n m).Walk x y, w.length % 2 = 1) ∧
  (∀ x y : Fin n, ((2 : Fin 3), x, y) ∈ s → ∃ w : (classGraph n m).Walk x y, w.length % 2 = 0)

theorem join_sound {n m : ℕ} {s : State n} (hs : Sound m s) {x y : Fin n}
    (h : nextJoin m s x y) : conn n m x y := by
  rcases h with h | ⟨z, hz, hne, he⟩
  · subst y
    exact fun _ hx _ => hx
  · intro S hx closed
    exact closed z y z.isLt y.isLt (hs.1 x z hz S hx closed) (fun h => hne (Fin.ext h)) he

theorem edge_sound {n m : ℕ} {s : State n} (hs : Sound m s) {x y : Fin n}
    (h : edgeIn m s x y) : (classGraph n m).Adj x y := ⟨join_sound hs h.1, h.2⟩

theorem update_sound {n m : ℕ} {s : State n} (hs : Sound m s) : Sound m (update m s) := by
  refine ⟨fun x y h => join_sound hs ((join_mem s x y).mp h), ?_, ?_⟩
  · intro x y h
    rcases (odd_mem s x y).mp h with he | ⟨z, hz, he⟩
    · exact ⟨.cons (edge_sound hs he) .nil, by simp⟩
    · obtain ⟨w, hw⟩ := hs.2.2 x z hz
      refine ⟨w.concat (edge_sound hs he), ?_⟩
      simp only [SimpleGraph.Walk.length_concat]
      omega
  · intro x y h
    rcases (even_mem s x y).mp h with he | ⟨z, hz, he⟩
    · subst y
      exact ⟨.nil, by simp⟩
    · obtain ⟨w, hw⟩ := hs.2.1 x z hz
      refine ⟨w.concat (edge_sound hs he), ?_⟩
      simp only [SimpleGraph.Walk.length_concat]
      omega

theorem orbit_sound (n m k : ℕ) : Sound m (orbit n m k) := by
  induction k with
  | zero => simp [Sound, orbit]
  | succ k ih => exact update_sound ih

theorem fixed_join {n m : ℕ} {s : State n} (hf : update m s = s) (hs : Sound m s)
    (x y : Fin n) : ((0 : Fin 3), x, y) ∈ s ↔ conn n m x y := by
  classical
  refine ⟨hs.1 x y, ?_⟩
  intro h
  let row : ℕ → Bool := fun v => if hv : v < n then decide (((0 : Fin 3), x, (⟨v,hv⟩ : Fin n)) ∈ s) else false
  have bits (v : Fin n) : row v = true ↔ ((0 : Fin 3), x, v) ∈ s := by simp [row, v.isLt]
  have insert (v : Fin n) (j : nextJoin m s x v) : ((0 : Fin 3), x, v) ∈ s := by
    simpa only [hf] using (join_mem s x v).mpr j
  apply (bits y).mp
  apply h row ((bits x).mpr (insert x (Or.inl rfl)))
  intro u v hu hv hrow hne he
  let a : Fin n := ⟨u,hu⟩
  let b : Fin n := ⟨v,hv⟩
  apply (bits b).mpr
  exact insert b (Or.inr ⟨a, (bits a).mp hrow, fun heq => hne (congrArg Fin.val heq), he⟩)

theorem fixed_coloring {n m : ℕ} {s : State n} (hf : update m s = s) (hs : Sound m s) :
    (∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → conn n m u v →
      adj m u v = true → c u ≠ c v) ↔ ¬ ∃ u : Fin n, ((1 : Fin 3), u, u) ∈ s := by
  have edge (u v : Fin n) (h : (classGraph n m).Adj u v) : edgeIn m s u v := by
    refine ⟨(join_mem s u v).mp ?_, h.2⟩
    rw [hf]
    exact (fixed_join hf hs u v).mpr h.1
  apply coloring_iff_no_odd_mark n m (fun u v => ((2 : Fin 3), u, v) ∈ s)
    (fun u v => ((1 : Fin 3), u, v) ∈ s)
  · intro u
    simpa only [hf] using (even_mem s u u (m := m)).mpr (Or.inl rfl)
  · intro x y z ho he
    simpa only [hf] using (even_mem s x z (m := m)).mpr (Or.inr ⟨y, ho, edge y z he⟩)
  · intro x y z he hxy
    simpa only [hf] using (odd_mem s x z (m := m)).mpr (Or.inr ⟨y, he, edge y z hxy⟩)
  · exact fun u => hs.2.1 u u

end PEqualNP.Outside.L_lib_25043_aux.Orbit
namespace PEqualNP.Outside.L_lib_25043_aux.Mask

open PEqualNP.UniformTemplate

theorem mask_bit (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = true ↔ t < N ∧ p t = true := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have step : maskOf (N+1) p = if p N then (maskOf N p) ||| 2^N else maskOf N p := by
      simp [maskOf, List.range_succ, List.foldl_append, Nat.shiftLeft_eq]
    rw [step]
    by_cases he : N = t
    · subst t
      cases hp : p N <;> simp [hp, Nat.testBit_two_pow, ih]
    · have lt : t < N+1 ↔ t < N := by omega
      cases hp : p N <;> simp [hp, Nat.testBit_two_pow, he, ih, lt]

def pack {n : ℕ} (x y z : Fin n) := x.val+n*(y.val+n*z.val)

theorem digit_bound {n x k p : ℕ} (hx : x < n) (hk : k < p) : x+n*k < n*p := by
  calc
    x+n*k < n+n*k := Nat.add_lt_add_right hx _
    _ = n*(k+1) := by ring
    _ ≤ n*p := Nat.mul_le_mul_left _ hk

theorem pack_lt {n : ℕ} (x y z : Fin n) : pack x y z < n^3 := by
  simpa only [pack, show n^3=n*(n*n) by ring] using digit_bound x.isLt (digit_bound y.isLt z.isLt)

theorem dig1 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 1 = x := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

theorem first_div {n : ℕ} (x y z : Fin n) : pack x y z / n = y.val+n*z.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  simp [pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt]

theorem dig2 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 2 = y := by
  change (pack x y z / n^1) % n = y
  simp [first_div, Nat.mod_eq_of_lt y.isLt]

theorem dig3 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 3 = z := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  change (pack x y z / n^2) % n = z
  rw [pow_two, ← Nat.div_div_eq_div_mul, first_div, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt y.isLt]
  simp [Nat.mod_eq_of_lt z.isLt]

theorem set1 {n : ℕ} (x y z v : Fin n) : setDig n (pack x y z) 1 v = pack v y z := by
  rw [setDig, dig1]
  simp [pack, Nat.add_comm]

theorem set2 {n : ℕ} (x y z v : Fin n) : setDig n (pack x y z) 2 v = pack x v z := by
  rw [setDig, dig2]
  simp only [show 2-1=1 by decide, pow_one, pack]
  rw [show x.val+n*(y.val+n*z.val)=y.val*n+(x.val+n*(n*z.val)) by ring, Nat.add_sub_cancel_left]
  ring

theorem set3 {n : ℕ} (x y z v : Fin n) : setDig n (pack x y z) 3 v = pack x y v := by
  rw [setDig, dig3]
  simp only [show 3-1=2 by decide, pack]
  rw [show x.val+n*(y.val+n*z.val)=z.val*n^2+(x.val+n*y.val) by ring, Nat.add_sub_cancel_left]
  ring

theorem pack_onto {n t : ℕ} (hn : 0<n) (ht : t<n^3) : ∃ x y z : Fin n, pack x y z = t := by
  have c : t/n/n < n := by
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    convert ht using 1 <;> ring
  refine ⟨⟨t%n,Nat.mod_lt _ hn⟩,⟨t/n%n,Nat.mod_lt _ hn⟩,⟨t/n/n,c⟩,?_⟩
  change t%n+n*((t/n)%n+n*(t/n/n))=t
  rw [Nat.mod_add_div, Nat.mod_add_div]

abbrev Pred (n : ℕ) := Fin n → Fin n → Fin n → Prop

def holds {n : ℕ} (w : ℕ) (x y z : Fin n) : Prop := w.testBit (pack x y z) = true
def bottom {n : ℕ} : Pred n := fun _ _ _ => False
def predAt {n : ℕ} (l : List (Pred n)) (i : ℕ) : Pred n := l.getD (i-1) bottom
def MatchesPred {n : ℕ} (w : ℕ) (p : Pred n) : Prop := ∀ x y z, holds w x y z ↔ p x y z

theorem get_matches {n : ℕ} {ns : List ℕ} {ps : List (Pred n)} (h : List.Forall₂ MatchesPred ns ps)
    (i : ℕ) : MatchesPred (getRel ns i) (predAt ps i) := by
  unfold getRel predAt
  generalize i-1=k
  induction h generalizing k with
  | nil => simp [List.getD, MatchesPred, holds, bottom]
  | cons h _ ih =>
    cases k with
    | zero => exact h
    | succ k => exact ih k

def evalPred {n : ℕ} (m : ℕ) (previous : ℕ → Pred n) (cur : List (Pred n)) : Rule → Pred n
  | .E a b => fun x y z => adj m (dig n (pack x y z) a) (dig n (pack x y z) b) = true
  | .eq a b => fun x y z => dig n (pack x y z) a = dig n (pack x y z) b
  | .lt a b => fun x y z => dig n (pack x y z) a < dig n (pack x y z) b
  | .and i j => fun x y z => predAt cur i x y z ∧ predAt cur j x y z
  | .or i j => fun x y z => predAt cur i x y z ∨ predAt cur j x y z
  | .not i => fun x y z => ¬ predAt cur i x y z
  | .prev i => previous i
  | .ex a i => fun x y z => ∃ v : Fin n,
    if a=1 then predAt cur i v y z else if a=2 then predAt cur i x v z else predAt cur i x y v

def ValidEx : Rule → Prop
  | .ex a _ => a=1 ∨ a=2 ∨ a=3
  | _ => True

def decValidEx (r : Rule) : Decidable (ValidEx r) := by
  cases r <;> unfold ValidEx <;> infer_instance

theorem eval_matches {n m : ℕ} (prev cur : List ℕ) (p : ℕ → Pred n) (c : List (Pred n))
    (hp : ∀ i, MatchesPred (getRel prev i) (p i)) (hc : List.Forall₂ MatchesPred cur c) (r : Rule)
    (valid : ValidEx r) : MatchesPred (evalRule n 3 m prev cur r) (evalPred m p c r) := by
  have hcur := get_matches hc
  intro x y z
  cases r with
  | E a b => simp [holds, evalRule, evalPred, mask_bit, pack_lt]
  | eq a b => simp [holds, evalRule, evalPred, mask_bit, pack_lt]
  | lt a b => simp [holds, evalRule, evalPred, mask_bit, pack_lt]
  | and i j =>
    simpa only [holds, evalRule, evalPred, Nat.testBit_and, Bool.and_eq_true] using
      and_congr (hcur i x y z) (hcur j x y z)
  | or i j =>
    simpa only [holds, evalRule, evalPred, Nat.testBit_or, Bool.or_eq_true] using
      or_congr (hcur i x y z) (hcur j x y z)
  | not i =>
    have h := not_congr (hcur i x y z)
    simpa [holds, evalRule, evalPred, pack_lt] using h
  | prev i => exact hp i x y z
  | ex a i =>
    change (maskOf (n^3) _).testBit _ = true ↔ _
    rw [mask_bit]
    simp only [pack_lt, true_and, List.any_eq_true, List.mem_range]
    rcases valid with h | h | h <;> subst a
    · constructor
      · rintro ⟨v, hv, hh⟩
        refine ⟨⟨v,hv⟩, ?_⟩
        apply (hcur i ⟨v,hv⟩ y z).mp
        simpa only [set1 x y z (⟨v,hv⟩ : Fin n), holds] using hh
      · rintro ⟨v,hv⟩
        exact ⟨v, v.isLt, by simpa only [set1, holds] using (hcur i v y z).mpr (by simpa using hv)⟩
    · constructor
      · rintro ⟨v, hv, hh⟩
        refine ⟨⟨v,hv⟩, ?_⟩
        apply (hcur i x ⟨v,hv⟩ z).mp
        simpa only [set2 x y z (⟨v,hv⟩ : Fin n), holds] using hh
      · rintro ⟨v,hv⟩
        exact ⟨v, v.isLt, by simpa only [set2, holds] using (hcur i x v z).mpr (by simpa using hv)⟩
    · constructor
      · rintro ⟨v, hv, hh⟩
        refine ⟨⟨v,hv⟩, ?_⟩
        apply (hcur i x y ⟨v,hv⟩).mp
        simpa only [set3 x y z (⟨v,hv⟩ : Fin n), holds] using hh
      · rintro ⟨v,hv⟩
        exact ⟨v, v.isLt, by simpa only [set3, holds] using (hcur i x y v).mpr (by simpa using hv)⟩

def predRound {n : ℕ} (m : ℕ) (rs : List Rule) (p : ℕ → Pred n) : List (Pred n) :=
  rs.foldl (fun cur r => cur ++ [evalPred m p cur r]) []

theorem fold_matches {n m : ℕ} (prev : List ℕ) (p : ℕ → Pred n)
    (hp : ∀ i, MatchesPred (getRel prev i) (p i)) (rs : List Rule) (valid : ∀ r ∈ rs, ValidEx r)
    (cur : List ℕ) (c : List (Pred n)) (hc : List.Forall₂ MatchesPred cur c) :
    List.Forall₂ MatchesPred (rs.foldl (fun a r => a ++ [evalRule n 3 m prev a r]) cur)
      (rs.foldl (fun b r => b ++ [evalPred m p b r]) c) := by
  induction rs generalizing cur c with
  | nil => exact hc
  | cons r rs ih =>
    apply ih (fun u hu => valid u (List.mem_cons_of_mem _ hu))
    exact List.rel_append hc (.cons (eval_matches prev cur p c hp hc r (valid r (by simp))) .nil)

theorem round_matches {n m : ℕ} (prev : List ℕ) (p : ℕ → Pred n)
    (hp : ∀ i, MatchesPred (getRel prev i) (p i)) (rs : List Rule) (valid : ∀ r ∈ rs, ValidEx r)
    (i : ℕ) : MatchesPred (getRel (round n 3 m rs prev) i) (predAt (predRound m rs p) i) :=
  get_matches (fold_matches prev p hp rs valid [] [] .nil) i

end PEqualNP.Outside.L_lib_25043_aux.Mask
namespace PEqualNP.Outside.L_lib_25043_aux.Wiring
open PEqualNP.UniformTemplate
open PEqualNP.Outside.L_lib_25043_aux.Mask PEqualNP.Outside.L_lib_25043_aux.Counts
theorem valid : ∀ r ∈ rules, ValidEx r := by
  have h : rules.all (fun r => @decide (ValidEx r) (decValidEx r)) = true := by decide +kernel
  intro r hr
  exact @of_decide_eq_true (ValidEx r) (decValidEx r) ((List.all_eq_true.mp h) r hr)
def v1 {n : ℕ} (_m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => p 13 x y z
def v2 {n : ℕ} (_m : ℕ) (_p : ℕ → Pred n) : Pred n := fun x y z => (dig n (pack x y z) 2) = (dig n (pack x y z) 3)
def v3 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v1 m p x y z ∧ v2 m p x y z
def v4 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v3 m p x v z
def v5 {n : ℕ} (_m : ℕ) (_p : ℕ → Pred n) : Pred n := fun x y z => (dig n (pack x y z) 1) = (dig n (pack x y z) 2)
def v6 {n : ℕ} (_m : ℕ) (_p : ℕ → Pred n) : Pred n := fun x y z => (dig n (pack x y z) 3) = (dig n (pack x y z) 2)
def v7 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => ¬ v6 m p x y z
def v8 {n : ℕ} (m : ℕ) (_p : ℕ → Pred n) : Pred n := fun x y z => adj m (dig n (pack x y z) 3) (dig n (pack x y z) 2) = true
def v9 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => ¬ v8 m p x y z
def v10 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v7 m p x y z ∧ v9 m p x y z
def v11 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v4 m p x y z ∧ v10 m p x y z
def v12 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y _z => ∃ v : Fin n, v11 m p x y v
def v13 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v5 m p x y z ∨ v12 m p x y z
def v14 {n : ℕ} (_m : ℕ) (_p : ℕ → Pred n) : Pred n := fun x y z => (dig n (pack x y z) 1) = (dig n (pack x y z) 3)
def v15 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v13 m p x y z ∧ v14 m p x y z
def v16 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun _x y z => ∃ v : Fin n, v15 m p v y z
def v17 {n : ℕ} (_m : ℕ) (_p : ℕ → Pred n) : Pred n := fun x y z => (dig n (pack x y z) 2) < (dig n (pack x y z) 1)
def v18 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v13 m p x y z ∧ v17 m p x y z
def v19 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v18 m p x v z
def v20 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => ¬ v19 m p x y z
def v21 {n : ℕ} (_m : ℕ) (_p : ℕ → Pred n) : Pred n := fun x y z => (dig n (pack x y z) 1) < (dig n (pack x y z) 2)
def v22 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v13 m p x y z ∧ v21 m p x y z
def v23 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun _x y z => ∃ v : Fin n, v22 m p v y z
def v24 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => ¬ v23 m p x y z
def v25 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v8 m p x y z ∧ v16 m p x y z
def v26 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y _z => ∃ v : Fin n, v25 m p x y v
def v27 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v13 m p x y z ∧ v26 m p x y z
def v28 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v27 m p x v z
def v29 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v5 m p x y z ∧ v28 m p x y z
def v30 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun _x y z => ∃ v : Fin n, v29 m p v y z
def v31 {n : ℕ} (m : ℕ) (_p : ℕ → Pred n) : Pred n := fun x y z => adj m (dig n (pack x y z) 1) (dig n (pack x y z) 2) = true
def v32 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v13 m p x y z ∧ v31 m p x y z
def v33 {n : ℕ} (_m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => p 44 x y z
def v34 {n : ℕ} (_m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => p 41 x y z
def v35 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v2 m p x y z ∧ v33 m p x y z
def v36 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v35 m p x v z
def v37 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v2 m p x y z ∧ v34 m p x y z
def v38 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v37 m p x v z
def v39 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v25 m p x y z ∧ v36 m p x y z
def v40 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y _z => ∃ v : Fin n, v39 m p x y v
def v41 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v32 m p x y z ∨ v40 m p x y z
def v42 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v25 m p x y z ∧ v38 m p x y z
def v43 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y _z => ∃ v : Fin n, v42 m p x y v
def v44 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v5 m p x y z ∨ v43 m p x y z
def v45 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v5 m p x y z ∧ v41 m p x y z
def v46 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y _z => ∃ v : Fin n, v45 m p x y v
def v47 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v46 m p x v z
def v48 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun _x y z => ∃ v : Fin n, v47 m p v y z
def v49 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v17 m p x y z ∧ v24 m p x y z
def v50 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v49 m p x v z
def v51 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v20 m p x y z ∧ v50 m p x y z
def v52 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v21 m p x y z ∧ v51 m p x y z
def v53 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun _x y z => ∃ v : Fin n, v52 m p v y z
def v54 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v24 m p x y z ∧ v53 m p x y z
def v55 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v17 m p x y z ∧ v54 m p x y z
def v56 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v55 m p x v z
def v57 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v20 m p x y z ∧ v56 m p x y z
def v58 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun _x y z => ∃ v : Fin n, v57 m p v y z
def v59 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v54 m p x v z
def v60 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v24 m p x y z ∧ v30 m p x y z
def v61 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v60 m p x v z
def v62 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v59 m p x y z ∧ v61 m p x y z
def v63 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v20 m p x y z ∧ v28 m p x y z
def v64 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v17 m p x y z ∧ v60 m p x y z
def v65 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x _y z => ∃ v : Fin n, v64 m p x v z
def v66 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v63 m p x y z ∧ v65 m p x y z
def v67 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun _x y z => ∃ v : Fin n, v66 m p v y z
def v68 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v48 m p x y z ∨ v58 m p x y z
def v69 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v62 m p x y z ∨ v68 m p x y z
def v70 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => v67 m p x y z ∨ v69 m p x y z
def v71 {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : Pred n := fun x y z => ¬ v70 m p x y z
def layer {n : ℕ} (m : ℕ) (p : ℕ → Pred n) (l : List (Pred n)) (r : Rule) := l ++ [evalPred m p l r]
theorem layer_cons {n : ℕ} (m : ℕ) (p : ℕ → Pred n) (r : Rule) (rs : List Rule) (l q : List (Pred n))
    (h : layer m p l r = q) : (r::rs).foldl (layer m p) l = rs.foldl (layer m p) q := by
  rw [List.foldl_cons, h]
def slots {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : List (Pred n) := [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p, v63 m p, v64 m p, v65 m p, v66 m p, v67 m p, v68 m p, v69 m p, v70 m p, v71 m p]
def slot {n : ℕ} (m : ℕ) (p : ℕ → Pred n) (i : ℕ) : Pred n := predAt (slots m p) i
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem compiled {n : ℕ} (m : ℕ) (p : ℕ → Pred n) : predRound m rules p = slots m p := by
  change rules.foldl (layer m p) [] = slots m p
  unfold rules
  refine (layer_cons m p (.prev 13) _ _ [v1 m p] rfl).trans ?_
  refine (layer_cons m p (.eq 2 3) _ _ [v1 m p, v2 m p] rfl).trans ?_
  refine (layer_cons m p (.and 1 2) _ _ [v1 m p, v2 m p, v3 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 3) _ _ [v1 m p, v2 m p, v3 m p, v4 m p] rfl).trans ?_
  refine (layer_cons m p (.eq 1 2) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p] rfl).trans ?_
  refine (layer_cons m p (.eq 3 2) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p] rfl).trans ?_
  refine (layer_cons m p (.not 6) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p] rfl).trans ?_
  refine (layer_cons m p (.E 3 2) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p] rfl).trans ?_
  refine (layer_cons m p (.not 8) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p] rfl).trans ?_
  refine (layer_cons m p (.and 7 9) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p] rfl).trans ?_
  refine (layer_cons m p (.and 4 10) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 3 11) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p] rfl).trans ?_
  refine (layer_cons m p (.or 5 12) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p] rfl).trans ?_
  refine (layer_cons m p (.eq 1 3) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p] rfl).trans ?_
  refine (layer_cons m p (.and 13 14) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 1 15) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p] rfl).trans ?_
  refine (layer_cons m p (.lt 2 1) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p] rfl).trans ?_
  refine (layer_cons m p (.and 13 17) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 18) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p] rfl).trans ?_
  refine (layer_cons m p (.not 19) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p] rfl).trans ?_
  refine (layer_cons m p (.lt 1 2) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p] rfl).trans ?_
  refine (layer_cons m p (.and 13 21) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 1 22) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p] rfl).trans ?_
  refine (layer_cons m p (.not 23) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p] rfl).trans ?_
  refine (layer_cons m p (.and 8 16) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 3 25) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p] rfl).trans ?_
  refine (layer_cons m p (.and 13 26) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 27) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p] rfl).trans ?_
  refine (layer_cons m p (.and 5 28) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 1 29) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p] rfl).trans ?_
  refine (layer_cons m p (.E 1 2) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p] rfl).trans ?_
  refine (layer_cons m p (.and 13 31) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p] rfl).trans ?_
  refine (layer_cons m p (.prev 44) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p] rfl).trans ?_
  refine (layer_cons m p (.prev 41) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p] rfl).trans ?_
  refine (layer_cons m p (.and 2 33) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 35) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p] rfl).trans ?_
  refine (layer_cons m p (.and 2 34) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 37) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p] rfl).trans ?_
  refine (layer_cons m p (.and 25 36) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 3 39) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p] rfl).trans ?_
  refine (layer_cons m p (.or 32 40) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p] rfl).trans ?_
  refine (layer_cons m p (.and 25 38) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 3 42) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p] rfl).trans ?_
  refine (layer_cons m p (.or 5 43) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p] rfl).trans ?_
  refine (layer_cons m p (.and 5 41) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 3 45) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 46) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 1 47) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p] rfl).trans ?_
  refine (layer_cons m p (.and 17 24) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 49) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p] rfl).trans ?_
  refine (layer_cons m p (.and 20 50) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p] rfl).trans ?_
  refine (layer_cons m p (.and 21 51) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 1 52) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p] rfl).trans ?_
  refine (layer_cons m p (.and 24 53) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p] rfl).trans ?_
  refine (layer_cons m p (.and 17 54) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 55) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p] rfl).trans ?_
  refine (layer_cons m p (.and 20 56) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 1 57) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 54) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p] rfl).trans ?_
  refine (layer_cons m p (.and 24 30) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 60) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p] rfl).trans ?_
  refine (layer_cons m p (.and 59 61) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p] rfl).trans ?_
  refine (layer_cons m p (.and 20 28) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p, v63 m p] rfl).trans ?_
  refine (layer_cons m p (.and 17 60) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p, v63 m p, v64 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 2 64) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p, v63 m p, v64 m p, v65 m p] rfl).trans ?_
  refine (layer_cons m p (.and 63 65) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p, v63 m p, v64 m p, v65 m p, v66 m p] rfl).trans ?_
  refine (layer_cons m p (.ex 1 66) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p, v63 m p, v64 m p, v65 m p, v66 m p, v67 m p] rfl).trans ?_
  refine (layer_cons m p (.or 48 58) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p, v63 m p, v64 m p, v65 m p, v66 m p, v67 m p, v68 m p] rfl).trans ?_
  refine (layer_cons m p (.or 62 68) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p, v63 m p, v64 m p, v65 m p, v66 m p, v67 m p, v68 m p, v69 m p] rfl).trans ?_
  refine (layer_cons m p (.or 67 69) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p, v63 m p, v64 m p, v65 m p, v66 m p, v67 m p, v68 m p, v69 m p, v70 m p] rfl).trans ?_
  refine (layer_cons m p (.not 70) _ _ [v1 m p, v2 m p, v3 m p, v4 m p, v5 m p, v6 m p, v7 m p, v8 m p, v9 m p, v10 m p, v11 m p, v12 m p, v13 m p, v14 m p, v15 m p, v16 m p, v17 m p, v18 m p, v19 m p, v20 m p, v21 m p, v22 m p, v23 m p, v24 m p, v25 m p, v26 m p, v27 m p, v28 m p, v29 m p, v30 m p, v31 m p, v32 m p, v33 m p, v34 m p, v35 m p, v36 m p, v37 m p, v38 m p, v39 m p, v40 m p, v41 m p, v42 m p, v43 m p, v44 m p, v45 m p, v46 m p, v47 m p, v48 m p, v49 m p, v50 m p, v51 m p, v52 m p, v53 m p, v54 m p, v55 m p, v56 m p, v57 m p, v58 m p, v59 m p, v60 m p, v61 m p, v62 m p, v63 m p, v64 m p, v65 m p, v66 m p, v67 m p, v68 m p, v69 m p, v70 m p, v71 m p] rfl).trans ?_
  rfl
variable {n : ℕ} (m : ℕ) (p : ℕ → Pred n) (x y z : Fin n)

theorem r1 : slot m p 1 x y z ↔ (p 13 x y z) := by
  rfl

theorem r2 : slot m p 2 x y z ↔ (y = z) := by
  change ((dig n (pack x y z) 2) = (dig n (pack x y z) 3)) ↔ _
  simp only [dig2, dig3, Fin.val_inj]

theorem r3 : slot m p 3 x y z ↔ (slot m p 1 x y z ∧ slot m p 2 x y z) := by
  rfl

theorem r4 : slot m p 4 x y z ↔ (∃ v : Fin n, slot m p 3 x v z) := by
  rfl

theorem r5 : slot m p 5 x y z ↔ (x = y) := by
  change ((dig n (pack x y z) 1) = (dig n (pack x y z) 2)) ↔ _
  simp only [dig1, dig2, Fin.val_inj]

theorem r6 : slot m p 6 x y z ↔ (z = y) := by
  change ((dig n (pack x y z) 3) = (dig n (pack x y z) 2)) ↔ _
  simp only [dig3, dig2, Fin.val_inj]

theorem r7 : slot m p 7 x y z ↔ (¬ slot m p 6 x y z) := by
  rfl

theorem r8 : slot m p 8 x y z ↔ (adj m z y = true) := by
  change (adj m (dig n (pack x y z) 3) (dig n (pack x y z) 2) = true) ↔ _
  simp only [dig3, dig2]

theorem r9 : slot m p 9 x y z ↔ (¬ slot m p 8 x y z) := by
  rfl

theorem r10 : slot m p 10 x y z ↔ (slot m p 7 x y z ∧ slot m p 9 x y z) := by
  rfl

theorem r11 : slot m p 11 x y z ↔ (slot m p 4 x y z ∧ slot m p 10 x y z) := by
  rfl

theorem r12 : slot m p 12 x y z ↔ (∃ v : Fin n, slot m p 11 x y v) := by
  rfl

theorem r13 : slot m p 13 x y z ↔ (slot m p 5 x y z ∨ slot m p 12 x y z) := by
  rfl

theorem r14 : slot m p 14 x y z ↔ (x = z) := by
  change ((dig n (pack x y z) 1) = (dig n (pack x y z) 3)) ↔ _
  simp only [dig1, dig3, Fin.val_inj]

theorem r15 : slot m p 15 x y z ↔ (slot m p 13 x y z ∧ slot m p 14 x y z) := by
  rfl

theorem r16 : slot m p 16 x y z ↔ (∃ v : Fin n, slot m p 15 v y z) := by
  rfl

theorem r17 : slot m p 17 x y z ↔ (y < x) := by
  change ((dig n (pack x y z) 2) < (dig n (pack x y z) 1)) ↔ _
  simp only [dig2, dig1]
  rfl

theorem r18 : slot m p 18 x y z ↔ (slot m p 13 x y z ∧ slot m p 17 x y z) := by
  rfl

theorem r19 : slot m p 19 x y z ↔ (∃ v : Fin n, slot m p 18 x v z) := by
  rfl

theorem r20 : slot m p 20 x y z ↔ (¬ slot m p 19 x y z) := by
  rfl

theorem r21 : slot m p 21 x y z ↔ (x < y) := by
  change ((dig n (pack x y z) 1) < (dig n (pack x y z) 2)) ↔ _
  simp only [dig1, dig2]
  rfl

theorem r22 : slot m p 22 x y z ↔ (slot m p 13 x y z ∧ slot m p 21 x y z) := by
  rfl

theorem r23 : slot m p 23 x y z ↔ (∃ v : Fin n, slot m p 22 v y z) := by
  rfl

theorem r24 : slot m p 24 x y z ↔ (¬ slot m p 23 x y z) := by
  rfl

theorem r25 : slot m p 25 x y z ↔ (slot m p 8 x y z ∧ slot m p 16 x y z) := by
  rfl

theorem r26 : slot m p 26 x y z ↔ (∃ v : Fin n, slot m p 25 x y v) := by
  rfl

theorem r27 : slot m p 27 x y z ↔ (slot m p 13 x y z ∧ slot m p 26 x y z) := by
  rfl

theorem r28 : slot m p 28 x y z ↔ (∃ v : Fin n, slot m p 27 x v z) := by
  rfl

theorem r29 : slot m p 29 x y z ↔ (slot m p 5 x y z ∧ slot m p 28 x y z) := by
  rfl

theorem r30 : slot m p 30 x y z ↔ (∃ v : Fin n, slot m p 29 v y z) := by
  rfl

theorem r31 : slot m p 31 x y z ↔ (adj m x y = true) := by
  change (adj m (dig n (pack x y z) 1) (dig n (pack x y z) 2) = true) ↔ _
  simp only [dig1, dig2]

theorem r32 : slot m p 32 x y z ↔ (slot m p 13 x y z ∧ slot m p 31 x y z) := by
  rfl

theorem r33 : slot m p 33 x y z ↔ (p 44 x y z) := by
  rfl

theorem r34 : slot m p 34 x y z ↔ (p 41 x y z) := by
  rfl

theorem r35 : slot m p 35 x y z ↔ (slot m p 2 x y z ∧ slot m p 33 x y z) := by
  rfl

theorem r36 : slot m p 36 x y z ↔ (∃ v : Fin n, slot m p 35 x v z) := by
  rfl

theorem r37 : slot m p 37 x y z ↔ (slot m p 2 x y z ∧ slot m p 34 x y z) := by
  rfl

theorem r38 : slot m p 38 x y z ↔ (∃ v : Fin n, slot m p 37 x v z) := by
  rfl

theorem r39 : slot m p 39 x y z ↔ (slot m p 25 x y z ∧ slot m p 36 x y z) := by
  rfl

theorem r40 : slot m p 40 x y z ↔ (∃ v : Fin n, slot m p 39 x y v) := by
  rfl

theorem r41 : slot m p 41 x y z ↔ (slot m p 32 x y z ∨ slot m p 40 x y z) := by
  rfl

theorem r42 : slot m p 42 x y z ↔ (slot m p 25 x y z ∧ slot m p 38 x y z) := by
  rfl

theorem r43 : slot m p 43 x y z ↔ (∃ v : Fin n, slot m p 42 x y v) := by
  rfl

theorem r44 : slot m p 44 x y z ↔ (slot m p 5 x y z ∨ slot m p 43 x y z) := by
  rfl

theorem r45 : slot m p 45 x y z ↔ (slot m p 5 x y z ∧ slot m p 41 x y z) := by
  rfl

theorem r46 : slot m p 46 x y z ↔ (∃ v : Fin n, slot m p 45 x y v) := by
  rfl

theorem r47 : slot m p 47 x y z ↔ (∃ v : Fin n, slot m p 46 x v z) := by
  rfl

theorem r48 : slot m p 48 x y z ↔ (∃ v : Fin n, slot m p 47 v y z) := by
  rfl

theorem r49 : slot m p 49 x y z ↔ (slot m p 17 x y z ∧ slot m p 24 x y z) := by
  rfl

theorem r50 : slot m p 50 x y z ↔ (∃ v : Fin n, slot m p 49 x v z) := by
  rfl

theorem r51 : slot m p 51 x y z ↔ (slot m p 20 x y z ∧ slot m p 50 x y z) := by
  rfl

theorem r52 : slot m p 52 x y z ↔ (slot m p 21 x y z ∧ slot m p 51 x y z) := by
  rfl

theorem r53 : slot m p 53 x y z ↔ (∃ v : Fin n, slot m p 52 v y z) := by
  rfl

theorem r54 : slot m p 54 x y z ↔ (slot m p 24 x y z ∧ slot m p 53 x y z) := by
  rfl

theorem r55 : slot m p 55 x y z ↔ (slot m p 17 x y z ∧ slot m p 54 x y z) := by
  rfl

theorem r56 : slot m p 56 x y z ↔ (∃ v : Fin n, slot m p 55 x v z) := by
  rfl

theorem r57 : slot m p 57 x y z ↔ (slot m p 20 x y z ∧ slot m p 56 x y z) := by
  rfl

theorem r58 : slot m p 58 x y z ↔ (∃ v : Fin n, slot m p 57 v y z) := by
  rfl

theorem r59 : slot m p 59 x y z ↔ (∃ v : Fin n, slot m p 54 x v z) := by
  rfl

theorem r60 : slot m p 60 x y z ↔ (slot m p 24 x y z ∧ slot m p 30 x y z) := by
  rfl

theorem r61 : slot m p 61 x y z ↔ (∃ v : Fin n, slot m p 60 x v z) := by
  rfl

theorem r62 : slot m p 62 x y z ↔ (slot m p 59 x y z ∧ slot m p 61 x y z) := by
  rfl

theorem r63 : slot m p 63 x y z ↔ (slot m p 20 x y z ∧ slot m p 28 x y z) := by
  rfl

theorem r64 : slot m p 64 x y z ↔ (slot m p 17 x y z ∧ slot m p 60 x y z) := by
  rfl

theorem r65 : slot m p 65 x y z ↔ (∃ v : Fin n, slot m p 64 x v z) := by
  rfl

theorem r66 : slot m p 66 x y z ↔ (slot m p 63 x y z ∧ slot m p 65 x y z) := by
  rfl

theorem r67 : slot m p 67 x y z ↔ (∃ v : Fin n, slot m p 66 v y z) := by
  rfl

theorem r68 : slot m p 68 x y z ↔ (slot m p 48 x y z ∨ slot m p 58 x y z) := by
  rfl

theorem r69 : slot m p 69 x y z ↔ (slot m p 62 x y z ∨ slot m p 68 x y z) := by
  rfl

theorem r70 : slot m p 70 x y z ↔ (slot m p 67 x y z ∨ slot m p 69 x y z) := by
  rfl

theorem r71 : slot m p 71 x y z ↔ (¬ slot m p 70 x y z) := by
  rfl

end PEqualNP.Outside.L_lib_25043_aux.Wiring
namespace PEqualNP.Outside.L_lib_25043_aux.Bridge

open PEqualNP.UniformTemplate
open PEqualNP.Outside.L_lib_25043_aux.Mask PEqualNP.Outside.L_lib_25043_aux.Orbit
open PEqualNP.Outside.L_lib_25043_aux.Parity PEqualNP.Outside.L_lib_25043_aux.Wiring PEqualNP.Outside.L_lib_25043_aux.Counts

def Aligned {n : ℕ} (p : ℕ → Pred n) (s : State n) : Prop :=
  (∀ x y z, p 13 x y z ↔ ((0 : Fin 3), x, y) ∈ s) ∧
  (∀ x y z, p 41 x y z ↔ ((1 : Fin 3), x, y) ∈ s) ∧
  (∀ x y z, p 44 x y z ↔ ((2 : Fin 3), x, y) ∈ s)

variable {n m : ℕ} {p : ℕ → Pred n} {s : State n}

theorem s13 (h : Aligned p s) (x y z : Fin n) : slot m p 13 x y z ↔ nextJoin m s x y := by
  simp [r13, r5, r12, r11, r4, r3, r1, r2, r10, r7, r6, r9, r8, h.1, nextJoin]

theorem s16 (h : Aligned p s) (x y z : Fin n) : slot m p 16 x y z ↔ nextJoin m s z y := by
  simp [r16, r15, r14, s13 h]

theorem s25 (h : Aligned p s) (x y z : Fin n) : slot m p 25 x y z ↔ edgeIn m s z y := by
  simp [r25, r8, s16 h, edgeIn, and_comm]

theorem s41 (h : Aligned p s) (x y z : Fin n) : slot m p 41 x y z ↔ nextOdd m s x y := by
  simp [r41, r32, r31, s13 h, r40, r39, s25 h, r36, r35, r2, r33, h.2.2, nextOdd, edgeIn, and_comm]

theorem s44 (h : Aligned p s) (x y z : Fin n) : slot m p 44 x y z ↔ nextEven m s x y := by
  simp [r44, r5, r43, r42, s25 h, r38, r37, r2, r34, h.2.1, nextEven, and_comm]

def read {n : ℕ} (l : List ℕ) (i : ℕ) : Pred n := holds (getRel l i)

theorem oneRound (l : List ℕ) (i : ℕ) (x y z : Fin n) :
    read (round n 3 m rules l) i x y z ↔ slot m (read l) i x y z := by
  have h := round_matches (n := n) (m := m) l (read l) (fun _ _ _ _ => Iff.rfl) rules valid i x y z
  rw [compiled] at h
  exact h

theorem aligned_round (l : List ℕ) (h : Aligned (read l) s) :
    Aligned (read (round n 3 m rules l)) (update m s) :=
  ⟨fun x y z => (oneRound l 13 x y z).trans ((s13 h x y z).trans (join_mem s x y).symm),
   fun x y z => (oneRound l 41 x y z).trans ((s41 h x y z).trans (odd_mem s x y).symm),
   fun x y z => (oneRound l 44 x y z).trans ((s44 h x y z).trans (even_mem s x y).symm)⟩

def start := rules.map fun _ => (0 : ℕ)

theorem aligned_start : Aligned (n := n) (read start) ∅ := by
  have a : getRel start 13 = 0 := by rfl
  have b : getRel start 41 = 0 := by rfl
  have c : getRel start 44 = 0 := by rfl
  simp [Aligned, read, holds, a, b, c]

theorem iter_last (n m : ℕ) (rs : List Rule) (k : ℕ) :
    ∀ l, iter n 3 m rs (k+1) l = round n 3 m rs (iter n 3 m rs k l) := by
  induction k with
  | zero => intro l; rfl
  | succ k ih => intro l; exact ih (round n 3 m rs l)

theorem aligned_iter (n m k : ℕ) : Aligned (read (iter n 3 m rules k start)) (orbit n m k) := by
  induction k with
  | zero => exact aligned_start
  | succ k ih => rw [iter_last]; exact aligned_round _ ih

end PEqualNP.Outside.L_lib_25043_aux.Bridge
namespace PEqualNP.Outside.L_lib_25043_aux.Bound

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25043_aux.Mask

def Small (N w : ℕ) : Prop := ∀ t : ℕ, N ≤ t → w.testBit t = false
def ListSmall (N : ℕ) (l : List ℕ) := ∀ w ∈ l, Small N w

theorem zero_small (N : ℕ) : Small N 0 := by simp [Small]

theorem mask_small (N : ℕ) (p : ℕ → Bool) : Small N (maskOf N p) := by
  intro t ht
  cases h : (maskOf N p).testBit t with
  | false => rfl
  | true => have := ((mask_bit N p t).mp h).1; omega

theorem get_small {N : ℕ} (l : List ℕ) (h : ListSmall N l) (i : ℕ) : Small N (getRel l i) := by
  unfold getRel
  generalize i-1=k
  induction l generalizing k with
  | nil => simpa [List.getD] using zero_small N
  | cons a rest ih =>
    cases k with
    | zero => exact h a (by simp)
    | succ k => exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) k

theorem eval_small {n m : ℕ} (prev cur : List ℕ) (hp : ListSmall (n^3) prev) (hc : ListSmall (n^3) cur)
    (r : Rule) : Small (n^3) (evalRule n 3 m prev cur r) := by
  cases r with
  | E a b | eq a b | lt a b | ex a b => exact mask_small _ _
  | prev i => exact get_small prev hp i
  | and i j =>
    intro t ht
    simp [evalRule, get_small cur hc i t ht]
  | or i j =>
    intro t ht
    simp [evalRule, get_small cur hc i t ht, get_small cur hc j t ht]
  | not i =>
    intro t ht
    simp [evalRule, get_small cur hc i t ht, Nat.not_lt_of_le ht]

theorem fold_small {n m : ℕ} (prev : List ℕ) (hp : ListSmall (n^3) prev) (rs : List Rule)
    (cur : List ℕ) (hc : ListSmall (n^3) cur) :
    ListSmall (n^3) (rs.foldl (fun l r => l ++ [evalRule n 3 m prev l r]) cur) := by
  induction rs generalizing cur with
  | nil => exact hc
  | cons r rs ih =>
    apply ih
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hc w hw
    · have he := List.mem_singleton.mp hw
      subst w
      exact eval_small prev cur hp hc r

theorem iter_small (n m : ℕ) (rs : List Rule) (k : ℕ) :
    ∀ l, ListSmall (n^3) l → ListSmall (n^3) (iter n 3 m rs k l) := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro l h
    exact ih _ (fold_small l h rs [] (by simp [ListSmall]))

theorem full_iff {n w : ℕ} (hn : 0 < n) (hb : Small (n^3) w) :
    w = 2^(n^3)-1 ↔ ∀ x y z : Fin n, holds w x y z := by
  constructor
  · rintro rfl x y z
    simp [holds, pack_lt]
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t<n^3
    · obtain ⟨x,y,z,he⟩ := pack_onto hn ht
      subst t
      simpa only [holds, Nat.testBit_two_pow_sub_one, decide_eq_true (pack_lt x y z)] using hall x y z
    · simp [Nat.testBit_two_pow_sub_one, ht, hb t (by omega)]

end PEqualNP.Outside.L_lib_25043_aux.Bound
namespace PEqualNP.Outside.L_lib_25043_aux.Result

open PEqualNP.UniformTemplate
open PEqualNP.Outside.L_lib_25043_aux.Mask PEqualNP.Outside.L_lib_25043_aux.Orbit PEqualNP.Outside.L_lib_25043_aux.Parity
open PEqualNP.Outside.L_lib_25043_aux.Wiring PEqualNP.Outside.L_lib_25043_aux.Counts
open PEqualNP.Outside.L_lib_25043_aux.Bridge PEqualNP.Outside.L_lib_25043_aux.Bound

def Rep (n m x : ℕ) : Prop := ∀ u : ℕ, u < x → ¬ conn n m u x
def HE (n m x : ℕ) : Prop := ∃ u v : ℕ, u < n ∧ v < n ∧ conn n m x u ∧ conn n m x v ∧ adj m u v = true
def Color (n m : ℕ) : Prop := ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → conn n m u v → adj m u v = true → c u ≠ c v
def Four (n m : ℕ) : Prop := ∃ a b d e : ℕ, e < d ∧ d < b ∧ b < a ∧ a < n ∧ Rep n m a ∧ Rep n m b ∧ Rep n m d ∧ Rep n m e
def ThreeEdge (n m : ℕ) : Prop := ∃ a b d e : ℕ, d < b ∧ b < a ∧ a < n ∧ e < n ∧ Rep n m a ∧ Rep n m b ∧ Rep n m d ∧ Rep n m e ∧ HE n m e
def TwoEdge (n m : ℕ) : Prop := ∃ a b : ℕ, b < a ∧ a < n ∧ Rep n m a ∧ Rep n m b ∧ HE n m a ∧ HE n m b
def Good (n m : ℕ) : Prop := Color n m ∧ ¬ Four n m ∧ ¬ ThreeEdge n m ∧ ¬ TwoEdge n m

variable {n m : ℕ} {p : ℕ → Pred n} {s : State n}

theorem transConn {u v w : ℕ} (hu : conn n m u v) (hv : conn n m v w) : conn n m u w :=
  fun S hs hk => hv S (hu S hs hk) hk

theorem jfix (hf : update m s = s) (hs : Sound m s) (x y : Fin n) : nextJoin m s x y ↔ conn n m x y := by
  have h := (join_mem (m := m) s x y).symm
  rw [hf] at h
  exact h.trans (fixed_join hf hs x y)

theorem j13 (h : Aligned p s) (hf : update m s = s) (hs : Sound m s) (x y z : Fin n) :
    slot m p 13 x y z ↔ conn n m x y := (s13 h x y z).trans (jfix hf hs x y)

theorem leader20 (h : Aligned p s) (hf : update m s = s) (hs : Sound m s) (x y z : Fin n) :
    slot m p 20 x y z ↔ Rep n m x := by
  simp only [r20,r19,r18,r17,j13 h hf hs]
  constructor
  · intro hx u hu hc
    let a : Fin n := ⟨u, Nat.lt_trans hu x.isLt⟩
    exact hx ⟨a,conn_symm hc,hu⟩
  · rintro hx ⟨v,hv,hle⟩
    exact hx v hle (conn_symm hv)

theorem leader24 (h : Aligned p s) (hf : update m s = s) (hs : Sound m s) (x y z : Fin n) :
    slot m p 24 x y z ↔ Rep n m y := by
  simp only [r24,r23,r22,r21,j13 h hf hs]
  constructor
  · intro hy u hu hc
    let a : Fin n := ⟨u, Nat.lt_trans hu y.isLt⟩
    exact hy ⟨a,hc,hu⟩
  · rintro hy ⟨v,hv,hle⟩
    exact hy v hle hv

theorem edge28 (h : Aligned p s) (hf : update m s = s) (hs : Sound m s) (x y z : Fin n) :
    slot m p 28 x y z ↔ HE n m x := by
  simp only [r28,r27,j13 h hf hs,r26,s25 h,edgeIn,jfix hf hs]
  constructor
  · rintro ⟨a, hxa, b, hba, hb⟩
    exact ⟨b,a,b.isLt,a.isLt,transConn hxa (conn_symm hba),hxa,hb⟩
  · rintro ⟨u,v,hu,hv,cxu,cxv,he⟩
    exact ⟨⟨v,hv⟩,cxv,⟨u,hu⟩,transConn (conn_symm cxu) cxv,he⟩

theorem edge30 (h : Aligned p s) (hf : update m s = s) (hs : Sound m s) (x y z : Fin n) :
    slot m p 30 x y z ↔ HE n m y := by
  simp [r30,r29,r5,edge28 h hf hs]

theorem mark48 (h : Aligned p s) (hf : update m s = s) (x y z : Fin n) :
    slot m p 48 x y z ↔ ∃ u : Fin n, ((1 : Fin 3), u, u) ∈ s := by
  letI : Nonempty (Fin n) := ⟨x⟩
  have ho (a b c : Fin n) : slot m p 41 a b c ↔ ((1 : Fin 3),a,b) ∈ s := by
    have hodd := (odd_mem (m := m) s a b).symm
    rw [hf] at hodd
    exact (s41 h a b c).trans hodd
  simp [r48,r47,r46,r45,r5,ho]

theorem four58 (h : Aligned p s) (hf : update m s = s) (hs : Sound m s) (x y z : Fin n) :
    slot m p 58 x y z ↔ Four n m := by
  simpa only [r58,r57,leader20 h hf hs,r56,r55,r17,r54,leader24 h hf hs,r53,r52,r21,r51,r50,r49,
    Fin.exists_iff,Fin.mk_lt_mk,exists_prop,before,second,Four,and_assoc] using count58 n (Rep n m)

theorem three62 (h : Aligned p s) (hf : update m s = s) (hs : Sound m s) (x y z : Fin n) :
    slot m p 62 x y z ↔ ThreeEdge n m := by
  simpa only [r62,r59,r54,leader24 h hf hs,r53,r52,r21,r51,leader20 h hf hs,r50,r49,r17,
    r61,r60,edge30 h hf hs,Fin.exists_iff,Fin.mk_lt_mk,exists_prop,before,second,ThreeEdge,and_assoc] using
    count62 n (Rep n m) (HE n m)

theorem two67 (h : Aligned p s) (hf : update m s = s) (hs : Sound m s) (x y z : Fin n) :
    slot m p 67 x y z ↔ TwoEdge n m := by
  simpa only [r67,r66,r63,leader20 h hf hs,edge28 h hf hs,r65,r64,r17,r60,leader24 h hf hs,edge30 h hf hs,
    Fin.exists_iff,Fin.mk_lt_mk,exists_prop,TwoEdge,and_assoc] using count67 n (Rep n m) (HE n m)

theorem last_slot (h : Aligned p s) (hf : update m s = s) (hs : Sound m s) (x y z : Fin n) :
    slot m p 71 x y z ↔ Good n m := by
  have hcol : Color n m ↔ ¬ ∃ u : Fin n, ((1 : Fin 3),u,u) ∈ s := fixed_coloring hf hs
  simp only [r71,r70,r69,r68,mark48 h hf,four58 h hf hs,three62 h hf hs,two67 h hf hs,not_or,← hcol,Good]
  tauto

theorem main (n m : ℕ) (hn : 1 ≤ n) : answer n 3 m rules = true ↔ Good n m := by
  let k := 71*n^3-1
  let s := orbit n m k
  let l := iter n 3 m rules k start
  let w := getRel (round n 3 m rules l) 71
  have align : Aligned (read l) s := aligned_iter n m k
  have fixed : update m s = s := orbit_is_fixed n m hn
  have snd : Sound m s := orbit_sound n m k
  have endClock : 71*n^3 = k+1 := by
    have h := PEqualNP.Outside.L_lib_25043_aux.Clock.clock_room n hn
    dsimp [k]
    omega
  have aw : answer n 3 m rules = (w == 2^(n^3)-1) := by
    unfold answer
    rw [ruleCount,endClock,iter_last]
    rfl
  have small0 : ListSmall (n^3) start := by simp [start,ListSmall,zero_small]
  have sb : Small (n^3) w := get_small _ (fold_small l (iter_small n m rules k start small0) rules []
    (by simp [ListSmall])) 71
  rw [aw, beq_iff_eq, full_iff hn sb]
  have each (x y z : Fin n) : holds w x y z ↔ Good n m :=
    (oneRound (m := m) l 71 x y z).trans (last_slot align fixed snd x y z)
  let v : Fin n := ⟨0,hn⟩
  exact ⟨fun h => (each v v v).mp (h v v v),fun h x y z => (each x y z).mpr h⟩

end PEqualNP.Outside.L_lib_25043_aux.Result

theorem PEqualNP.Outside.L_lib_25043 : (∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 13, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 2 3, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.and 4 10, PEqualNP.UniformTemplate.Rule.ex 3 11, PEqualNP.UniformTemplate.Rule.or 5 12, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 13 14, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 13 17, PEqualNP.UniformTemplate.Rule.ex 2 18, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 13 21, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 3 25, PEqualNP.UniformTemplate.Rule.and 13 26, PEqualNP.UniformTemplate.Rule.ex 2 27, PEqualNP.UniformTemplate.Rule.and 5 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 13 31, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 41, PEqualNP.UniformTemplate.Rule.and 2 33, PEqualNP.UniformTemplate.Rule.ex 2 35, PEqualNP.UniformTemplate.Rule.and 2 34, PEqualNP.UniformTemplate.Rule.ex 2 37, PEqualNP.UniformTemplate.Rule.and 25 36, PEqualNP.UniformTemplate.Rule.ex 3 39, PEqualNP.UniformTemplate.Rule.or 32 40, PEqualNP.UniformTemplate.Rule.and 25 38, PEqualNP.UniformTemplate.Rule.ex 3 42, PEqualNP.UniformTemplate.Rule.or 5 43, PEqualNP.UniformTemplate.Rule.and 5 41, PEqualNP.UniformTemplate.Rule.ex 3 45, PEqualNP.UniformTemplate.Rule.ex 2 46, PEqualNP.UniformTemplate.Rule.ex 1 47, PEqualNP.UniformTemplate.Rule.and 17 24, PEqualNP.UniformTemplate.Rule.ex 2 49, PEqualNP.UniformTemplate.Rule.and 20 50, PEqualNP.UniformTemplate.Rule.and 21 51, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 24 53, PEqualNP.UniformTemplate.Rule.and 17 54, PEqualNP.UniformTemplate.Rule.ex 2 55, PEqualNP.UniformTemplate.Rule.and 20 56, PEqualNP.UniformTemplate.Rule.ex 1 57, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.and 24 30, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 59 61, PEqualNP.UniformTemplate.Rule.and 20 28, PEqualNP.UniformTemplate.Rule.and 17 60, PEqualNP.UniformTemplate.Rule.ex 2 64, PEqualNP.UniformTemplate.Rule.and 63 65, PEqualNP.UniformTemplate.Rule.ex 1 66, PEqualNP.UniformTemplate.Rule.or 48 58, PEqualNP.UniformTemplate.Rule.or 62 68, PEqualNP.UniformTemplate.Rule.or 67 69, PEqualNP.UniformTemplate.Rule.not 70]
  let conn : ℕ → ℕ → Prop := fun x y => ∀ S : ℕ → Bool, S x = true →
    (∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v → PEqualNP.UniformTemplate.adj m u v = false → S v = true) → S y = true
  let rep : ℕ → Prop := fun x => ∀ u : ℕ, u < x → ¬ conn u x
  let he : ℕ → Prop := fun x => ∃ u v : ℕ, u < n ∧ v < n ∧ conn x u ∧ conn x v ∧ PEqualNP.UniformTemplate.adj m u v = true
  PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
    ((∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → conn u v → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) ∧
    ¬ (∃ a b d e : ℕ, e < d ∧ d < b ∧ b < a ∧ a < n ∧ rep a ∧ rep b ∧ rep d ∧ rep e) ∧
    ¬ (∃ a b d e : ℕ, d < b ∧ b < a ∧ a < n ∧ e < n ∧ rep a ∧ rep b ∧ rep d ∧ rep e ∧ he e) ∧
    ¬ (∃ a b : ℕ, b < a ∧ a < n ∧ rep a ∧ rep b ∧ he a ∧ he b)))) := by
  intro n m hn T cn rep he
  exact ⟨PEqualNP.Outside.L_lib_25043_aux.Counts.wellFormed, PEqualNP.Outside.L_lib_25043_aux.Result.main n m hn⟩
