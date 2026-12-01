import PEqualNP.Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_4926 :
  (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 6, 7, 9, 10, 11, 17, 18, 21, 22, 29, 30, 33, 34, 35, 42, 43, 49, 50, 77, 78, 84, 85, 92, 93, 94, 97, 98, 105, 106, 109, 110, 116, 117, 118, 120, 121, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel)) := by
  intro h
  dsimp only at h
  have h1 := Finset.ext_iff.mp h ![false, false, false, false, false, false, false]
  have hx := h1.mpr ((@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    ⟨Finset.mem_univ _, (fun p => if p = ![true, false, false, false, false, false, false] then 1 else if p = ![false, true, false, false, false, false, false] then 1 else if p = ![true, true, false, false, false, false, false] then 1 else 0 : (Fin 7 → Bool) → ZMod 2), by decide +kernel, by decide +kernel⟩)
  revert hx
  decide +kernel
