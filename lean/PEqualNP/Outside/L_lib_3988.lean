import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Outside.L_lib_3988_aux
def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 24, 28, 40, 44, 56, 60, 67, 71, 83, 87, 99, 103, 113, 115, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
def bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
def InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
noncomputable def hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
def row (v : Nat) (i : Fin 7) : Bool := v.testBit i.val
theorem combine (R : Finset (Fin 7 → Bool)) (u v w y : Fin 7 → Bool)
    (hu : u ∈ R) (hv : v ∈ R) (hw : w ∈ R)
    (h : ∀ i, -bit 3 (u i) + bit 3 (v i) + bit 3 (w i) = bit 3 (y i)) :
    InHull 3 R y := by
  classical
  refine ⟨fun p => (if p = u then (-1 : ZMod 3) else 0) +
    (if p = v then 1 else 0) + (if p = w then 1 else 0), ?_, ?_⟩
  · simp [Finset.sum_add_distrib, hu, hv, hw]
  · intro i
    simpa [add_mul, ite_mul, Finset.sum_add_distrib, hu, hv, hw] using h i
theorem memA : row 0 ∈ rel := by decide +kernel
theorem memB : row 1 ∈ rel := by decide +kernel
theorem memC : row 8 ∈ rel := by decide +kernel
theorem missing : row 9 ∉ rel := by decide +kernel
theorem coords : ∀ i, -bit 3 (row 0 i) + bit 3 (row 1 i) + bit 3 (row 8 i) = bit 3 (row 9 i) := by decide +kernel
theorem different : hull 3 rel ≠ rel := by
  classical
  intro eq
  have inside : row 9 ∈ hull 3 rel :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, combine rel _ _ _ _ memA memB memC coords⟩
  rw [eq] at inside
  exact missing inside
end PEqualNP.Outside.L_lib_3988_aux

theorem PEqualNP.Outside.L_lib_3988 : (
  ¬ (
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 24, 28, 40, 44, 56, 60, 67, 71, 83, 87, 99, 103, 113, 115, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel)) := by
  exact PEqualNP.Outside.L_lib_3988_aux.different
