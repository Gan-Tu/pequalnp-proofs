import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_124654 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559277 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [5, 15]⟩], 16⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
