import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120176 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20352099 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
