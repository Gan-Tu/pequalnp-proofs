import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_124628 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160871 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.not, [13]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
