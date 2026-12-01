import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120054 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326759 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [5, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
