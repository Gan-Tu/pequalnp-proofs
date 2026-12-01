import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_124642 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497870 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [11, 13]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
