import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_123363 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618281 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.not, [8]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
