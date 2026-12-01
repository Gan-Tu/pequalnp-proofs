import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_123365 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [4, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
