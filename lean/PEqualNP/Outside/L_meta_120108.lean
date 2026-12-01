import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120108 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398305 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
