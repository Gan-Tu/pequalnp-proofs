import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_124648 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559267 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
