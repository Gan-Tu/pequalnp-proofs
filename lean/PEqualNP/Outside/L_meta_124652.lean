import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_124652 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559276 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [17]⟩, ⟨.and, [16, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
