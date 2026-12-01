import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_124650 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559270 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [17]⟩, ⟨.and, [16, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
