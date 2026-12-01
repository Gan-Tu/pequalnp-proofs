import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_124656 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561127 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
