import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155703 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321566000275979002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [0, 10]⟩], 11⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
