import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153015 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674714282623146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [7, 10]⟩], 11⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
