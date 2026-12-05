import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169497 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659513002106593280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
