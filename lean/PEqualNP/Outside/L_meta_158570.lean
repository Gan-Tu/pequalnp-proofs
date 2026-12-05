import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967646207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩], 11⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
