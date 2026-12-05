import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167477 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (43688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
