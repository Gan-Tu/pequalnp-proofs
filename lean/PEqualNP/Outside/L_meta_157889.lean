import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157889 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293595037586390911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
