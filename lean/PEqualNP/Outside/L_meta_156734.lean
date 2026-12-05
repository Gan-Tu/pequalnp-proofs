import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156734 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18299626488711173461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [6, 9]⟩], 10⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
