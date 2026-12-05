import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166367 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649520004464776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [12, 4]⟩], 13⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
