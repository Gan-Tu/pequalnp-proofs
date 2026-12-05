import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872222596056702815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
