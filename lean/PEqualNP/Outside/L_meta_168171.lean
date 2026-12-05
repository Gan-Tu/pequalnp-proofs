import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168171 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9991798725601263616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [0, 9]⟩], 10⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
