import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157849 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214294651135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
