import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070286947123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [6, 9]⟩], 10⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
