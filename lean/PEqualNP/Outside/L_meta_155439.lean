import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16348667130539024930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [7, 9]⟩], 10⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
  · decide +kernel
