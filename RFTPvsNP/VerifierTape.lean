  have hFinalAbsent : final.coreMarkersAbsent M := by
    have hAbsentRun :=
      VerifierConfiguration.run_fromInitial_setDataOrigin_coreMarkersAbsent
        M (2 * encoded.length + input.length + 2) encoded
        (by rw [hFinalRun]; exact hFinalPhase)
    rw [← hFinalRun]
    exact hAbsentRun
  exact ⟨final, hFinalRun, hFinalPhase, hFinalHead, hFinalAbsent⟩