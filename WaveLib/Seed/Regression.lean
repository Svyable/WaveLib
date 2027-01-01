/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Authors: Sven Hardy Benson
-/
module

public import WaveLib
import WaveLib.Seed.RobustDriftRegression

/-! Small exact smoke tests; the 100 broader contributor proof tasks remain open. -/

@[expose] public section

namespace WaveLib.SeedRegression

example : Sampling.delay 2 (fun n => (n : ℝ)) 1 = 0 := by
  norm_num [Sampling.delay]

example : Waveforms.rectPulse 2 3 4 = 1 := by
  norm_num [Waveforms.rectPulse]

example : Metrics.sampleEnergy (fun _ : Fin 0 => (2 : ℝ)) = 0 := by
  simp [Metrics.sampleEnergy]

example : FIR.tapDCGain (fun _ : Fin 0 => (1 : ℝ)) = 0 := by
  simp [FIR.tapDCGain]

example (a : ℝ) (x : ℕ → ℝ) (initial : ℝ) :
    Recurrence.realOnePole a x initial 0 = initial := rfl

example : Frequency.angularFrequency 0 = 0 := by
  simp [Frequency.angularFrequency]

example : Spectrum.rectWindow (0 : Fin 1) = 1 := rfl

example : Quantization.uniformLevels 3 = 8 := by decide

example : Channels.linkMarginDb 10 2 3 9 = 0 := by
  norm_num [Channels.linkMarginDb]

example (x : ℕ → ℝ) : Verification.cascade [] x = x := rfl

end WaveLib.SeedRegression
