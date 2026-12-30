import FormalChem.SpectroscopyAndPhotochemistry.PulseTiming
import Recovery
import Refocusing

/-! Cross-project integration test compiled with the FormalChem pin. -/
namespace NMR.Integration
open FormalChem.SpectroscopyAndPhotochemistry.PulseTiming

theorem physical_step (q d : ℝ) (ds : List ℝ) :
    energy q (d :: ds) = (∫ t in (0 : ℝ)..d, (q + t)^2) +
      energy (NMR.Refocusing.reflect q d) ds := by
  rw [energy, NMR.Refocusing.segment_integral, NMR.Refocusing.reflect]

theorem paired_echo (a b K A R T D u v ε : ℝ) (xs ys : List ℝ)
    (tx : total a xs = T) (ty : total b ys = T) (hA : 0 < A)
    (hK : 0 < K) (hg : geometry b ys < geometry a xs)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    |WaveLib.NMR.estimate
      (Real.log (A * Real.exp (-R * total a xs - D * (K * geometry a xs))) + u)
      (Real.log (A * Real.exp (-R * total b ys - D * (K * geometry b ys))) + v)
      (K * geometry a xs) (K * geometry b ys) - D| ≤
      2 * ε / (K * geometry a xs - K * geometry b ys) := by
  rw [tx, ty, WaveLib.NMR.log_signal _ _ _ _ _ hA,
    WaveLib.NMR.log_signal _ _ _ _ _ hA]
  exact WaveLib.NMR.robust _ _ _ _ _ _ _ (mul_lt_mul_of_pos_left hg hK) hu hv

end NMR.Integration
