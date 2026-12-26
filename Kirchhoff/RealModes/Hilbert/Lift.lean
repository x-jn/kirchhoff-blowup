module

public import Kirchhoff.RealModes.Hilbert.Powers
public import Kirchhoff.RealModes.Hilbert.Series

@[expose] public section

/-!
# Reconstruction on a selected orthonormal system

The powers of the physical frequency are estimated using both sides of the
counting bound. Thus even negative powers can be handled on this subspace,
irrespective of spectrum close to zero on its orthogonal complement.
-/

noncomputable section

namespace Kirchhoff.RealModes.Hilbert

open Set Filter TimeJet
open scoped Topology ContDiff InnerProductSpace

variable {ν : ℕ → ℝ} (o : Orbit ν) {T : ℝ} {f g : ℝ → ℕ → ℝ}

include o in
theorem power_bound (s : ℝ) : ∃ C ≥ 0, ∃ j : ℕ, ∀ n, |ν n ^ (2 * s)| ≤ C * freq n ^ j := by
  obtain ⟨c, hc, C, hC, h⟩ := o.bounds
  rcases le_total 0 (2 * s) with hs | hs
  · obtain ⟨j, hj⟩ := exists_nat_ge (2 * s)
    refine ⟨C ^ (2 * s), Real.rpow_nonneg hC.le _, j, fun n => ?_⟩
    rw [abs_of_pos (Real.rpow_pos_of_pos (o.pos_freq n) _)]
    refine (Real.rpow_le_rpow (o.pos_freq n).le (h n).2 hs).trans ?_
    rw [Real.mul_rpow hC.le (show 0 ≤ freq n by unfold freq; positivity), ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by simp [freq]) hj) (Real.rpow_nonneg hC.le _)
  · refine ⟨c ^ (2 * s), Real.rpow_nonneg hc.le _, 0, fun n => ?_⟩
    rw [abs_of_pos (Real.rpow_pos_of_pos (o.pos_freq n) _), pow_zero, mul_one]
    exact Real.rpow_le_rpow_of_nonpos hc
      ((le_mul_of_one_le_right hc.le (by simp [freq])).trans (h n).1) hs

include o in
theorem rapid_power (hf : RapidOn T f) (s : ℝ) :
    RapidOn T (fun t n => ν n ^ (2 * s) * f t n) := by
  obtain ⟨_, hC, _, h⟩ := power_bound o s
  exact hf.mul_weight hC h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : ℕ → E}

def spectralSeries (e : ℕ → E) (ν c : ℕ → ℝ) (s : ℝ) : E :=
  series e (fun n => ν n ^ (2 * s) * c n)

@[simp] theorem spectral_zero (e : ℕ → E) (ν c : ℕ → ℝ) :
    spectralSeries e ν c 0 = series e c := by
  simp [spectralSeries]

include o in
theorem spectral_half (e : ℕ → E) (x : ℕ → ℝ) :
    spectralSeries e ν (fun n => x n / ν n) (1/2) = series e x := by
  unfold spectralSeries
  congr 1
  funext n
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
    mul_div_cancel₀ _ (o.pos_freq n).ne']

variable [CompleteSpace E] (he : Orthonormal ℝ e)

include o he

theorem spectral_smooth (hf : ∀ k, Jet T k f) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun t => spectralSeries e ν (f t) s) (Ico 0 T) := by
  obtain ⟨_, hC, _, h⟩ := power_bound o s
  exact series_smooth he fun k => (hf k).mul_weight hC h

theorem spectral_deriv (hf : RapidOn T f) (hg : RapidOn T g) (hd : Derives T f g)
    (s t : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => spectralSeries e ν (f r) s)
      (spectralSeries e ν (g t) s) (Ici 0) t :=
  series_deriv he (rapid_power o hf s) (rapid_power o hg s)
    (fun r hr n => (hd r hr n).const_mul _) t ht

theorem spectral_in_span (hf : RapidOn T f) (s : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    spectralSeries e ν (f t) s ∈ (Submodule.span ℝ (range e)).topologicalClosure :=
  series_in_span he ((rapid_power o hf s).square.summable ht)

/-- The first identity is the closed spectral graph. The second is the
recursion under the given operator, in the ambient space. -/
theorem spectral_powers {A : E →ₗ.[ℝ] E} (hA : IsSelfAdjoint A)
    (heig : ∀ i, (e i, (ν i)^2 • e i) ∈ A.graph)
    (hf : RapidOn T f) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Powers A (spectralSeries e ν (f t)) := by
  constructor
  · intro s
    rw [spectral_zero]
    exact HasPower.of_series o.pos_freq heig (series_hasSum he (hf.square.summable ht))
      (series_hasSum he ((rapid_power o hf s).square.summable ht))
  · intro s
    apply HasPower.one _ hA
    refine HasPower.of_series o.pos_freq heig
      (series_hasSum he ((rapid_power o hf s).square.summable ht)) ?_
    refine (series_hasSum he ((rapid_power o hf (s+1)).square.summable ht)).congr_fun ?_
    intro n
    rw [← mul_assoc, ← Real.rpow_add (o.pos_freq n), mul_add, add_comm]

/-- Evaluation of the two powers at the same time gives the physical
moment, including the displacement's extra half power. -/
theorem spectral_moment (hf : RapidOn T f) (hg : RapidOn T g)
    (σ : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖spectralSeries e ν (fun n => f t n / ν n) (1/2 + σ)‖ ^ 2 +
      ‖spectralSeries e ν (g t) σ‖ ^ 2 = Moment ν σ (f t) (g t) := by
  have hu := (rapid_power o (o.rapid_div_freq hf) (1/2 + σ)).square.summable ht
  have hv := (rapid_power o hg σ).square.summable ht
  unfold spectralSeries
  rw [series_norm_sq he hu, series_norm_sq he hv, ← hu.tsum_add hv]
  refine tsum_congr fun n => ?_
  have hp := o.pos_freq n
  rw [show (2 : ℝ) * (1/2 + σ) = 2 * σ + 1 by ring, Real.rpow_add hp,
    Real.rpow_one, mul_assoc, mul_div_cancel₀ _ hp.ne',
    show 4 * σ = 2 * σ + 2 * σ by ring, Real.rpow_add hp]
  ring

end Kirchhoff.RealModes.Hilbert
