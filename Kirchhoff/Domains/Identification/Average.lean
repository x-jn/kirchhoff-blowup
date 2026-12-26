module

public import Kirchhoff.Domains.Embedding.Definitions
import Kirchhoff.Domains.Mollifier.Pairing
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Identification of the local averages

Lebesgue differentiation applies to the zero extension. A fixed compact
kernel can be supported away from the origin, and its mass can be zero.
A ball containing its support controls the error by a constant multiple
of the oscillation average over that ball at the current scale.
-/

noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Filter Function Set Metric Measure
open scoped Topology

variable {d : ℕ} {Ω : Set (Space d)}

namespace Kernel

private theorem mass_scaled (φ : Kernel d) {s : ℝ} (hs : 0 < s) (x : Space d) :
    (∫ y, φ.scaled s x y) = ∫ y, φ.f y := by
  unfold scaled
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => φ.f (s⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume φ.f hs.le, finrank_euclideanSpace_fin,
    smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ hs.ne')]

private theorem support_scaled (φ : Kernel d) {R s : ℝ} (hs : 0 < s)
    (hR : tsupport φ.f ⊆ closedBall 0 R) (x : Space d) :
    support (φ.scaled s x) ⊆ closedBall x (s * R) := by
  intro y hy
  have hh : s⁻¹ • (y - x) ∈ support φ.f := by
    intro hh
    apply hy
    rw [scaled, hh, mul_zero]
  have := mem_closedBall.mp (hR (subset_tsupport _ hh))
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
    inv_mul_le_iff₀ hs] at this
  rwa [mem_closedBall, dist_eq_norm]

private theorem bound_scaled (φ : Kernel d) {M R s : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hM : ∀ z, ‖φ.f z‖ ≤ M) (x y : Space d) :
    ‖φ.scaled s x y‖ ≤ (M * R ^ d * volume.real (ball (0 : Space d) 1)) /
      volume.real (closedBall x (s * R)) := by
  have hv : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' isBounded_ball.measure_lt_top.ne
  rw [scaled, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (s ^ d)⁻¹),
    Measure.addHaar_real_closedBall volume x (mul_pos hs hR).le,
    finrank_euclideanSpace_fin, mul_pow]
  refine (mul_le_mul_of_nonneg_left (hM _) (by positivity)).trans_eq ?_
  field_simp

private theorem oscillation_estimate (φ : Kernel d)
    {g : Space d → ℝ} (hg : Integrable g volume) (x : Space d)
    {s : ℝ} (hs : 0 < s) {R : ℝ} (hR : 0 < R)
    (hr : tsupport φ.f ⊆ closedBall 0 R) {M : ℝ} (hM : ∀ z, ‖φ.f z‖ ≤ M) :
    ‖(∫ y, φ.scaled s x y * g y) - (∫ z, φ.f z) * g x‖ ≤
      (M * R ^ d * volume.real (ball (0 : Space d) 1)) *
        ⨍ y in closedBall x (s * R), ‖g y - g x‖ := by
  have hi : Integrable (φ.scaled s x) volume :=
    (φ.scaled_smooth s x).continuous.integrable_of_hasCompactSupport (φ.scaled_compact hs x)
  have hb := φ.bound_scaled hs hR hM x
  have hprod := hg.bdd_mul hi.aestronglyMeasurable (Eventually.of_forall hb)
  rw [← φ.mass_scaled hs x, ← integral_mul_const, ← integral_sub hprod (hi.mul_const _)]
  simp only [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he (y : Space d) (hy : y ∉ closedBall x (s * R)) : ‖φ.scaled s x y * (g y - g x)‖ = 0 := by
    have hz : φ.scaled s x y = 0 := notMem_support.mp (fun h => hy (φ.support_scaled hs hr x h))
    rw [hz, zero_mul, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he, average_eq,
    smul_eq_mul, ← mul_assoc, ← div_eq_mul_inv, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall (fun y => norm_nonneg _)) ?_ ?_
  · refine ((hg.integrableOn.sub ?_).norm).const_mul _
    exact integrableOn_const isBounded_closedBall.measure_lt_top.ne
  · filter_upwards with y
    rw [norm_mul]
    simpa only [measureReal_def, Measure.restrict_apply_univ] using
      mul_le_mul_of_nonneg_right (hb y) (norm_nonneg (g y - g x))

/-- The approximate identities need no symmetry or positivity. -/
theorem ae_avg (φ : Kernel d) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H Ω) :
    ∀ᵐ x ∂μ Ω, Tendsto (fun s => φ.avg u s x) (𝓝[>] 0) (𝓝 ((∫ w, φ.f w) * u x)) := by
  have : IsFiniteMeasure (μ Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let g := Ω.indicator (u : Space d → ℝ)
  have hg : Integrable g volume :=
    (integrable_indicator_iff ho.measurableSet).mpr ((Lp.memLp u).integrable (by norm_num))
  obtain ⟨R, hR, hr⟩ := φ.compact.isBounded.subset_closedBall_lt 0 0
  obtain ⟨M, hM⟩ := φ.compact.exists_bound_of_continuous φ.smooth.continuous
  have hradius : Tendsto (fun s : ℝ => s * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using ht.mul_const R
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hs hR
  filter_upwards [ae_restrict_mem ho.measurableSet,
    ae_restrict_of_ae ((Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub
      hg.locallyIntegrable)] with x hx h
  have ht := ((h.comp (Besicovitch.tendsto_filterAt volume x)).comp hradius).const_mul
    (M * R ^ d * volume.real (ball (0 : Space d) 1))
  rw [mul_zero] at ht
  have hi (s : ℝ) : φ.avg u s x = ∫ y, φ.scaled s x y * g y := by
    unfold avg μ
    rw [← integral_indicator ho.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Ω <;> simp [g, hy, scaled]
  have hgx : g x = u x := indicator_of_mem hx _
  simp_rw [hi, ← hgx]
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with s hs using φ.oscillation_estimate hg x hs hR hr hM

end Kernel
end Kirchhoff.Domains.Embedding
