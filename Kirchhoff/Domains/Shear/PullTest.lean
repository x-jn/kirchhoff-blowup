module

public import Kirchhoff.Domains.Shear.Uniform
public import Kirchhoff.Domains.Difference.Transport
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-!
# Strong derivative of the pullback on test functions

The common compact support converts the uniform difference quotient estimate
into an ambient real `L²` estimate. Translation by the isometric shear group
then gives the derivative at each parameter.
-/

noncomputable section

namespace Kirchhoff.Domains.Chart

open MeasureTheory Filter Set
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d} (c : Chart Ω p)

theorem tendsto_delta_test (ho : IsOpen Ω) (k : Fin d) (φ : Test Ω) {G : Full d}
    (hG : G =ᵐ[volume] fun x => partialD k φ.f x + partialD k c.g x * partialD c.i φ.f x) :
    Tendsto (fun h => c.delta k h (zeroExt ho φ.val)) (𝓝[≠] 0) (𝓝 G) := by
  obtain ⟨K, hK, hsub, hsup⟩ := c.compact_shifts k φ.compact
  let I : Full d := indicatorConstLp 2 hK.measurableSet (hK.measure_lt_top.ne) (1 : ℝ)
  have hI : I =ᵐ[volume] K.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (‖I‖ + 1)
  have h₀ : 0 < ‖I‖ + 1 := by positivity
  have hδ : 0 < δ := div_pos hε h₀
  have hU := c.tendstoUniformly_shift_quotient k φ.smooth φ.compact
  filter_upwards [Metric.tendstoUniformly_iff.mp hU δ hδ,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)] with h he hh
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (b := δ * ‖I‖) ?_ ?_
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub G (c.delta k h (zeroExt ho φ.val)), hG, hI,
      c.delta_ae_of k h (φ.zeroExt_val ho)] with x hx hg hi hd
    rw [hx, Pi.sub_apply, hg, hd, hi]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, norm_one, mul_one, inv_mul_eq_div, ← dist_eq_norm]
      exact (he x).le
    · have hφ : x ∉ tsupport φ.f := mt (@hsub x) hxK
      have hz : φ.f (c.shift k h x) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => φ.f (c.shift k h y)) (mt (@hsup h hh x) hxK)
      simp [indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hφ, hz, partialD,
        fderiv_of_notMem_tsupport ℝ hφ]
  · have heq : δ * (‖I‖ + 1) = ε := div_mul_cancel₀ ε h₀.ne'
    linarith

theorem deriv_pull_test (ho : IsOpen Ω) (k : Fin d) (φ : Test Ω) (t : ℝ) {G : Full d}
    (hG : G =ᵐ[volume] fun x => partialD k φ.f x + partialD k c.g x * partialD c.i φ.f x) :
    HasDerivAt (fun s => c.pull k s (zeroExt ho φ.val)) (c.pull k t G) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (((c.pull k t).continuous.tendsto G).comp (c.tendsto_delta_test ho k φ hG)).congr' ?_
  filter_upwards with h
  simp only [Function.comp_apply, delta, map_smul, map_sub, ← c.pull_add, add_comm h t]

end Kirchhoff.Domains.Chart
