module

public import Kirchhoff.Domains.Commutator.Forms
public import Kirchhoff.Domains.Difference.Transport
public import Kirchhoff.Domains.Shear.Uniform

/-!
# Coefficients of localized shears

Derivatives of the graph need only be bounded on compact sets. We localize
their difference quotients before regarding them as multipliers on L².
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Commutator

open MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d}

theorem smooth_pd {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b) (j : Fin d) :
    ContDiff ℝ ∞ (partialD j b) :=
  (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem compact_pd {b : Space d → ℝ} (hb : HasCompactSupport b) (j : Fin d) :
    HasCompactSupport (partialD j b) := hb.fderiv_apply ℝ (dir j)

/-- Multiplication by the cutoff reduces uniform convergence to its support. -/
theorem localized_uniform {f : ℝ → Space d → ℝ} {g b : Space d → ℝ}
    (hb : Continuous b) (hk : HasCompactSupport b)
    (hf : TendstoUniformlyOn f g (𝓝[≠] 0) (tsupport b)) :
    TendstoUniformly (fun h => b * f h) (b * g) (𝓝[≠] 0) := by
  obtain ⟨C, hC⟩ := hb.bounded_above_of_compact_support hk
  have hC' : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf _ (div_pos hε hC')] with h hh x
  by_cases hx : x ∈ tsupport b
  · rw [Pi.mul_apply, Pi.mul_apply, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((hC x).trans (le_max_right 1 C)) dist_nonneg) ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hC').mp (hh x hx)
  · simp [image_eq_zero_of_notMem_tsupport hx, hε]

/-- Evaluation when both the multiplier and the field vary. -/
theorem apply_limit {F : ℝ → Full d →L[ℝ] Full d} {T : Full d →L[ℝ] Full d}
    {u : ℝ → Full d} {v : Full d}
    (hF : Tendsto F (𝓝[≠] 0) (𝓝 T)) (hu : Tendsto u (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun h => F h (u h)) (𝓝[≠] 0) (𝓝 (T v)) :=
  ((ContinuousLinearMap.apply ℝ (E' := Full d) (Full d)).continuous₂.tendsto (v, T)).comp
    (hu.prodMk_nhds hF)

theorem neg_punctured : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using ((continuous_neg.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    simpa using hh

variable (c : Chart Ω p) (k : Fin d)

/-- Tangential derivative in the global shear coordinates. -/
def tangentD (b : Space d → ℝ) : Space d → ℝ :=
  partialD k b + partialD k c.g * partialD c.i b

theorem smooth_tangentD {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (tangentD c k b) :=
  (smooth_pd hb k).add ((smooth_pd c.smooth k).mul (smooth_pd hb c.i))

theorem compact_tangentD {b : Space d → ℝ} (hb : HasCompactSupport b) :
    HasCompactSupport (tangentD c k b) :=
  (compact_pd hb k).add (compact_pd hb c.i).mul_left

def quotient (b : Space d → ℝ) (h : ℝ) (x : Space d) : ℝ :=
  (b (c.shift k h x) - b x) / h

theorem continuous_quotient {b : Space d → ℝ} (hb : Continuous b) (h : ℝ) :
    Continuous (quotient c k b h) :=
  ((hb.comp (c.smooth_shift k h).continuous).sub hb).div_const h

theorem compact_quotient {b : Space d → ℝ} (hb : HasCompactSupport b) (h : ℝ) :
    HasCompactSupport (quotient c k b h) := by
  change HasCompactSupport ((b ∘ c.shiftHomeomorph k h - b) / fun _ => h)
  simp only [div_eq_mul_inv]
  exact ((hb.comp_homeomorph _).sub hb).mul_right

theorem pull_limit (f : Full d) :
    Tendsto (fun h => c.pull k h f) (𝓝[≠] (0 : ℝ)) (𝓝 f) := by
  simpa only [c.pull_zero] using ((c.pull_continuous k f).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))

theorem pull_limit_variable {f : ℝ → Full d} {v : Full d}
    (hf : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 v)) :
    Tendsto (fun h => c.pull k (-h) (f h)) (𝓝[≠] 0) (𝓝 v) := by
  have hp := (pull_limit c k v).comp neg_punctured
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf _ (half_pos hε),
    Metric.tendsto_nhds.mp hp _ (half_pos hε)] with h h₁ h₂
  refine lt_of_le_of_lt (dist_triangle _ (c.pull k (-h) v) _) ?_
  rw [(c.pull k (-h)).isometry.dist_eq]
  exact (add_lt_add h₁ h₂).trans_eq (add_halves _)

/-- The commutator with a scalar coefficient is controlled by its
difference quotient, uniformly on the full ambient space. -/
theorem quotient_lim {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :
    Tendsto (fun h => mulOp (quotient c k b h)) (𝓝[≠] 0) (𝓝 (mulOp (tangentD c k b))) :=
  tendsto_mulOp (smooth_tangentD c k hb).continuous (compact_tangentD c k hk)
    (Eventually.of_forall fun h =>
      ⟨continuous_quotient c k hb.continuous h, compact_quotient c k hk h⟩)
    (c.tendstoUniformly_shift_quotient k hb hk)

/-- After localization, the shear-gradient quotients converge in operator norm.
No bound on the graph or its derivatives outside the localization is used. -/
theorem dq_lim {b : Space d → ℝ} (hb : Continuous b) (hk : HasCompactSupport b) (j : Fin d) :
    Tendsto (fun h => mulOp (b * c.dq k j h)) (𝓝[≠] 0)
      (𝓝 (mulOp (b * tangentD c k (partialD j c.g)))) := by
  have he : c.dq k j = quotient c k (partialD j c.g) := by
    funext h x
    rw [c.dq_eq_shift, quotient, div_eq_mul_inv, mul_comm]
  refine tendsto_mulOp (hb.mul (smooth_tangentD c k (smooth_pd c.smooth j)).continuous)
    hk.mul_right (Eventually.of_forall fun h => ⟨hb.mul (c.dq_continuous k j h), hk.mul_right⟩) ?_
  rw [he]
  exact localized_uniform hb hk (c.tendstoUniformlyOn_shift_quotient k (smooth_pd c.smooth j) hk)

end Kirchhoff.Domains.Commutator
