module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A translation estimate for zero-extended test functions

Differentiate the autocorrelation against a fixed test function. Cauchy–Schwarz
in the ambient Lebesgue space bounds the variation in terms of first derivatives.
This scalar estimate serves both for the Poincaré inequality and for compactness.
-/

noncomputable section

namespace Kirchhoff.Domains.Rellich

open MeasureTheory Filter Set
open scoped Topology ContDiff

section Scalar

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {f g : X → ℝ}

theorem integral_mul_toLp (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    (∫ x, f x * g x ∂m) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem integral_sq_toLp (hf : MemLp f 2 m) :
    (∫ x, f x ^ 2 ∂m) = ‖hf.toLp f‖ ^ 2 := by
  simp_rw [sq, integral_mul_toLp hf hf, real_inner_self_eq_norm_mul_norm]

theorem correlation_le (hf : MemLp f 2 m) (hg : MemLp g 2 m)
    {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf' : (∫ x, f x ^ 2 ∂m) ≤ F ^ 2) (hg' : (∫ x, g x ^ 2 ∂m) ≤ G ^ 2) :
    ‖∫ x, f x * g x ∂m‖ ≤ F * G := by
  rw [integral_mul_toLp hf hg]
  rw [integral_sq_toLp hf] at hf'
  rw [integral_sq_toLp hg] at hg'
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (le_of_sq_le_sq hf' hF) (le_of_sq_le_sq hg' hG) (norm_nonneg _) hF)

end Scalar

variable {d : ℕ}

variable {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Autocorrelation of a real function against a translate. -/
def corr (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ x, f (x + h) * f x

@[simp] theorem corr_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) : corr f 0 = ∫ x, f x ^ 2 := by
  simp [corr, sq]

private theorem corr_deriv (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (h : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => corr f (s • h))
      (∫ x, fderiv ℝ f (x + t • h) h * f x) t := by
  let F (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) := f (x + s • h) * f x
  let D (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) := fderiv ℝ f (x + s • h) h * f x
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hc (s : ℝ) : Continuous (F s) :=
    (hf.continuous.comp (continuous_id.add continuous_const)).mul hf.continuous
  have hd' : Continuous (D t) :=
    ((hd.comp (continuous_id.add continuous_const)).clm_apply continuous_const).mul hf.continuous
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hd
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (x₀ := t) (F' := D) (bound := fun x => C * ‖h‖ * ‖f x‖)
    univ_mem (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc t).integrable_of_hasCompactSupport (hs.mul_left (f := fun x => f (x + t • h))))
    hd'.aestronglyMeasurable ?_
    ((hf.continuous.integrable_of_hasCompactSupport hs).norm.const_mul _) ?_).2
  · exact ae_of_all _ fun x s _ => by
      dsimp only [D]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (((fderiv ℝ f _).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (norm_nonneg _)
  · exact ae_of_all _ fun x s _ => by
      have hlin : HasDerivAt (fun r : ℝ => x + r • h) h s := by
        simpa using ((hasDerivAt_id' s).smul_const h).const_add x
      exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hlin).mul_const (f x))

private theorem directional_sum (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    L h = ∑ i, h i * L (EuclideanSpace.single i 1) := by
  have e := congrArg L ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h)
  simpa only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr] using e.symm

private theorem corr_deriv_bound (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf' : (∫ x, f x ^ 2) ≤ F ^ 2)
    (hg' : ∀ i : Fin d, (∫ x, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) ≤ G ^ 2)
    (h y : EuclideanSpace ℝ (Fin d)) :
    ‖∫ x, fderiv ℝ f (x + y) h * f x‖ ≤ d * (‖h‖ * (G * F)) := by
  let g (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) := fderiv ℝ f x (EuclideanSpace.single i 1)
  have hc (i) : Continuous (g i) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hm (i) : MemLp (fun x => g i (x + y)) 2 volume :=
    (((hc i).memLp_of_hasCompactSupport (hs.fderiv_apply ℝ _)).comp_measurePreserving
      (measurePreserving_add_right volume y))
  have hmf : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have hi (i) : Integrable (fun x => g i (x + y) * f x) volume :=
    (((hc i).comp (continuous_id.add continuous_const)).mul hf.continuous).integrable_of_hasCompactSupport
      (hs.mul_left (f := fun x => g i (x + y)))
  have heq (x : EuclideanSpace ℝ (Fin d)) : fderiv ℝ f (x + y) h * f x =
      ∑ i : Fin d, h i * (g i (x + y) * f x) := by
    rw [directional_sum, Finset.sum_mul]
    simp only [g, mul_assoc]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (h i))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖h‖ * (G * F)) (fun i _ => ?_)).trans_eq ?_)
  · rw [integral_const_mul, norm_mul]
    refine mul_le_mul (PiLp.norm_apply_le h i)
      (correlation_le (hm i) hmf hG hF ?_ hf') (norm_nonneg _) (norm_nonneg _)
    exact (integral_add_right_eq_self (fun x => g i x ^ 2) y).trans_le (hg' i)
  · simp

/-- Translation estimate uniform over all test functions with the indicated
bounds. The constants use only the dimensions and the two norm bounds. -/
theorem corr_bound (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf' : (∫ x, f x ^ 2) ≤ F ^ 2)
    (hg' : ∀ i : Fin d, (∫ x, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) ≤ G ^ 2)
    (h : EuclideanSpace ℝ (Fin d)) :
    ‖corr f h - ∫ x, f x ^ 2‖ ≤ d * (‖h‖ * (G * F)) := by
  have H := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (corr_deriv hf hs h t).hasDerivWithinAt)
    (fun t _ => corr_deriv_bound hf hs hF hG hf' hg' h (t • h))
  simpa using H

end Kirchhoff.Domains.Rellich
