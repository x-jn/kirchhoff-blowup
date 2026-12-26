module

public import Kirchhoff.Domains.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real plane waves with a fixed cutoff

The phases `0` and `π/2` give the cosine and sine components. Their
squared residuals add exactly, so there is no need to complexify the
Dirichlet operator.
-/

noncomputable section

namespace Kirchhoff.Domains.Quasimode

open scoped ContDiff

variable {d : ℕ}

def phase (i : Fin d) (r θ : ℝ) (x : Space d) : ℝ := r * x i - θ

theorem phase_smooth (i : Fin d) (r θ : ℝ) : ContDiff ℝ ∞ (phase i r θ) :=
  (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const

private theorem phase_deriv (i : Fin d) (r θ : ℝ) (x : Space d) :
    HasFDerivAt (phase i r θ) (r • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).const_mul r).sub_const θ

private theorem partial_smooth {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin d) :
    ContDiff ℝ ∞ (partialD j f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

private theorem derivative_product {f g : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (j : Fin d) :
    partialD j (f * g) = f * partialD j g + g * partialD j f := by
  funext x
  rw [partialD, fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem derivative2_product {f g : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (j : Fin d) (x : Space d) :
    partialD j (partialD j (f * g)) x = partialD j (partialD j f) x * g x +
      (2 * partialD j f x * partialD j g x + f x * partialD j (partialD j g) x) := by
  rw [derivative_product hf hg]
  have ha := (hf.mul (partial_smooth hg j)).differentiable (by simp) x
  have hb := (hg.mul (partial_smooth hf j)).differentiable (by simp) x
  have hs : partialD j (f * partialD j g + g * partialD j f) x =
      partialD j (f * partialD j g) x + partialD j (g * partialD j f) x := by
    exact congrArg (fun D : Space d →L[ℝ] ℝ => D (dir j)) (fderiv_add ha hb)
  rw [hs, derivative_product hf (partial_smooth hg j),
    derivative_product hg (partial_smooth hf j)]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

private theorem derivative_cos (i j : Fin d) (r θ : ℝ) :
    partialD j (fun x => Real.cos (phase i r θ x)) =
      fun x => -Real.sin (phase i r θ x) * (r * dir j i) := by
  funext x
  rw [partialD, (phase_deriv i r θ x).cos.fderiv]
  rfl

private theorem derivative2_cos (i j : Fin d) (r θ : ℝ) (x : Space d) :
    partialD j (partialD j (fun y => Real.cos (phase i r θ y))) x =
      -Real.cos (phase i r θ x) * (r * dir j i) ^ 2 := by
  rw [derivative_cos]
  refine Eq.trans (congrArg (fun D : Space d →L[ℝ] ℝ => D (dir j))
    ((phase_deriv i r θ x).sin.neg.mul_const (r * dir j i)).fderiv) ?_
  change r * dir j i * -(Real.cos (phase i r θ x) * (r * dir j i)) = _
  ring

/-- The product rule cancels the term quadratic in the target frequency. -/
theorem residual {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (i : Fin d) (r θ : ℝ)
    (x : Space d) :
    negLap (χ * (fun y => Real.cos (phase i r θ y))) x -
      r ^ 2 * (χ x * Real.cos (phase i r θ x)) =
    negLap χ x * Real.cos (phase i r θ x) +
      2 * r * partialD i χ x * Real.sin (phase i r θ x) := by
  have hterm (j : Fin d) :
      partialD j (partialD j (χ * (fun y => Real.cos (phase i r θ y)))) x =
        partialD j (partialD j χ) x * Real.cos (phase i r θ x) -
          (if j = i then 2 * r * partialD i χ x * Real.sin (phase i r θ x) +
            r ^ 2 * χ x * Real.cos (phase i r θ x) else 0) := by
    rw [derivative2_product hχ (phase_smooth i r θ).cos, derivative2_cos, derivative_cos]
    by_cases hj : j = i
    · subst j
      simp [dir]
      ring
    · simp [dir, hj, Ne.symm hj]
  unfold negLap
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

variable {Ω : Set (Space d)}

open Real

/-- Multiplying by the oscillatory factor preserves the interior support. -/
def wave (χ : Test Ω) (i : Fin d) (r θ : ℝ) : Test Ω where
  f := χ.f * fun y => cos (phase i r θ y)
  smooth := χ.smooth.mul (phase_smooth i r θ).cos
  compact := χ.compact.mul_right
  inside := tsupport_mul_subset_left.trans χ.inside

theorem point_mass (χ : Test Ω) (i : Fin d) (r : ℝ) (x : Space d) :
    (wave χ i r 0).f x ^ 2 + (wave χ i r (π/2)).f x ^ 2 = χ.f x ^ 2 := by
  simp only [wave, Pi.mul_apply, phase, sub_zero, cos_sub_pi_div_two, mul_pow]
  rw [← mul_add, cos_sq_add_sin_sq, mul_one]

theorem point_defect (χ : Test Ω) (i : Fin d) (r : ℝ) (x : Space d) :
    (negLap (wave χ i r 0).f x - r ^ 2 * (wave χ i r 0).f x) ^ 2 +
      (negLap (wave χ i r (π/2)).f x - r ^ 2 * (wave χ i r (π/2)).f x) ^ 2 =
    negLap χ.f x ^ 2 + (2 * r * partialD i χ.f x) ^ 2 := by
  have eq (θ : ℝ) : negLap (wave χ i r θ).f x - r ^ 2 * (wave χ i r θ).f x =
      negLap χ.f x * cos (phase i r θ x) + 2 * r * partialD i χ.f x * sin (phase i r θ x) :=
    residual χ.smooth i r θ x
  rw [eq, eq]
  simp only [phase, sub_zero, cos_sub_pi_div_two, sin_sub_pi_div_two]
  have rot (a b t : ℝ) : (a * cos t + b * sin t) ^ 2 + (a * sin t + b * -cos t) ^ 2 =
      a ^ 2 + b ^ 2 := by
    calc
      _ = (a ^ 2 + b ^ 2) * (cos t ^ 2 + sin t ^ 2) := by ring
      _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
  exact rot _ _ _

end Kirchhoff.Domains.Quasimode
