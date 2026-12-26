module

public import Kirchhoff.Domains.Test.Interior
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

/-!
# The Euclidean gradient in the Dirichlet energy

The form energy on a smooth representative is the ordinary integral of the
squared Euclidean gradient for Lebesgue measure on the given open set.
-/

noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Filter
open scoped ContDiff Gradient RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {f g : Space d → ℝ}

theorem partialD_eq_gradient (i : Fin d) (f : Space d → ℝ) (x : Space d) :
    partialD i f x = ∇ f x i := by
  rw [partialD, ← inner_gradient_left, dir, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul]

theorem grad_sq_eq_sum (f : Space d → ℝ) (x : Space d) :
    ‖∇ f x‖ ^ 2 = ∑ i, (partialD i f x) ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, partialD_eq_gradient]

/-- The scalar Lebesgue norm of a chosen representative. -/
theorem norm_sq_integral {w : H Ω} (hw : (w : Space d → ℝ) =ᵐ[μ Ω] f) :
    ‖w‖ ^ 2 = ∫ x in Ω, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, sq]

namespace V

/-- Integral identification of the bilinear form on smooth representatives. -/
theorem energy_integral (hΩ : IsOpen Ω) (u v : V Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (hu : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f)
    (hv : (V.val v : Space d → ℝ) =ᵐ[μ Ω] g) :
    V.energy u v = ∫ x in Ω, ⟪∇ f x, ∇ g x⟫ := by
  have hint (i : Fin d) : Integrable (fun x => V.grad v i x * V.grad u i x) (μ Ω) :=
    (Lp.memLp (V.grad v i)).integrable_mul (Lp.memLp (V.grad u i))
  simp only [V.energy, PiLp.inner_apply, L2.inner_def, RCLike.inner_apply, conj_trivial]
  rw [← integral_finsetSum _ (fun i _ => hint i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (grad_ae hΩ u hf hu),
    ae_all_iff.mpr (grad_ae hΩ v hg hv)] with x hx hy
  simp only [hx, hy, partialD_eq_gradient]

/-- In particular the strain in the Kirchhoff law is computed using the
ordinary, real Euclidean gradient. -/
theorem energy_self_integral (hΩ : IsOpen Ω) (u : V Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f) :
    V.energy u u = ∫ x in Ω, ‖∇ f x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using energy_integral hΩ u u hf hf hu hu

theorem integrable_grad_sq (hΩ : IsOpen Ω) (u : V Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f) :
    IntegrableOn (fun x => ‖∇ f x‖ ^ 2) Ω := by
  have hint (i : Fin d) : Integrable (fun x => V.grad u i x * V.grad u i x) (μ Ω) :=
    (Lp.memLp (V.grad u i)).integrable_mul (Lp.memLp (V.grad u i))
  apply (integrable_finsetSum Finset.univ (fun i _ => hint i)).congr
  filter_upwards [ae_all_iff.mpr (grad_ae hΩ u hf hu)] with x hx
  rw [grad_sq_eq_sum]
  simp only [hx, sq]

end V

end Kirchhoff.Domains
