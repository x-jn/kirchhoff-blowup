module

public import Kirchhoff.Domains.Quasimode.PlaneWave
public import Kirchhoff.Domains.Test.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Paired quasimode identities in real Lebesgue space

A single interior bump gives positive mass at every trial frequency.
We first integrate the two pointwise identities and then bound the defect
uniformly in the target frequency.
-/

noncomputable section

namespace Kirchhoff.Domains.Quasimode

open MeasureTheory Real Set

variable {d : ℕ} {Ω : Set (Space d)}

/-- The cutoff only requires a nonempty open set. -/
theorem exists_cutoff (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ χ : Test Ω, 0 < ‖χ.val‖ ^ 2 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  let b : ContDiffBump x := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  let χ : Test Ω := ⟨b, b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]; exact hball⟩
  refine ⟨χ, sq_pos_of_pos (norm_pos_iff.mpr ?_)⟩
  intro hz
  have heq := χ.val_ae.symm
  rw [hz] at heq
  have hzero : χ.f =ᵐ[μ Ω] (0 : Space d → ℝ) := heq.trans (Lp.coeFn_zero ℝ 2 (μ Ω))
  have hx0 : b x = 0 :=
    Measure.eqOn_open_of_ae_eq hzero hΩ χ.smooth.continuous.continuousOn
      continuous_zero.continuousOn hx
  exact one_ne_zero
    ((b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)).symm.trans hx0)

private theorem norm_sq (f : H Ω) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ Ω := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, sq]

private theorem norm_sq_pair (f g : H Ω) :
    ‖f‖ ^ 2 + ‖g‖ ^ 2 = ∫ x, f x ^ 2 + g x ^ 2 ∂μ Ω := by
  rw [norm_sq, norm_sq, integral_add (Lp.memLp f).integrable_sq (Lp.memLp g).integrable_sq]

/-- Exact mass, without dividing by the mass of either component. -/
theorem mass (χ : Test Ω) (i : Fin d) (r : ℝ) :
    ‖(wave χ i r 0).val‖ ^ 2 + ‖(wave χ i r (π/2)).val‖ ^ 2 = ‖χ.val‖ ^ 2 := by
  rw [norm_sq_pair, norm_sq]
  apply integral_congr_ae
  filter_upwards [(wave χ i r 0).val_ae, (wave χ i r (π/2)).val_ae, χ.val_ae]
    with x h₁ h₂ hχ
  rw [h₁, h₂, hχ, point_mass]

/-- The residual at spectral parameter `r²`. -/
def defect (φ : Test Ω) (r : ℝ) : H Ω := φ.laplacian.val - r ^ 2 • φ.val

theorem defect_ae (φ : Test Ω) (r : ℝ) :
    (defect φ r : Space d → ℝ) =ᵐ[μ Ω] (fun x => negLap φ.f x - r ^ 2 * φ.f x) := by
  filter_upwards [Lp.coeFn_sub φ.laplacian.val (r ^ 2 • φ.val),
    Lp.coeFn_smul (r ^ 2) φ.val, φ.laplacian.val_ae, φ.val_ae] with x hsub hsm hL hφ
  rw [defect, hsub, Pi.sub_apply, hsm, Pi.smul_apply, hL, hφ]
  rfl

/-- Exact `L²` identity for the two residuals. -/
theorem defect_sq (χ : Test Ω) (i : Fin d) (r : ℝ) :
    ‖defect (wave χ i r 0) r‖ ^ 2 + ‖defect (wave χ i r (π/2)) r‖ ^ 2 =
      ‖χ.laplacian.val‖ ^ 2 + ‖(2 * r) • (χ.der i).val‖ ^ 2 := by
  rw [norm_sq_pair, norm_sq_pair]
  apply integral_congr_ae
  filter_upwards [defect_ae (wave χ i r 0) r, defect_ae (wave χ i r (π/2)) r,
    χ.laplacian.val_ae, Lp.coeFn_smul (2 * r) (χ.der i).val, (χ.der i).val_ae]
    with x h₁ h₂ hL hsm hd
  rw [h₁, h₂, hL, hsm, Pi.smul_apply, hd]
  exact point_defect χ i r x

/-- A constant independent of `r` bounds the squared residual divided by `r²`. -/
theorem defect_bound (χ : Test Ω) (i : Fin d) {r : ℝ} (hr : 1 ≤ r) :
    ‖defect (wave χ i r 0) r‖ ^ 2 + ‖defect (wave χ i r (π/2)) r‖ ^ 2 ≤
      r ^ 2 * (‖χ.laplacian.val‖ ^ 2 + 4 * ‖(χ.der i).val‖ ^ 2) := by
  rw [defect_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_add]
  refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hr)) ?_
  exact le_of_eq (by ring)

end Kirchhoff.Domains.Quasimode
