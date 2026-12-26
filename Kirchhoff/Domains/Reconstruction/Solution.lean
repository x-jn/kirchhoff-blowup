module

public import Kirchhoff.Domains.Reconstruction.Joint
public import Kirchhoff.Domains.Reconstruction.Evolution
public import Kirchhoff.Domains.Lift.Basic
public import Kirchhoff.Domains.Test.Energy
public import Kirchhoff.Domains.Equation

@[expose] public section

/-!
# Identification of the pointwise and energy solutions
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Set Filter MeasureTheory RealModes
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {B : DirichletBasis Ω}
  {f : B.ι → Space d → ℝ} {e : ℕ ↪ B.ι}

/-- The displacement and its Sobolev representative agree in the interior. -/
theorem Regular.wave_ae (h : B.Regular f) (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e))
    {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    (V.val (B.state e (o.x t) (o.v t)).1 : Space d → ℝ) =ᵐ[μ Ω] B.wave e f o t := by
  have hx := o.motion.rapidX.summable ht
  rw [B.val_state e o.bounds hx]
  exact B.liftH_ae e f h.ae (B.summable_div e o.bounds hx)

theorem Regular.speed_ae (h : B.Regular f) (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e))
    {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    ((B.state e (o.x t) (o.v t)).2 : Space d → ℝ) =ᵐ[μ Ω] B.speed e f o t :=
  B.liftH_ae e f h.ae (o.motion.rapidV.summable ht)

theorem Regular.smooth_slice (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e)) {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    ContDiffOn ℝ ∞ (B.wave e f o t) (closure Ω) := by
  have hg : ContDiffOn ℝ ∞ (fun x : Space d => (t, x)) (closure Ω) :=
    contDiffOn_const.prodMk contDiffOn_id
  exact (h.smooth_wave hΩ e o).comp hg fun _ hx => ⟨ht, hx⟩

/-- Parseval for the Dirichlet form identifies the coefficient computed
from the classical Euclidean gradient with the modal strain. -/
theorem Regular.strain_wave (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e)) {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    strain Ω (B.wave e f o t) = modalStrain o.x t := by
  have hs := V.energy_self_integral hΩ.isOpen _ ((h.smooth_slice hΩ e o ht).mono subset_closure)
    (h.wave_ae e o ht)
  rw [V.energy, real_inner_self_eq_norm_sq] at hs
  exact hs.symm.trans (B.grad_state e o.bounds hΩ.isOpen (o.motion.rapidX.summable ht) (o.v t))

theorem Regular.doubledEnergy_eq (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e)) {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    doubledEnergy Ω (B.wave e f o t) (B.speed e f o t) = modalEnergy 1 o.x o.v t := by
  have hv : (∫ x in Ω, B.speed e f o t x ^ 2) = modalStrain o.v t :=
    (norm_sq_integral (h.speed_ae e o ht)).symm.trans
      (B.norm_sq_liftH e (o.motion.rapidV.summable ht))
  rw [doubledEnergy, modalEnergy, hv, h.strain_wave hΩ e o ht, one_mul]

/-- Reconstruct a classical Dirichlet solution from a real-frequency orbit.
The equation holds pointwise with its own gradient integral as coefficient. -/
theorem Regular.solution (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e)) :
    SmoothSolution Ω (B.wave e f o) (B.speed e f o) o.T (B.wave e f o 0) (B.speed e f o 0) where
  smoothU := h.smooth_wave hΩ e o
  smoothV := h.smooth_speed hΩ e o
  initial _ _ := ⟨rfl, rfl⟩
  boundary _ _ _ hx := ⟨h.series_zero e _ hx, h.series_zero e _ hx⟩
  time := h.time_wave e o
  equation t ht x hx := by
    rw [h.strain_wave hΩ e o ht]
    exact h.time_speed hΩ e o t ht x hx

end Kirchhoff.Domains.DirichletBasis
