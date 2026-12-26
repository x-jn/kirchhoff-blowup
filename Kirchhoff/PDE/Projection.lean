module

public import Kirchhoff.PDE.Parts
public import Kirchhoff.PDE.SpaceIntegral
public import Kirchhoff.PDE.Strip

@[expose] public section

/-!
# Modal equations of a smooth string

Projecting the time derivatives onto any normalized sine and applying Dirichlet
integration by parts recovers the first-order equations for the energy coordinates.
-/

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Kirchhoff

variable {u v : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {T t : ℝ}

theorem hasDerivWithinAt_coeff
    (hu : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 π))
    (hv : ContinuousOn (Function.uncurry v) (Ico 0 T ×ˢ Icc 0 π))
    (hd : ∀ r ∈ Ico 0 T, ∀ x ∈ Ioo 0 π, HasDerivWithinAt (fun s => u s x) (v r x) (Ici 0) r)
    (n : ℕ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => coeff (u r) n) (coeff (v t) n) (Ici 0) t := by
  have hc : Continuous (fun p : ℝ × ℝ => sine n p.2) :=
    (continuous_sine n).comp continuous_snd
  exact hasDerivWithinAt_spaceIntegral (u := fun r x => u r x * sine n x)
    (v := fun r x => v r x * sine n x) (hu.mul hc.continuousOn) (hv.mul hc.continuousOn)
    (fun r hr x hx => (hd r hr x hx).mul_const _) ht

namespace SmoothSolution

theorem smooth_spaceSlice (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    ContDiffOn ℝ ∞ (u t) (Icc 0 π) :=
  h.smooth.comp (f := fun x => (t, x)) (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx => ⟨ht, hx⟩)

theorem coeff_acceleration (h : SmoothSolution u T u₀ u₁) (n : ℕ) (ht : t ∈ Ico 0 T) :
    coeff (acceleration u t) n = -((1 + strain (u t)) * (freq n ^ 2 * coeff (u t) n)) := by
  obtain ⟨h₀, hπ⟩ := h.boundary t ht
  rw [← coeff_laplacian ((h.smooth_spaceSlice ht).of_le (by simp)) h₀ hπ n]
  unfold coeff
  rw [← integral_const_mul, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp only [eq_neg_of_add_eq_zero_left (h.equation t ht x hx), neg_mul, mul_assoc]

theorem initial_modal (h : SmoothSolution u T u₀ u₁) (n : ℕ) :
    coeff (u 0) n = coeff u₀ n ∧ coeff (velocity u 0) n = coeff u₁ n := by
  constructor
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [(h.initial x (Ioo_subset_Icc_self hx)).1]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [(h.initial x (Ioo_subset_Icc_self hx)).2]

theorem modal (h : SmoothSolution u T u₀ u₁) (n : ℕ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => coeff (u s) n) (coeff (velocity u t) n) (Ici 0) t ∧
    HasDerivWithinAt (fun s => coeff (velocity u s) n)
      (-((1 + strain (u t)) * (freq n ^ 2 * coeff (u t) n))) (Ici 0) t := by
  rw [← h.coeff_acceleration n ht]
  constructor
  · exact hasDerivWithinAt_coeff h.smooth.continuousOn h.continuousOn_velocity
      (fun r hr x hx => (h.time r hr x (Ioo_subset_Icc_self hx)).1) n ht
  · exact hasDerivWithinAt_coeff h.continuousOn_velocity h.continuousOn_acceleration
      (fun r hr x hx => (h.time r hr x (Ioo_subset_Icc_self hx)).2) n ht

/-- The first-order system for frequency-weighted displacement and velocity. -/
theorem energy_modal (h : SmoothSolution u T u₀ u₁) (n : ℕ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => freq n * coeff (u s) n)
      (freq n * coeff (velocity u t) n) (Ici 0) t ∧
    HasDerivWithinAt (fun s => coeff (velocity u s) n)
      (-freq n * (1 + strain (u t)) * (freq n * coeff (u t) n)) (Ici 0) t := by
  obtain ⟨hx, hv⟩ := h.modal n ht
  refine ⟨hx.const_mul _, ?_⟩
  convert hv using 1
  ring

end SmoothSolution
end Kirchhoff
