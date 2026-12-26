module

public import Kirchhoff.Domains.Spacetime.Slices
public import Kirchhoff.Domains.Spacetime.Graph

@[expose] public section

/-!
# Strong equations for an arbitrary smooth Dirichlet solution

The spatial components in the Sobolev graph can be any representatives
with the required values. The conclusion identifies the time derivative
in the form norm and the acceleration in real Lebesgue space.
-/

noncomputable section

namespace Kirchhoff.Domains

open Set MeasureTheory Filter Spacetime
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {u v : ℝ → Space d → ℝ} {T : ℝ} {u₀ u₁ : Space d → ℝ}

theorem SmoothSolution.strong (h : SmoothSolution Ω u v T u₀ u₁) (hΩ : SmoothBounded Ω)
    (_hT : 0 < T) {U W : ℝ → V Ω}
    (hU : ∀ t ∈ Ico 0 T, (V.val (U t) : Space d → ℝ) =ᵐ[μ Ω] u t)
    (hW : ∀ t ∈ Ico 0 T, (V.val (W t) : Space d → ℝ) =ᵐ[μ Ω] v t) :
    ∃ lap : ℝ → H Ω, (∀ t ∈ Ico 0 T, (lap t : Space d → ℝ) =ᵐ[μ Ω] negLap (u t)) ∧
      ContinuousOn lap (Ico 0 T) ∧ ContinuousOn W (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt U (W t) (Ici 0) t) ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun r => V.val (W r))
        ((-(1 + strain Ω (u t))) • lap t) (Ici 0) t := by
  classical
  let lap (t : ℝ) : H Ω := if ht : t ∈ Ico 0 T then
      (FromInterior.negLap_memLp hΩ.isOpen hΩ.bounded (smooth_slice h.smoothU ht)).toLp _
    else 0
  have hl (t : ℝ) (ht : t ∈ Ico 0 T) : (lap t : Space d → ℝ) =ᵐ[μ Ω] negLap (u t) := by
    simp only [lap, dite_eq_left ht]
    exact MemLp.coeFn_toLp _
  have he (t : ℝ) (ht : t ∈ Ico 0 T) : (lap t : Space d → ℝ) =ᵐ[μ Ω] lapExt Ω T u t := by
    filter_upwards [hl t ht, ae_restrict_mem hΩ.isOpen.measurableSet] with x hlx hx
    exact hlx.trans (lapExt_eq hΩ h.smoothU ht hx).symm
  have lc := (smooth_lapExt hΩ h.smoothU).continuousOn
  have wc := continuous_V hΩ h.smoothV hW
  refine ⟨lap, hl, continuous_H hΩ.isOpen hΩ.bounded lc he, wc, ?_, ?_⟩
  · exact fun _ ht => deriv_V hΩ.isOpen wc (fun _ hr =>
      deriv_H hΩ.isOpen hΩ.bounded h.smoothV.continuousOn hU hW
        (fun r hr x hx => h.time r hr x (subset_closure hx)) hr) ht
  · have gc := (V.gradient Ω).continuous.comp_continuousOn (continuous_V hΩ h.smoothU hU)
    have sc : ContinuousOn (fun t => strain Ω (u t)) (Ico 0 T) := by
      refine (gc.inner gc).congr fun t ht => ?_
      exact (V.energy_self_integral hΩ.isOpen (U t)
        ((smooth_slice h.smoothU ht).mono subset_closure) (hU t ht)).symm
    let a (t : ℝ) : ℝ := -(1 + strain Ω (u t))
    have ac : ContinuousOn a (Ico 0 T) := (continuousOn_const.add sc).neg
    let D (t : ℝ) (x : Space d) := a t * lapExt Ω T u t x
    have dc : ContinuousOn (Function.uncurry D) (Ico 0 T ×ˢ closure Ω) :=
      (ac.comp (s := Ico 0 T ×ˢ closure Ω) continuousOn_fst (fun _ hp => hp.1)).mul lc
    intro t ht
    refine deriv_H (U := fun r => V.val (W r)) (A := fun r => a r • lap r)
      hΩ.isOpen hΩ.bounded dc hW ?_ ?_ ht
    · intro r hr
      filter_upwards [Lp.coeFn_smul (a r) (lap r), he r hr] with x hx hex
      rw [hx, Pi.smul_apply, hex, smul_eq_mul]
    · intro r hr x hx
      unfold D
      rw [lapExt_eq hΩ h.smoothU hr hx]
      exact h.equation r hr x hx

end Kirchhoff.Domains
