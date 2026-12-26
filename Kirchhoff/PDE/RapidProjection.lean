module

public import Kirchhoff.PDE.Projection
public import Kirchhoff.PDE.Series
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Rapid decay of the projected solution

For a smooth unforced string the coefficient is smooth and strictly positive.
Each application of the time operator `-c(t)⁻¹ ∂tt` to the solution multiplies
its sine coefficients by the squared frequency. The resulting fields and
their time derivatives are uniformly bounded on compact strips. Two spare
powers of frequency give summable majorants for each polynomial weight.
-/

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Kirchhoff

variable {u v : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {T t : ℝ}

namespace Strip

theorem time_derivative (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (ht : t ∈ Ico 0 T) {x : ℝ} (hx : x ∈ Icc 0 π) :
    HasDerivWithinAt (fun r => u r x) (velocity u t x) (Ici 0) t := by
  rw [velocity_eq_diff hu ht hx]
  exact hasDerivWithinAt_time hu ht hx

theorem smooth_spaceIntegral (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T)) :
    ContDiffOn ℝ ∞ (fun r => ∫ x in Ioo 0 π, u r x) (Ico 0 T) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing u with
  | zero =>
    simpa only [Nat.cast_zero, contDiffOn_zero] using continuousOn_spaceIntegral hu.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 T)]
    have hv := smooth_velocity hu
    have hd (r : ℝ) (hr : r ∈ Ico 0 T) :
        HasDerivWithinAt (fun s => ∫ x in Ioo 0 π, u s x) (∫ x in Ioo 0 π, velocity u r x)
          (Ico 0 T) r :=
      (hasDerivWithinAt_spaceIntegral hu.continuousOn hv.continuousOn
        (fun _ hs _ hx => time_derivative hu hs (Ioo_subset_Icc_self hx)) hr).mono
        Ico_subset_Ici_self
    refine ⟨fun r hr => (hd r hr).differentiableWithinAt, by simp, ?_⟩
    exact (ih hv).congr fun r hr => (hd r hr).derivWithin (uniqueDiffOn_Ico 0 T r hr)

theorem velocity_coeff (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (n : ℕ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => coeff (u r) n) (coeff (velocity u t) n) (Ico 0 T) t :=
  (hasDerivWithinAt_coeff hu.continuousOn (smooth_velocity hu).continuousOn
    (fun _ hr _ hx => time_derivative hu hr (Ioo_subset_Icc_self hx)) n ht).mono
    Ico_subset_Ici_self

theorem velocity_coeff_scale (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (rect T))
    {n : ℕ} {a : ℝ} (h : ∀ r ∈ Ico 0 T, coeff (u r) n = a * coeff (v r) n) :
    ∀ r ∈ Ico 0 T, coeff (velocity u r) n = a * coeff (velocity v r) n := by
  intro r hr
  have hv' : HasDerivWithinAt (fun s => coeff (u s) n) (a * coeff (velocity v r) n)
      (Ico 0 T) r := ((velocity_coeff hv n hr).const_mul a).congr h (h _ hr)
  rw [← (velocity_coeff hu n hr).derivWithin (uniqueDiffOn_Ico 0 T r hr),
    hv'.derivWithin (uniqueDiffOn_Ico 0 T r hr)]

end Strip

namespace SmoothSolution

theorem smooth_strain (h : SmoothSolution u T u₀ u₁) :
    ContDiffOn ℝ ∞ (fun r => strain (u r)) (Ico 0 T) := by
  have hs := Strip.smooth_spaceIntegral (u := fun r x => Strip.dx T u r x ^ 2)
    ((Strip.smooth_diff h.smooth (0, 1)).pow 2)
  exact hs.congr fun _ hr => Strip.strain_eq_integral_dx_sq h.smooth hr

private theorem coefficient_ne (f : ℝ → ℝ) : 1 + strain f ≠ 0 := by
  have h : 0 ≤ strain f := integral_nonneg fun _ => sq_nonneg _
  exact (add_pos_of_pos_of_nonneg one_pos h).ne'

private theorem coeff_scale (a : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    coeff (fun x => a * f x) n = a * coeff f n := by
  simp only [coeff, mul_assoc, integral_const_mul]

/-- The projected equation supplies all even powers of the frequency without
any extra boundary compatibility conditions on the initial data. -/
theorem exists_weighted_field (h : SmoothSolution u T u₀ u₁) (k : ℕ) :
    ∃ f : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ (Function.uncurry f) (Strip.rect T) ∧
      ∀ n r, r ∈ Ico 0 T → coeff (f r) n = (freq n ^ 2) ^ k * coeff (u r) n := by
  induction k with
  | zero => exact ⟨u, h.smooth, fun n r _ => by simp⟩
  | succ k ih =>
    obtain ⟨f, hf, he⟩ := ih
    refine ⟨fun r x => -((1 + strain (u r))⁻¹) * acceleration f r x, ?_, ?_⟩
    · have hc : ContDiffOn ℝ ∞ (fun r => -((1 + strain (u r))⁻¹)) (Ico 0 T) :=
        ((contDiffOn_const.add h.smooth_strain).inv (fun _ _ => coefficient_ne _)).neg
      exact (hc.comp (contDiffOn_fst (s := Strip.rect T)) (fun _ hp => hp.1)).mul
        (Strip.smooth_velocity (Strip.smooth_velocity hf))
    · intro n r hr
      have hv := Strip.velocity_coeff_scale hf h.smooth (he n)
      have ha : coeff (acceleration f r) n = (freq n ^ 2) ^ k * coeff (acceleration u r) n :=
        Strip.velocity_coeff_scale (Strip.smooth_velocity hf) (Strip.smooth_velocity h.smooth)
          hv r hr
      rw [coeff_scale, ha, h.coeff_acceleration n hr, pow_succ]
      have hne := coefficient_ne (u r)
      field_simp
      ring

private theorem coeff_bound {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Strip.rect T))
    {τ : ℝ} (hτ : τ ∈ Ico 0 T) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 τ, ∀ n, |coeff (f t) n| ≤ C := by
  have hc : ContinuousOn (Function.uncurry f) (Icc 0 τ ×ˢ Icc 0 π) :=
    hf.continuousOn.mono (fun _ hp => ⟨Icc_subset_Ico_right hτ.2 hp.1, hp.2⟩)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨B * √(2 / π) * volume.real (Ioo 0 π), fun t ht n => ?_⟩
  rw [← Real.norm_eq_abs, coeff]
  apply norm_setIntegral_le_of_norm_le_const (by simp)
  intro x hx
  rw [norm_mul, Real.norm_eq_abs (sine _ _)]
  have h1 : ‖f t x‖ ≤ B := hB (t, x) ⟨ht, Ioo_subset_Icc_self hx⟩
  exact mul_le_mul h1 (abs_sine_le n x) (abs_nonneg _) ((norm_nonneg _).trans h1)

private theorem rapid_of_weighted {a : ℝ → ℕ → ℝ}
    (h : ∀ k : ℕ, ∃ f : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry f) (Strip.rect T) ∧
      ∀ n r, r ∈ Ico 0 T → coeff (f r) n = (freq n ^ 2) ^ k * a r n) :
    RapidOn T a := by
  intro τ hτ k
  obtain ⟨f, hf, he⟩ := h (k + 2)
  obtain ⟨C, hC⟩ := coeff_bound hf hτ
  have hsum : Summable (fun n => (freq n ^ 2)⁻¹) := by
    have hs := Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
    simpa only [freq, Function.comp_def, Nat.cast_succ] using hs.comp_injective Nat.succ_injective
  refine ⟨fun n => C * (freq n ^ 2)⁻¹, hsum.mul_left C, fun t ht n => ?_⟩
  have hn : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hbound := hC t ht n
  rw [he n t (Icc_subset_Ico_right hτ.2 ht), abs_mul, abs_of_nonneg (by positivity),
    ← pow_mul] at hbound
  change _ ≤ C * (freq n ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (freq_pos n) 2), mul_right_comm, ← pow_add]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hn (show k + 2 ≤ 2 * (k + 2) by omega)) (abs_nonneg _)).trans hbound

theorem rapid_coeff (h : SmoothSolution u T u₀ u₁) :
    RapidOn T (fun r n => coeff (u r) n) :=
  rapid_of_weighted h.exists_weighted_field

theorem rapid_coeff_velocity (h : SmoothSolution u T u₀ u₁) :
    RapidOn T (fun r n => coeff (velocity u r) n) := by
  apply rapid_of_weighted
  intro k
  obtain ⟨f, hf, he⟩ := h.exists_weighted_field k
  exact ⟨velocity f, Strip.smooth_velocity hf,
    fun n => Strip.velocity_coeff_scale hf h.smooth (he n)⟩

end SmoothSolution
end Kirchhoff
