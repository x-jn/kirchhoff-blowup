module

public import Kirchhoff.Second.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # A common time modulus for each physical mode

The derivative bounds depend only on the energy ceiling and on the chosen
frequency. They hold on the whole real line, including times past the
accumulation time of the limiting solution.
-/

noncomputable section
namespace Kirchhoff.Second

open Set
open scoped NNReal

/-- A common Lipschitz constant for both components at physical frequency
`freq n = n + 1`. -/
def modeLip (M : ℝ) (n : ℕ) : ℝ≥0 :=
  (freq n * (1 + M) * Real.sqrt M).toNNReal

theorem modeLip_eq {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    (modeLip M n : ℝ) = freq n * (1 + M) * Real.sqrt M :=
  Real.coe_toNNReal _ (by unfold freq; positivity)

theorem energy_controls_components {z : X} {M : ℝ} (h : energy z ≤ M) :
    ‖z.1‖ ^ 2 ≤ M ∧ ‖z.2‖ ^ 2 ≤ M := by
  unfold energy at h
  constructor <;> linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, sq_nonneg (‖z.1‖ ^ 2)]

theorem energy_controls_modes {z : X} {M : ℝ} (h : energy z ≤ M) (n : ℕ) :
    |z.1 n| ≤ Real.sqrt M ∧ |z.2 n| ≤ Real.sqrt M := by
  obtain ⟨h₁,h₂⟩ := energy_controls_components h
  simp only [← Real.norm_eq_abs]
  exact ⟨(lp.norm_apply_le_norm (by norm_num) z.1 n).trans (Real.le_sqrt_of_sq_le h₁),
    (lp.norm_apply_le_norm (by norm_num) z.2 n).trans (Real.le_sqrt_of_sq_le h₂)⟩

/-- Uniform in the number and the location of the other excited modes. -/
theorem Global.lipschitz_modes {Z : ℝ → X} (hZ : Global Z) {M : ℝ}
    (h : energy (Z 0) ≤ M) (n : ℕ) :
    LipschitzWith (modeLip M n) (fun t => (Z t).1 n) ∧
    LipschitzWith (modeLip M n) (fun t => (Z t).2 n) := by
  have hM : 0 ≤ M := (sq_nonneg _).trans (energy_controls_components h).1
  have hf : 0 ≤ freq n := by unfold freq; positivity
  have hE (t : ℝ) := (hZ.conserved t).trans_le h
  have dx (t : ℝ) := hasDerivWithinAt_univ.mp (hZ.ode t (mem_univ t) n).1
  have dv (t : ℝ) := hasDerivWithinAt_univ.mp (hZ.ode t (mem_univ t) n).2
  constructor
  · apply lipschitzWith_of_nnNorm_deriv_le fun t => (dx t).differentiableAt
    intro t
    change ‖deriv (fun r => (Z r).1 n) t‖ ≤ (modeLip M n : ℝ)
    rw [(dx t).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hf, modeLip_eq hM]
    exact mul_le_mul (le_mul_of_one_le_right hf (by linarith))
      (energy_controls_modes (hE t) n).2 (abs_nonneg _) (by positivity)
  · apply lipschitzWith_of_nnNorm_deriv_le fun t => (dv t).differentiableAt
    intro t
    change ‖deriv (fun r => (Z r).2 n) t‖ ≤ (modeLip M n : ℝ)
    rw [(dv t).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hf,
      abs_of_nonneg (by positivity : 0 ≤ 1 + ‖(Z t).1‖ ^ 2), modeLip_eq hM]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add_right (energy_controls_components (hE t)).1 _) hf)
      (energy_controls_modes (hE t) n).1 (abs_nonneg _) (by positivity)

end Kirchhoff.Second
