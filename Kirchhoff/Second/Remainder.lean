module

public import Kirchhoff.Second.CrossBasic
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Coercivity and cancellation for the relative energy

The dependence on the first state is kept in its total energy and the
cross term. After cancellation the only time derivative tested against
the cubic remainder is the derivative of the reference displacement.
-/

noncomputable section

namespace Kirchhoff.Second

open scoped RealInnerProductSpace

/-- The constitutive map on the space of weighted displacement coefficients. -/
def stiffness (x : EnergySeq) : EnergySeq := (1 + ‖x‖ ^ 2) • x

theorem stiffness_hasFDerivAt (y : EnergySeq) :
    HasFDerivAt stiffness ((1 + ‖y‖ ^ 2) • ContinuousLinearMap.id ℝ EnergySeq +
      (2 • innerSL ℝ y).smulRight y) y :=
  ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add (1 : ℝ)).smul (hasFDerivAt_id y)

theorem stiffness_derivative (y d : EnergySeq) :
    fderiv ℝ stiffness y d = (1 + ‖y‖ ^ 2) • d + (2 * ⟪y, d⟫) • y := by
  rw [(stiffness_hasFDerivAt y).fderiv]
  simp [two_smul, two_mul]

/-- Exact Taylor remainder, valid without a bound on the two displacements. -/
theorem stiffness_remainder (x y : EnergySeq) :
    stiffness x - stiffness y - fderiv ℝ stiffness y (x - y) =
      (2 * ⟪y, x - y⟫) • (x - y) + ‖x - y‖ ^ 2 • x := by
  rw [stiffness_derivative, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm x y]
  unfold stiffness
  module

theorem rel_expand (z y : X) :
    rel z y = energy z + energy y + (‖y.1‖ ^ 2) ^ 2 - 2 * cross z y := by
  unfold rel energy cross
  rw [norm_sub_sq_real, norm_sub_sq_real]
  ring

theorem sq_le_rel (z y : X) : sq (z - y) ≤ rel z y := by
  simp only [sq, Prod.fst_sub, Prod.snd_sub, rel]
  linarith only [mul_nonneg (sq_nonneg ‖y.1‖) (sq_nonneg ‖z.1 - y.1‖),
    sq_nonneg (‖z.1‖ ^ 2 - ‖y.1‖ ^ 2)]

/-- The second-order cancellation is pointwise in the two displacements.
The vector p is supplied by the regular reference trajectory. -/
theorem remainder_expand (z y : X) (p : EnergySeq) :
    2 * ‖y.1‖ ^ 2 * (2 * ⟪y.1, p⟫) -
      2 * ((‖y.1‖ ^ 2 - ‖z.1‖ ^ 2) * ⟪z.1, p⟫ + 2 * ⟪y.1, p⟫ * ⟪z.1, y.1⟫) =
    2 * (‖z.1 - y.1‖ ^ 2 * ⟪z.1, p⟫ +
      2 * ⟪z.1 - y.1, y.1⟫ * ⟪z.1 - y.1, p⟫) := by
  rw [norm_sub_sq_real, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq]
  ring


/-- The scalar expression obtained by differentiating the majorant
is the pairing of the exact remainder with the reference derivative. -/
theorem remainder_pairing (z y : X) (p : EnergySeq) :
    2 * ‖y.1‖ ^ 2 * (2 * ⟪y.1, p⟫) -
      2 * ((‖y.1‖ ^ 2 - ‖z.1‖ ^ 2) * ⟪z.1, p⟫ + 2 * ⟪y.1, p⟫ * ⟪z.1, y.1⟫) =
      2 * ⟪stiffness z.1 - stiffness y.1 - fderiv ℝ stiffness y.1 (z.1 - y.1), p⟫ := by
  rw [remainder_expand, stiffness_remainder, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm (z.1 - y.1) y.1, add_comm]

/-- Cauchy–Schwarz leaves the norm of the reference derivative as a
single factor. This permits its time integral in the stability bound. -/
theorem remainder_abs (z y : X) (p : EnergySeq) :
    |2 * (‖z.1 - y.1‖ ^ 2 * ⟪z.1, p⟫ +
      2 * ⟪z.1 - y.1, y.1⟫ * ⟪z.1 - y.1, p⟫)| ≤
      2 * (‖z.1‖ + 2 * ‖y.1‖) * ‖p‖ * sq (z - y) := by
  let d := z.1 - y.1
  have h₁ : |‖d‖ ^ 2 * ⟪z.1, p⟫| ≤ ‖d‖ ^ 2 * (‖z.1‖ * ‖p‖) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg _)
  have h₂ : |2 * ⟪d, y.1⟫ * ⟪d, p⟫| ≤
      2 * (‖d‖ * ‖y.1‖) * (‖d‖ * ‖p‖) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))
      (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [show 2 * (‖d‖ ^ 2 * (‖z.1‖ * ‖p‖) + 2 * (‖d‖ * ‖y.1‖) * (‖d‖ * ‖p‖)) =
      2 * (‖z.1‖ + 2 * ‖y.1‖) * ‖p‖ * ‖d‖ ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

theorem remainder_uniform (z y : X) (p : EnergySeq) {M : ℝ}
    (hz : ‖z.1‖ ≤ M) (hy : ‖y.1‖ ≤ M) (hp : ‖p‖ ≤ M) :
    2 * (‖z.1 - y.1‖ ^ 2 * ⟪z.1, p⟫ +
      2 * ⟪z.1 - y.1, y.1⟫ * ⟪z.1 - y.1, p⟫) ≤ 6 * M ^ 2 * sq (z - y) := by
  have hm := (norm_nonneg _).trans hp
  refine (le_abs_self _).trans ((remainder_abs z y p).trans
    (mul_le_mul_of_nonneg_right ?_ (by unfold sq; positivity)))
  calc
    _ ≤ 2 * (M + 2 * M) * M := by gcongr
    _ = 6 * M ^ 2 := by ring

/-- A coefficient depending only on energy bounds, with no derivative
of the first state. -/
theorem remainder_bound (z y : X) (p : EnergySeq) {K L : ℝ}
    (hz : energy z ≤ K) (hy : energy y ≤ L) :
    2 * ‖y.1‖ ^ 2 * (2 * ⟪y.1, p⟫) -
      2 * ((‖y.1‖ ^ 2 - ‖z.1‖ ^ 2) * ⟪z.1, p⟫ + 2 * ⟪y.1, p⟫ * ⟪z.1, y.1⟫) ≤
    10 * (1 + K + L) * ‖p‖ * rel z y := by
  rw [remainder_expand]
  have hK : 0 ≤ K := le_trans (by unfold energy; positivity) hz
  have hL : 0 ≤ L := le_trans (by unfold energy; positivity) hy
  have h (x : X) : ‖x.1‖ ≤ 1 + energy x := by
    unfold energy
    linarith only [sq_nonneg (‖x.1‖ - 1), sq_nonneg ‖x.1‖,
      sq_nonneg ‖x.2‖, sq_nonneg (‖x.1‖ ^ 2)]
  have hc : 2 * (‖z.1‖ + 2 * ‖y.1‖) ≤ 10 * (1 + K + L) := by
    linarith only [hz, hy, hK, hL, h z, h y]
  exact (le_abs_self _).trans ((remainder_abs z y p).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (sq_le_rel z y)
      (by unfold sq; positivity) (by positivity)))

end Kirchhoff.Second
