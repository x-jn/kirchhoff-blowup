module

public import Kirchhoff.Statement
public import Kirchhoff.Dynamics.Flow
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Dilation of the two-mode flow

The first coordinate is displacement multiplied by physical frequency.
Rescaling it and the velocity by different powers of the constant term
of the coefficient transfers the normalized flow to the string. The
integer frequency dilation affects time alone.
-/

noncomputable section
namespace Kirchhoff.Second.Dilate

/-- The sequence index of a physical frequency is one less than its value. -/
def index (m : ℕ) : Fin 2 → ℕ := ![5*m - 1, 18*m - 1]

theorem injective {m : ℕ} (hm : 0 < m) : Function.Injective (index m) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [index] at hij ⊢ <;> omega

theorem freq_index {m : ℕ} (hm : 0 < m) (i : Fin 2) :
    freq (index m i) = 5 * (m : ℝ) * (![1, 18/5] : Fin 2 → ℝ) i := by
  fin_cases i
  · simp [index, freq, Nat.cast_sub (show 1 ≤ 5 * m by omega)]
  · simp [index, freq, Nat.cast_sub (show 1 ≤ 18 * m by omega)]
    ring

/-- The normalized clock is zero at the prescribed separation time. -/
def tau (m : ℕ) (T t : ℝ) : ℝ :=
  5 * (m : ℝ) * (t - T) / Real.sqrt (1/2000)

/-- The canonical coordinates after changing the coefficient to 1 + S. -/
def rescale (z : Modal.State (Fin 2)) : Modal.State (Fin 2) :=
  (fun i => z.1 i / Real.sqrt (1/2000), fun i => z.2 i / (1/2000))

def curve (m : ℕ) (T : ℝ) (W : ℝ → Modal.State (Fin 2)) (t : ℝ) :=
  rescale (W (tau m T t))

theorem hasDerivAt_tau (m : ℕ) (T t : ℝ) :
    HasDerivAt (tau m T) (5 * (m : ℝ) / Real.sqrt (1/2000)) t := by
  have hd := (((hasDerivAt_id' t).sub_const T).const_mul (5 * (m : ℝ))).div_const
    (Real.sqrt (1/2000))
  rw [mul_one] at hd
  exact hd

theorem sum_pos (z : Modal.State (Fin 2)) :
    (∑ i, (rescale z).1 i ^ 2) = (∑ i, z.1 i ^ 2) / (1/2000) := by
  simp only [rescale, div_pow, Real.sq_sqrt (show 0 ≤ (1 : ℝ) / 2000 by norm_num),
    ← Finset.sum_div]

theorem sum_vel (z : Modal.State (Fin 2)) :
    (∑ i, (rescale z).2 i ^ 2) = (∑ i, z.2 i ^ 2) / (1/2000) ^ 2 := by
  simp only [rescale, div_pow, ← Finset.sum_div]

theorem coeff (z : Modal.State (Fin 2)) :
    Modal.coeff 1 (rescale z) = Modal.coeff (1/2000) z / (1/2000) := by
  rw [Modal.coeff, sum_pos, Modal.coeff]
  ring

theorem energy_rescale (z : Modal.State (Fin 2)) :
    Modal.energy 1 (rescale z) = Modal.energy (1/2000) z / (1/2000) ^ 2 := by
  rw [Modal.energy, sum_pos, sum_vel, Modal.energy]
  ring

theorem energy {z : Modal.State (Fin 2)} (h : Modal.energy (1/2000) z = 1001/2000) :
    Modal.energy 1 (rescale z) = 2002000 := by
  rw [energy_rescale, h]
  norm_num


private theorem position_factor (u v a : ℝ) :
    u * v * (a / Real.sqrt (1/2000)) / Real.sqrt (1/2000) =
      a * u * (v / (1/2000)) := by
  rw [← mul_div_assoc, div_div, Real.mul_self_sqrt (show 0 ≤ (1 : ℝ) / 2000 by norm_num)]
  ring

private theorem velocity_factor (u q x a : ℝ) :
    -u * q * x * (a / Real.sqrt (1/2000)) / (1/2000) =
      -(a * u) * (q / (1/2000)) * (x / Real.sqrt (1/2000)) := by
  ring

/-- The two normalized component equations become exactly the modal
equations on the positive integer frequencies of the string. -/
theorem solves {m : ℕ} (hm : 0 < m) (T : ℝ) {W : ℝ → Modal.State (Fin 2)}
    (hW : ∀ t, HasDerivAt W (Modal.field (1/2000) ![1,18/5] (W t)) t) (t : ℝ) :
    HasDerivAt (curve m T W) (Modal.field 1 (freq ∘ index m) (curve m T W t)) t := by
  obtain ⟨hx, hp⟩ := Modal.hasDerivAt_field_iff.mp (hW (tau m T t))
  have ht := hasDerivAt_tau m T t
  refine Modal.hasDerivAt_field_iff.mpr ⟨?_, ?_⟩
  · intro i
    have hd := ((hx i).comp t ht).div_const (Real.sqrt (1/2000))
    rw [position_factor] at hd
    rw [Function.comp_apply, freq_index hm]
    exact hd
  · intro i
    have hd := ((hp i).comp t ht).div_const (1/2000)
    rw [velocity_factor] at hd
    rw [Function.comp_apply, freq_index hm, curve, coeff]
    exact hd

end Kirchhoff.Second.Dilate
