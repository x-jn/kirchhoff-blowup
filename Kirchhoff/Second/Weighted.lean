module

public import Kirchhoff.Second.Basic

@[expose] public section

/-! # Loss of derivatives on the two active frequencies

The energy distance dominates each distance with nonnegative loss.
On the common two-mode subspace the reverse bound costs at most the
largest physical frequency raised to the loss exponent.
-/

noncomputable section

namespace Kirchhoff.Second

private theorem ge_one (n : ℕ) : 1 ≤ freq n :=
  le_add_of_nonneg_left (Nat.cast_nonneg n)

private theorem sq_sum (z : X) :
    sq z = ∑' n, (z.1 n ^ 2 + z.2 n ^ 2) := by
  rw [sq, EnergySeq.norm_sq, EnergySeq.norm_sq,
    ← (EnergySeq.summable_sq _).tsum_add (EnergySeq.summable_sq _)]

private theorem weighted_le {s : ℝ} (hs : 0 ≤ s) (z : X) (n : ℕ) :
    freq n ^ (-2*s) * (z.1 n ^ 2 + z.2 n ^ 2) ≤ z.1 n ^ 2 + z.2 n ^ 2 :=
  mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Real.rpow_le_one_of_one_le_of_nonpos (ge_one n)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs))

/-- Convergence holds for all pairs in the energy space. -/
theorem weakGap_summable {s : ℝ} (hs : 0 ≤ s) (z w : X) :
    Summable (fun n : ℕ => freq n ^ (-2*s) * (((z - w).1 n)^2 + ((z - w).2 n)^2)) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (ge_one n)) _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (weighted_le hs (z-w)) ((z-w).1.summable_sq.add (z-w).2.summable_sq)

theorem weakGap_le_gap {s : ℝ} (hs : 0 ≤ s) (z w : X) : weakGap s z w ≤ gap z w := by
  rw [weakGap, gap, sq_sum]
  exact Real.sqrt_le_sqrt ((weakGap_summable hs z w).tsum_le_tsum (weighted_le hs (z-w))
    ((z-w).1.summable_sq.add (z-w).2.summable_sq))

@[simp] theorem weakGap_zero (z w : X) : weakGap 0 z w = gap z w := by
  simp [weakGap, gap, sq_sum]

/-- The weight on either supported mode is at least the weight at 18m.
The modal index starts at zero, so its physical frequency is n+1. -/
theorem Two.weakGap_lower {m : ℕ} {Z W : ℝ → X} {s : ℝ} (hZ : Two m Z)
    (hW : Two m W) (hm : 0 < m) (hs : 0 ≤ s) (t : ℝ) :
    (18 * (m : ℝ)) ^ (-s) * gap (Z t) (W t) ≤ weakGap s (Z t) (W t) := by
  have hM : 0 < 18 * (m : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hm)
  have root : Real.sqrt ((18 * (m : ℝ)) ^ (-2*s)) = (18 * (m : ℝ)) ^ (-s) := by
    rw [show -2*s = (-s)*((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast hM.le,
      Real.sqrt_sq (Real.rpow_nonneg hM.le _)]
  rw [gap, ← root, ← Real.sqrt_mul (Real.rpow_nonneg hM.le _), sq_sum, ← tsum_mul_left,
    weakGap]
  apply Real.sqrt_le_sqrt
  refine (((Z t-W t).1.summable_sq.add (Z t-W t).2.summable_sq).mul_left
    ((18 * (m : ℝ)) ^ (-2*s))).tsum_le_tsum ?_ (weakGap_summable hs _ _)
  intro n
  by_cases hn : n + 1 ≤ 18*m
  · have hfreq : freq n ≤ 18 * (m : ℝ) := by
      unfold freq
      exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
      (zero_lt_one.trans_le (ge_one n)) hfreq
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · obtain ⟨hz, hz'⟩ := hZ t n (by omega) (by omega)
    obtain ⟨hw, hw'⟩ := hW t n (by omega) (by omega)
    simp [hz, hz', hw, hw']


theorem weakGap_hasSum {s : ℝ} (hs : 0 ≤ s) (z w : X) :
    HasSum (fun n : ℕ => freq n ^ (-2*s) * (((z - w).1 n)^2 + ((z - w).2 n)^2))
      (weakGap s z w ^ 2) := by
  rw [weakGap, Real.sq_sqrt]
  · exact (weakGap_summable hs z w).hasSum
  · exact tsum_nonneg fun n => mul_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (ge_one n)) _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- On a common physical time strip the weighted series measures the
difference of the sine coefficients of displacement and velocity. -/
theorem Physical.weakGap_hasSum {Z W : ℝ → X} (hZ : Physical Z) (hW : Physical W)
    {s : ℝ} (hs : 0 ≤ s) (a : ℝ) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Ico 0 T) :
    let u := fun r => displacement (Z (a + r)).1
    let v := fun r => displacement (W (a + r)).1
    HasSum (fun n : ℕ => freq n ^ (-2*s) *
      (freq n ^ 2 * (coeff (u t) n - coeff (v t) n) ^ 2 +
       (coeff (velocity u t) n - coeff (velocity v t) n) ^ 2))
      (weakGap s (Z (a+t)) (W (a+t)) ^ 2) := by
  refine (Kirchhoff.Second.weakGap_hasSum hs (Z (a+t)) (W (a+t))).congr_fun fun n => ?_
  obtain ⟨hz, hz'⟩ := ((hZ a T hT).2 t ht).2 n
  obtain ⟨hw, hw'⟩ := ((hW a T hT).2 t ht).2 n
  dsimp only
  rw [← mul_pow, mul_sub, hz, hw, hz', hw']
  rfl

end Kirchhoff.Second
