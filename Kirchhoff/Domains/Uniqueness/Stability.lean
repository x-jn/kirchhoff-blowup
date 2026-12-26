module

public import Kirchhoff.Domains.Uniqueness.Comparison

@[expose] public section

/-!
# Stability up to every compact common time interval

All the coefficients in the relative energy estimate are continuous
along strong trajectories. We only need their boundedness on the common
interval ending at the comparison time.
-/

noncomputable section

namespace Kirchhoff.Domains.StrongPath

open Set
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {T S t : ℝ}
  (a : StrongPath Ω T) (b : StrongPath Ω S)

def rate (t : ℝ) : ℝ :=
  |a.dc t| + a.c t + (‖V.grad (a.u t)‖ + ‖V.grad (b.u t)‖) * ‖b.lap t‖

theorem continuous_rate (ht : t ∈ Ico 0 T) (hs : t ∈ Ico 0 S) :
    ContinuousOn (a.rate b) (Icc 0 t) := by
  have ha : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hb : Icc 0 t ⊆ Ico 0 S := Icc_subset_Ico_right hs.2
  exact ((a.continuous_dc.mono ha).abs.add (a.continuous_c.mono ha)).add
    ((((V.gradient Ω).continuous.comp_continuousOn (a.cu.mono ha)).norm.add
      ((V.gradient Ω).continuous.comp_continuousOn (b.cu.mono hb)).norm).mul
        (b.cl.mono hb).norm)

private theorem c_sub (t : ℝ) :
    |b.c t - a.c t| ≤ (‖V.grad (a.u t)‖ + ‖V.grad (b.u t)‖) * ‖a.u t - b.u t‖ := by
  rw [abs_sub_comm, c, c, add_sub_add_left_eq_sub, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖V.grad (a.u t)‖ + ‖V.grad (b.u t)‖)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [V.grad, V.grad, ← map_sub]
  exact WithLp.norm_snd_le _ (↑(a.u t - b.u t) : Pair Ω)

private theorem bound {q p r k : ℝ} (x : V Ω) (w l : H Ω) (hq : 1 ≤ q) (hk : 0 ≤ k)
    (hp : |p| ≤ k * ‖x‖) :
    |r * ‖x‖ ^ 2 + 2 * q * ⟪V.val x, w⟫ + 2 * p * ⟪w, l⟫| ≤
      (|r| + q + k * ‖l‖) * (‖w‖ ^ 2 + q * ‖x‖ ^ 2) := by
  have hq' : 0 ≤ q := zero_le_one.trans hq
  have h₀ := le_mul_of_one_le_left (sq_nonneg ‖x‖) hq
  have h₁ : 2 * ‖x‖ * ‖w‖ ≤ ‖w‖ ^ 2 + q * ‖x‖ ^ 2 := by
    linarith only [two_mul_le_add_sq ‖x‖ ‖w‖, h₀]
  have hv : ‖V.val x‖ ≤ ‖x‖ := WithLp.norm_fst_le _ (↑x : Pair Ω)
  have h₂ := (abs_real_inner_le_norm (V.val x) w).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have h₃ : |2 * q * ⟪V.val x, w⟫| ≤ q * (‖w‖ ^ 2 + q * ‖x‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q)]
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
      (by rw [show 2 * q * (‖x‖ * ‖w‖) = q * (2 * ‖x‖ * ‖w‖) by ring]
          exact mul_le_mul_of_nonneg_left h₁ hq')
  have h₄ : |2 * p * ⟪w, l⟫| ≤ k * ‖l‖ * (‖w‖ ^ 2 + q * ‖x‖ ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * (k * ‖x‖) * (‖w‖ * ‖l‖) := mul_le_mul
        (mul_le_mul_of_nonneg_left hp (by norm_num)) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
      _ = k * ‖l‖ * (2 * ‖x‖ * ‖w‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h₅ : |r * ‖x‖ ^ 2| ≤ |r| * (‖w‖ ^ 2 + q * ‖x‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
    exact mul_le_mul_of_nonneg_left (h₀.trans (le_add_of_nonneg_left (sq_nonneg _)))
      (abs_nonneg _)
  rw [add_mul (|r| + q), add_mul |r|]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₅ h₃)) h₄)

theorem change_bound (t : ℝ) : |a.change b t| ≤ a.rate b t * a.energy b t :=
  bound _ _ _ (a.c_ge t) (by positivity) (a.c_sub b t)

theorem energy_nonneg (t : ℝ) : 0 ≤ a.energy b t :=
  add_nonneg (sq_nonneg _) (mul_nonneg (zero_le_one.trans (a.c_ge t)) (sq_nonneg _))

theorem energy_zero_iff (t : ℝ) : a.energy b t = 0 ↔ a.state t = b.state t := by
  have hc : 0 < a.c t := zero_lt_one.trans_le (a.c_ge t)
  rw [energy, add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg hc.le (sq_nonneg _)),
    mul_eq_zero, or_iff_right hc.ne', sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero, state, state, Prod.mk.injEq, and_comm]

/-- Uniqueness of both components on the whole common interval. -/
theorem unique (h0 : a.state 0 = b.state 0) (ht : t ∈ Ico 0 T) (hs : t ∈ Ico 0 S) :
    a.state t = b.state t := by
  have ha : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hb : Icc 0 t ⊆ Ico 0 S := Icc_subset_Ico_right hs.2
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (a.continuous_rate b ht hs)
  have he : ContinuousOn (a.energy b) (Icc 0 t) := fun _ hr =>
    (a.deriv_energy b (ha hr) (hb hr)).continuousWithinAt.mono Icc_subset_Ici_self
  apply (a.energy_zero_iff b t).mp
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := a.change b) (K := K) he _ ((a.energy_zero_iff b 0).mpr h0) _
    t (right_mem_Icc.mpr ht.1)
  · intro r hr
    have hr' := Ico_subset_Icc_self hr
    exact (a.deriv_energy b (ha hr') (hb hr')).mono (Ici_subset_Ici.mpr hr.1)
  · intro r hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a.energy_nonneg b r)]
    exact (a.change_bound b r).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hK r (Ico_subset_Icc_self hr))) (a.energy_nonneg b r))

end Kirchhoff.Domains.StrongPath
