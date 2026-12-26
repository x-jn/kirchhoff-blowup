module

public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# Spectral distance from a pair of real quasimodes

Two real trial vectors can be used together, with no lower bound on either
of their norms separately. No multiplicity or ordering hypothesis is made
on the frequencies.
-/

noncomputable section

namespace Kirchhoff.Domains.Quasimode

open scoped RealInnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : ι → ℝ} {C r : ℝ}

/-- Parseval transfers a lower bound for the distance to each eigenvalue
to a norm lower bound for the residual at spectral parameter `r²`. -/
theorem residual_lower (e : HilbertBasis ι ℝ E) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hgap : ∀ i, C * r ≤ |ν i ^ 2 - r ^ 2|)
    {f F : E} (hF : ∀ i, ⟪e i, F⟫ = (ν i ^ 2 - r ^ 2) * ⟪e i, f⟫) :
    (C * r) ^ 2 * ‖f‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  refine hasSum_le ?_ ((e.hasSum_norm_inner_sq f).mul_left _) (e.hasSum_norm_inner_sq F)
  intro i
  rw [hF, norm_mul, mul_pow ‖ν i ^ 2 - r ^ 2‖]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (mul_nonneg hC hr)
  rw [Real.norm_eq_abs]
  exact hgap i

theorem frequency_distance {a : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (h : |a ^ 2 - r ^ 2| ≤ C * r) : |a - r| ≤ C := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hr.le), mul_comm (a + r)] at h
  apply le_of_mul_le_mul_right _ hr
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (abs_nonneg _)).trans h

/-- Constant total mass and residuals of order `r` in norm give a single
coverage radius that works at every real frequency `r ≥ 1`. -/
theorem cover (e : HilbertBasis ι ℝ E) (hν : ∀ i, 0 ≤ ν i)
    {m A : ℝ} (hm : 0 < m)
    (hp : ∀ r : ℝ, 1 ≤ r → ∃ f g F G : E,
      ‖f‖ ^ 2 + ‖g‖ ^ 2 = m ∧ ‖F‖ ^ 2 + ‖G‖ ^ 2 ≤ r ^ 2 * A ∧
      (∀ i, ⟪e i, F⟫ = (ν i ^ 2 - r ^ 2) * ⟪e i, f⟫) ∧
      (∀ i, ⟪e i, G⟫ = (ν i ^ 2 - r ^ 2) * ⟪e i, g⟫)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∃ i, |ν i ^ 2 - r ^ 2| ≤ C * r ∧ |ν i - r| ≤ C := by
  obtain ⟨C, hC⟩ := exists_gt (max 1 (A / m))
  have hc := (le_max_left _ _).trans hC.le
  have hA : A < C ^ 2 * m := (div_lt_iff₀ hm).mp
    (((le_max_right _ _).trans_lt hC).trans_le (le_self_pow₀ hc (by decide)))
  have hc' := zero_lt_one.trans_le hc
  refine ⟨C, hc', fun r hr => ?_⟩
  obtain ⟨f, g, F, G, hmass, hres, hF, hG⟩ := hp r hr
  have hr' := zero_lt_one.trans_le hr
  by_contra h
  have hgap (i : ι) : C * r ≤ |ν i ^ 2 - r ^ 2| := le_of_not_gt fun hi =>
    h ⟨i, hi.le, frequency_distance (hν i) hr' hi.le⟩
  have hb := add_le_add (residual_lower e hc'.le hr'.le hgap hF)
    (residual_lower e hc'.le hr'.le hgap hG)
  rw [← mul_add, hmass, mul_pow, mul_comm (C ^ 2), mul_assoc] at hb
  exact (mul_lt_mul_of_pos_left hA (sq_pos_of_pos hr')).not_ge (hb.trans hres)

end Kirchhoff.Domains.Quasimode
