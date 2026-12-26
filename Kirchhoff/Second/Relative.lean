module

public import Kirchhoff.Second.Remainder
public import Kirchhoff.Second.Cross
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Relative energy and stability on a regular interval

The initial energy of the weak trajectory is kept fixed in a differentiable
majorant of the relative energy. Its derivative uses the modal cross term
and the strain of the regular trajectory alone.
-/

noncomputable section
namespace Kirchhoff.Second
open Set
open scoped RealInnerProductSpace

private theorem relative_gronwall {τ c : ℝ} {F : ℝ → ℝ}
    (hc : 0 ≤ c) (hF : ContinuousOn F (Icc 0 τ)) (h0 : 0 ≤ F 0)
    (hD : ∀ t ∈ Ioo 0 τ, ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ c * F t)
    {t : ℝ} (ht : t ∈ Icc 0 τ) : F t ≤ Real.exp (c * τ) * F 0 := by
  let g := fun r : ℝ => Real.exp (-(c * r)) * F r
  have hg : ContinuousOn g (Icc 0 τ) :=
    ((continuousOn_const.mul continuousOn_id).neg.rexp).mul hF
  have hder (r : ℝ) (hr : r ∈ interior (Icc 0 τ)) :
      DifferentiableAt ℝ g r ∧ deriv g r ≤ 0 := by
    rw [interior_Icc] at hr
    obtain ⟨d, hd, hb⟩ := hD r hr
    have he := (((hasDerivAt_id' r).const_mul c).neg.exp).mul hd
    refine ⟨he.differentiableAt, ?_⟩
    refine he.deriv.trans_le ?_
    simp only [Pi.neg_apply, mul_one]
    linarith only [mul_nonneg (Real.exp_pos (-(c * r))).le (sub_nonneg.mpr hb)]
  have hg' : AntitoneOn g (Icc 0 τ) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hg
      (fun r hr => (hder r hr).1.differentiableWithinAt) (fun r hr => (hder r hr).2)
  have h := hg' (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [g, mul_zero, inv_one, Real.exp_zero, one_mul, Real.exp_neg] at h
  exact ((inv_mul_le_iff₀ (Real.exp_pos _)).mp h).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc)) h0)

/-- The weak energy in this upper bound is evaluated only at time zero. -/
def majorant (V Y : ℝ → X) (t : ℝ) : ℝ :=
  energy (V 0) + energy (Y 0) + (‖(Y t).1‖ ^ 2) ^ 2 - 2 * cross (V t) (Y t)

variable {τ : ℝ} {V Y : ℝ → X}

theorem Weak.continuousOn_majorant (hV : Weak τ V) (hY : Weak τ Y) :
    ContinuousOn (majorant V Y) (Icc 0 τ) :=
  (continuousOn_const.add ((hY.cont.fst.norm.pow 2).pow 2)).sub
    (continuousOn_const.mul (hV.continuousOn_cross hY))

/-- The regular energy is constant, so the difference between the majorant
and the relative energy is the loss of weak energy since the initial time. -/
theorem Regular.majorant_eq (hY : Regular τ Y) (V : ℝ → X) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    majorant V Y t = rel (V t) (Y t) + (energy (V 0) - energy (V t)) := by
  rw [majorant, rel_expand, hY.conserved t ht]
  ring

theorem Regular.rel_le_majorant (hY : Regular τ Y) (V : ℝ → X)
    (he : ∀ t ∈ Icc 0 τ, energy (V t) ≤ energy (V 0)) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    rel (V t) (Y t) ≤ majorant V Y t := by
  rw [hY.majorant_eq V ht]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (he t ht))

private theorem majorant_deriv (hY : Regular τ Y) {t : ℝ} (ht : t ∈ Ioo 0 τ) {d : ℝ}
    (hd : HasDerivAt (fun r => cross (V r) (Y r)) d t) :
    HasDerivAt (majorant V Y)
      (2 * ‖(Y t).1‖ ^ 2 * (2 * ⟪(Y t).1, hY.tangent t⟫) - 2 * d) t := by
  have hsq := (hY.hasDerivAt_sq ht).pow 2
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hsq
  exact (hsq.const_add (energy (V 0) + energy (Y 0))).sub (hd.const_mul 2)

private theorem majorant_bound (hY : Regular τ Y) (hV : Weak τ V) {K : ℝ}
    (hK : energy (V 0) ≤ K) (he : ∀ t ∈ Icc 0 τ, energy (V t) ≤ energy (V 0))
    {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    DifferentiableAt ℝ (majorant V Y) t ∧
      deriv (majorant V Y) t ≤
        10 * (1 + K + energy (Y 0)) * ‖hY.tangent t‖ * rel (V t) (Y t) := by
  have h := majorant_deriv hY ht (hV.hasDerivAt_cross hY ht)
  have ht' := Ioo_subset_Icc_self ht
  exact ⟨h.differentiableAt, h.deriv.trans_le (remainder_bound _ _ _
    ((he t ht').trans hK) (hY.conserved t ht').le)⟩

private theorem rel_continuousOn (hV : Weak τ V) (hY : Weak τ Y) :
    ContinuousOn (fun r => rel (V r) (Y r)) (Icc 0 τ) := by
  unfold rel
  have hv := hV.cont
  have hy := hY.cont
  fun_prop

section Comparison

variable (hY : Regular τ Y) (hV : Weak τ V) {K : ℝ}
    (hK : energy (V 0) ≤ K) (he : ∀ t ∈ Icc 0 τ, energy (V t) ≤ energy (V 0))

include hY hV hK he

/-- The coefficient in this integral inequality depends solely on the
two initial energy bounds. The integrand uses the regular tangent. -/
theorem Regular.relative_integral {t : ℝ} (ht : t ∈ Icc 0 τ) :
    rel (V t) (Y t) ≤ rel (V 0) (Y 0) +
      10 * (1 + K + energy (Y 0)) *
        ∫ r in (0 : ℝ)..t, ‖hY.tangent r‖ * rel (V r) (Y r) := by
  let c := 10 * (1 + K + energy (Y 0))
  let f := fun r => c * (‖hY.tangent r‖ * rel (V r) (Y r))
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 τ := Icc_subset_Icc_right ht.2
  have hsub' : Ioo (0 : ℝ) t ⊆ Ioo 0 τ := Ioo_subset_Ioo_right ht.2
  have hf : ContinuousOn f (Icc 0 τ) := continuousOn_const.mul
    (hY.tangent_continuousOn.norm.mul (rel_continuousOn hV hY.toWeak))
  have h : majorant V Y t - majorant V Y 0 ≤ ∫ r in (0 : ℝ)..t, f r := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := deriv (majorant V Y))
      ht.1 ((hV.continuousOn_majorant hY.toWeak).mono hsub) ?_ (hf.mono hsub).integrableOn_Icc ?_
    · intro r hr
      exact (majorant_bound hY hV hK he (hsub' hr)).1.hasDerivAt.hasDerivWithinAt
    · intro r hr
      rw [show f r = c * ‖hY.tangent r‖ * rel (V r) (Y r) by rw [mul_assoc]]
      exact (majorant_bound hY hV hK he (hsub' hr)).2
  have hzero : majorant V Y 0 = rel (V 0) (Y 0) := (rel_expand _ _).symm
  unfold f at h
  rw [hzero, intervalIntegral.integral_const_mul] at h
  exact (hY.rel_le_majorant V he ht).trans (sub_le_iff_le_add'.mp h)

/-- A bound uniform in the weak trajectory as long as its initial energy
is bounded. The loss of weak energy only improves the comparison. -/
theorem Regular.relative_exponential (hτ : 0 < τ) {M : ℝ} (hM : 0 ≤ M)
    (hM' : ∀ r ∈ Icc 0 τ, ‖hY.tangent r‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    rel (V t) (Y t) ≤ Real.exp (10 * (1 + K + energy (Y 0)) * M * τ) * rel (V 0) (Y 0) := by
  have hzero : majorant V Y 0 = rel (V 0) (Y 0) := by
    rw [hY.majorant_eq V (left_mem_Icc.mpr hτ.le), sub_self, add_zero]
  have h0 : 0 ≤ majorant V Y 0 := by rw [hzero]; unfold rel; positivity
  have hK' : 0 ≤ K := le_trans (by unfold energy; positivity) hK
  have hE : 0 ≤ energy (Y 0) := by unfold energy; positivity
  let c := 10 * (1 + K + energy (Y 0))
  have hc : 0 ≤ c := by unfold c; positivity
  rw [← hzero]
  refine (hY.rel_le_majorant V he ht).trans
    (relative_gronwall (mul_nonneg hc hM) (hV.continuousOn_majorant hY.toWeak) h0 ?_ ht)
  intro r hr
  have hr' := Ioo_subset_Icc_self hr
  obtain ⟨hder, hb⟩ := majorant_bound hY hV hK he hr
  refine ⟨_, hder.hasDerivAt, hb.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hM' r hr') hc)
    (hY.rel_le_majorant V he hr') (by unfold rel; positivity) (mul_nonneg hc hM)

end Comparison

/-- Stability for all energy-bounded weak comparisons on the closed
regular interval, with a constant chosen before the weak trajectory. -/
theorem Regular.stability (hY : Regular τ Y) (hτ : 0 < τ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ → X, Weak τ V → energy (V 0) ≤ K →
      (∀ t ∈ Icc 0 τ, energy (V t) ≤ energy (V 0)) →
      ∀ t ∈ Icc 0 τ, sq (V t - Y t) ≤ C * rel (V 0) (Y 0) := by
  obtain ⟨M, hM, hM'⟩ := hY.tangent_bound
  refine ⟨Real.exp (10 * (1 + K + energy (Y 0)) * M * τ), Real.exp_pos _,
    fun V hV hK he t ht => ?_⟩
  exact (sq_le_rel _ _).trans (hY.relative_exponential hV hK he hτ hM hM' ht)

end Kirchhoff.Second
