module

public import Kirchhoff.Second.WeakForm
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# The variational equation and the modal definition of weak solutions

Both the state and the tests have the regularity of an energy-space
curve. One inverse frequency weight can be transferred from either
argument of the inner product to the other. This gives integration by
parts with the test velocity using only a dual derivative of the state
velocity. Conversely, a primitive of a mean-zero curve is an admissible
test and determines this dual derivative.
-/

noncomputable section
namespace Kirchhoff.Second

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {T t : ℝ} {Z Φ : ℝ → X}

/-- The inverse frequency weights act by a bounded linear map on the pivot space. -/
def unweightL : EnergySeq →L[ℝ] EnergySeq :=
  let L : EnergySeq →ₗ[ℝ] EnergySeq := {
    toFun := unweight
    map_add' := by
      intro x y
      apply lp.ext
      funext n
      change (x n + y n) / freq n = x n / freq n + y n / freq n
      exact add_div _ _ _
    map_smul' := by
      intro a x
      apply lp.ext
      funext n
      change a * x n / freq n = a * (x n / freq n)
      exact mul_div_assoc _ _ _
  }
  L.mkContinuous 1 (fun x => by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EnergySeq.norm_sq, EnergySeq.norm_sq]
    refine Summable.tsum_le_tsum (fun n => ?_) (EnergySeq.summable_sq _) (EnergySeq.summable_sq _)
    have h : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    change (x n / freq n) ^ 2 ≤ x n ^ 2
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ h))

@[simp] theorem unweightL_apply (x : EnergySeq) : unweightL x = unweight x := rfl

/-- Continuity of the weighted displacement and velocity, together with
the strong time derivative of the displacement in the pivot Hilbert space. -/
structure EnergyCurve (T : ℝ) (Z : ℝ → X) : Prop where
  cont : ContinuousOn Z (Icc 0 T)
  time : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => unweight (Z r).1) (Z t).2 (Icc 0 T) t

/-- The weak integral identity for every energy-space test whose displacement
vanishes at both ends of the time interval. -/
structure Variational (T : ℝ) (Z : ℝ → X) : Prop extends EnergyCurve T Z where
  test : ∀ Φ : ℝ → X, EnergyCurve T Φ → (Φ 0).1 = 0 → (Φ T).1 = 0 →
    (∫ r in (0 : ℝ)..T, ⟪(Z r).2, (Φ r).2⟫) =
      ∫ r in (0 : ℝ)..T, (1 + ‖(Z r).1‖ ^ 2) * ⟪(Z r).1, (Φ r).1⟫

theorem Weak.energyCurve (h : Weak T Z) : EnergyCurve T Z :=
  ⟨h.cont, fun _ ht => h.h_derivative ht⟩

/-- Differentiate the pairing by moving the inverse frequency weight onto
the argument whose difference quotient is being taken. -/
theorem Weak.pairing_derivative (h : Weak T Z) (hΦ : EnergyCurve T Φ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => ⟪(Z r).2, unweight (Φ r).1⟫)
      (⟪(Z t).2, (Φ t).2⟫ - (1 + ‖(Z t).1‖ ^ 2) * ⟪(Z t).1, (Φ t).1⟫) (Icc 0 T) t := by
  let V := fun r => unweight (Z r).2
  let U := fun r => unweight (Φ r).1
  have hs (r : ℝ) :
      slope (fun s => ⟪(Z s).2, unweight (Φ s).1⟫) t r =
        ⟪(Z t).2, slope U t r⟫ + ⟪slope V t r, (Φ r).1⟫ := by
    simp only [slope_def_module, U, V, smul_eq_mul, real_inner_smul_right, real_inner_smul_left,
      inner_sub_left, inner_sub_right, inner_unweight]
    ring
  have hc := (hΦ.cont.fst t ht).mono (sdiff_subset (t := {t}))
  have h₁ := hasDerivWithinAt_iff_tendsto_slope.mp (hΦ.time t ht)
  have h₂ := hasDerivWithinAt_iff_tendsto_slope.mp (h.dual_derivative ht)
  have hlim := ((tendsto_const_nhds (x := (Z t).2)).inner (𝕜 := ℝ) h₁).add
    (h₂.inner (𝕜 := ℝ) hc.tendsto)
  rw [real_inner_smul_left, neg_mul, ← sub_eq_add_neg] at hlim
  exact hasDerivWithinAt_iff_tendsto_slope.mpr (hlim.congr (fun r => (hs r).symm))

private theorem integral_pair (hT : 0 ≤ T) {f a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt f (a r - b r) (Icc 0 T) r) (he : f T = f 0) :
    (∫ r in (0 : ℝ)..T, a r) = ∫ r in (0 : ℝ)..T, b r := by
  have hc : ContinuousOn f (Icc 0 T) := fun r hr => (hd r hr).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc
    (fun r hr => (hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    ((ha.sub hb).intervalIntegrable_of_Icc hT)
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable_of_Icc hT)
    (hb.intervalIntegrable_of_Icc hT), he, sub_self] at hi
  exact sub_eq_zero.mp hi

theorem Weak.variational (h : Weak T Z) (hT : 0 ≤ T) : Variational T Z := by
  refine ⟨h.energyCurve, ?_⟩
  intro Φ hΦ h₀ h₁
  apply integral_pair (f := fun r => ⟪(Z r).2, unweight (Φ r).1⟫) hT
    (h.cont.snd.inner (𝕜 := ℝ) hΦ.cont.snd)
    ((continuousOn_const.add (h.cont.fst.norm.pow 2)).mul
      (h.cont.fst.inner (𝕜 := ℝ) hΦ.cont.fst))
    (fun _ hr => h.pairing_derivative hΦ hr)
  rw [h₀, h₁, show unweight 0 = 0 from unweightL.map_zero, inner_zero_right, inner_zero_right]

/-- Testing with a curve having one more spatial derivative in its
velocity permits a direct comparison with a vector-valued primitive. -/
private theorem Variational.test_primitive (h : Variational T Z) {Y V : ℝ → EnergySeq}
    (hV : ContinuousOn V (Icc 0 T))
    (hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt Y (V r) (Icc 0 T) r)
    (h₀ : Y 0 = 0) (h₁ : Y T = 0) :
    (∫ r in (0 : ℝ)..T, ⟪unweight (Z r).2, V r⟫) =
      ∫ r in (0 : ℝ)..T, (1 + ‖(Z r).1‖ ^ 2) * ⟪(Z r).1, Y r⟫ := by
  let Φ : ℝ → X := fun r => (Y r, unweight (V r))
  have hc : ContinuousOn Y (Icc 0 T) := fun r hr => (hd r hr).continuousWithinAt
  have hΦ : EnergyCurve T Φ :=
    ⟨hc.prodMk (unweightL.continuous.comp_continuousOn hV),
      fun r hr => unweightL.hasFDerivAt.comp_hasDerivWithinAt r (hd r hr)⟩
  simp_rw [← inner_unweight]
  exact h.test Φ hΦ h₀ h₁

private theorem Variational.pairing_zero (h : Variational T Z) (hT : 0 ≤ T)
    {A V : ℝ → EnergySeq}
    (ha : ∀ r ∈ Icc 0 T, HasDerivWithinAt A ((-(1 + ‖(Z r).1‖ ^ 2)) • (Z r).1) (Icc 0 T) r)
    (hV : ContinuousOn V (Icc 0 T)) (h₁ : (∫ r in (0 : ℝ)..T, V r) = 0) :
    (∫ r in (0 : ℝ)..T, ⟪unweight (Z r).2 - A r, V r⟫) = 0 := by
  let Y (t : ℝ) := ∫ r in (0 : ℝ)..t, V r
  have hd (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivWithinAt Y (V r) (Icc 0 T) r :=
    integral_derivative_on hV hr
  have h₀ : Y 0 = 0 := by simp [Y]
  have hY : ContinuousOn Y (Icc 0 T) := fun r hr => (hd r hr).continuousWithinAt
  have hA : ContinuousOn A (Icc 0 T) := fun r hr => (ha r hr).continuousWithinAt
  have hU : ContinuousOn (fun r => unweight (Z r).2) (Icc 0 T) :=
    unweightL.continuous.comp_continuousOn h.cont.snd
  have h₁' : Y T = 0 := h₁
  have he : (∫ r in (0 : ℝ)..T, ⟪A r, V r⟫) =
      ∫ r in (0 : ℝ)..T, (1 + ‖(Z r).1‖ ^ 2) * ⟪(Z r).1, Y r⟫ := by
    apply integral_pair (f := fun r => ⟪A r, Y r⟫) hT (hA.inner (𝕜 := ℝ) hV)
      ((continuousOn_const.add (h.cont.fst.norm.pow 2)).mul (h.cont.fst.inner (𝕜 := ℝ) hY))
    · intro r hr
      apply ((ha r hr).inner ℝ (hd r hr)).congr_deriv
      rw [real_inner_smul_left, neg_mul, sub_eq_add_neg]
      rfl
    · rw [h₀, h₁', inner_zero_right, inner_zero_right]
  simp_rw [inner_sub_left]
  rw [intervalIntegral.integral_sub ((hU.inner (𝕜 := ℝ) hV).intervalIntegrable_of_Icc hT)
    ((hA.inner (𝕜 := ℝ) hV).intervalIntegrable_of_Icc hT), he, h.test_primitive hV hd h₀ h₁',
    sub_self]

/-- Adjust the constant of integration so the discrepancy has zero mean. -/
private theorem mean_primitive (hT : 0 < T) {f g : ℝ → EnergySeq}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    ∃ A : ℝ → EnergySeq, (∀ r ∈ Icc 0 T, HasDerivWithinAt A (g r) (Icc 0 T) r) ∧
      (∫ r in (0 : ℝ)..T, f r - A r) = 0 := by
  let P (t : ℝ) := ∫ r in (0 : ℝ)..t, g r
  let c := T⁻¹ • (∫ r in (0 : ℝ)..T, f r - P r)
  have hd (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivWithinAt P (g r) (Icc 0 T) r :=
    integral_derivative_on hg hr
  have hP : ContinuousOn P (Icc 0 T) := fun r hr => (hd r hr).continuousWithinAt
  refine ⟨fun r => P r + c, fun r hr => (hd r hr).add_const c, ?_⟩
  simp_rw [← sub_sub]
  rw [intervalIntegral.integral_sub (f := fun r => f r - P r) (g := fun _ => c)
    ((hf.sub hP).intervalIntegrable_of_Icc hT.le) intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
  exact sub_eq_zero.mpr (smul_inv_smul₀ hT.ne' _).symm

theorem Variational.dual_derivative (h : Variational T Z) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => unweight (Z r).2)
      ((-(1 + ‖(Z t).1‖ ^ 2)) • (Z t).1) (Icc 0 T) t := by
  let f : ℝ → EnergySeq := fun r => unweight (Z r).2
  let g : ℝ → EnergySeq := fun r => (-(1 + ‖(Z r).1‖ ^ 2)) • (Z r).1
  have hf : ContinuousOn f (Icc 0 T) := unweightL.continuous.comp_continuousOn h.cont.snd
  have hg : ContinuousOn g (Icc 0 T) :=
    (continuousOn_const.add (h.cont.fst.norm.pow 2)).neg.smul h.cont.fst
  obtain ⟨A, ha, hi⟩ := mean_primitive hT hf hg
  have hc : ContinuousOn A (Icc 0 T) := fun r hr => (ha r hr).continuousWithinAt
  have hd : ContinuousOn (fun r => f r - A r) (Icc 0 T) := hf.sub hc
  have hz : (∫ r in (0 : ℝ)..T, ‖f r - A r‖ ^ 2) = 0 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact h.pairing_zero hT.le ha hd hi
  refine (ha t ht).congr_of_mem ?_ ht
  intro r hr
  by_contra hn
  have hp : 0 < ‖f r - A r‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  exact hz.not_gt (intervalIntegral.integral_pos hT (hd.norm.pow 2)
    (fun _ _ => sq_nonneg _) ⟨r, hr, hp⟩)

private theorem coordinate_of_unweight {f : ℝ → EnergySeq} {v : EnergySeq}
    (ht : t ∈ Icc 0 T) (hd : HasDerivWithinAt (fun r => unweight (f r)) v (Icc 0 T) t)
    (n : ℕ) : HasDerivWithinAt (fun r => f r n) (freq n * v n) (Icc 0 T) t := by
  have hn : freq n ≠ 0 := by unfold freq; positivity
  let L := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n
  have hu := (L.hasFDerivAt.comp_hasDerivWithinAt t hd).const_mul (freq n)
  exact hu.congr_of_mem (fun _ _ => (mul_div_cancel₀ _ hn).symm) ht

theorem Variational.weak (h : Variational T Z) (hT : 0 < T) : Weak T Z := by
  refine ⟨h.cont, fun t ht n => ⟨coordinate_of_unweight ht (h.time t ht) n, ?_⟩⟩
  apply (coordinate_of_unweight (f := fun r => (Z r).2) ht (h.dual_derivative hT ht) n).congr_deriv
  change freq n * (-(1 + ‖(Z t).1‖ ^ 2) * (Z t).1 n) = _
  ring

/-- On a nondegenerate interval, the modal weak equation is equivalent to
the integral identity with all energy-space tests. Neither formulation
imposes an energy inequality. -/
theorem weak_iff_variational (hT : 0 < T) : Weak T Z ↔ Variational T Z :=
  ⟨fun h => h.variational hT.le, fun h => h.weak hT⟩

end Kirchhoff.Second
