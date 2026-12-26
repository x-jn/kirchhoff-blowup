module

public import Kirchhoff.Second.CrossBasic
public import Kirchhoff.Second.Tangent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Testing a weak trajectory against a regular one

We integrate the identity for a finite collection of modes first. The
cancellation in each mode places every frequency weight on the regular
solution. Its summable majorant controls the fluxes uniformly on the
whole closed time interval. Passing to the limit inside the integral then
gives a scalar identity and its derivative. No derivative of the weak
trajectory in the energy norm is needed.
-/

noncomputable section
namespace Kirchhoff.Second

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {τ t : ℝ} {V Y : ℝ → X}

namespace Cross

/-- A single summand of the scalar pairing, including the test stiffness. -/
def term (V Y : ℝ → X) (n : ℕ) (r : ℝ) : ℝ :=
  (V r).2 n * (Y r).2 n + (1 + ‖(Y r).1‖ ^ 2) * ((V r).1 n * (Y r).1 n)

/-- Single-mode derivative after cancellation of the velocity terms. -/
def flux (V : ℝ → X) (hY : Regular τ Y) (n : ℕ) (r : ℝ) : ℝ :=
  (‖(Y r).1‖ ^ 2 - ‖(V r).1‖ ^ 2) * ((V r).1 n * hY.tangent r n) +
    2 * ⟪(Y r).1, hY.tangent r⟫ * ((V r).1 n * (Y r).1 n)

/-- Full flux paired against the regular trajectory. -/
def rate (V : ℝ → X) (hY : Regular τ Y) (r : ℝ) : ℝ :=
  (‖(Y r).1‖ ^ 2 - ‖(V r).1‖ ^ 2) * ⟪(V r).1, hY.tangent r⟫ +
    2 * ⟪(Y r).1, hY.tangent r⟫ * ⟪(V r).1, (Y r).1⟫

private theorem hasSum_mul (x y : EnergySeq) :
    HasSum (fun n => x n * y n) ⟪x, y⟫ := by
  simpa only [Real.inner_apply] using lp.hasSum_inner (𝕜 := ℝ) x y

theorem hasSum_term (V Y : ℝ → X) (t : ℝ) :
    HasSum (fun n => term V Y n t) (cross (V t) (Y t)) :=
  (hasSum_mul (V t).2 (Y t).2).add
    ((hasSum_mul (V t).1 (Y t).1).mul_left (1 + ‖(Y t).1‖ ^ 2))

theorem hasSum_flux (V : ℝ → X) (hY : Regular τ Y) (t : ℝ) :
    HasSum (fun n => flux V hY n t) (rate V hY t) :=
  ((hasSum_mul (V t).1 (hY.tangent t)).mul_left (‖(Y t).1‖ ^ 2 - ‖(V t).1‖ ^ 2)).add
    ((hasSum_mul (V t).1 (Y t).1).mul_left (2 * ⟪(Y t).1, hY.tangent t⟫))

private theorem continuousOn_coord {f : ℝ → EnergySeq} (hf : ContinuousOn f (Icc 0 τ))
    (n : ℕ) : ContinuousOn (fun r => f r n) (Icc 0 τ) :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).continuous.comp_continuousOn hf

theorem continuousOn_term (hV : Weak τ V) (hY : Weak τ Y) (n : ℕ) :
    ContinuousOn (term V Y n) (Icc 0 τ) :=
  ((continuousOn_coord hV.cont.snd n).mul (continuousOn_coord hY.cont.snd n)).add
    ((continuousOn_const.add (hY.cont.fst.norm.pow 2)).mul
      ((continuousOn_coord hV.cont.fst n).mul (continuousOn_coord hY.cont.fst n)))

theorem continuousOn_flux (hV : Weak τ V) (hY : Regular τ Y) (n : ℕ) :
    ContinuousOn (flux V hY n) (Icc 0 τ) :=
  (((hY.cont.fst.norm.pow 2).sub (hV.cont.fst.norm.pow 2)).mul
    ((continuousOn_coord hV.cont.fst n).mul (continuousOn_coord hY.tangent_continuousOn n))).add
    ((continuousOn_const.mul (hY.cont.fst.inner (𝕜 := ℝ) hY.tangent_continuousOn)).mul
      ((continuousOn_coord hV.cont.fst n).mul (continuousOn_coord hY.cont.fst n)))

theorem continuousOn_rate (hV : Weak τ V) (hY : Regular τ Y) :
    ContinuousOn (rate V hY) (Icc 0 τ) :=
  (((hY.cont.fst.norm.pow 2).sub (hV.cont.fst.norm.pow 2)).mul
    (hV.cont.fst.inner (𝕜 := ℝ) hY.tangent_continuousOn)).add
    ((continuousOn_const.mul (hY.cont.fst.inner (𝕜 := ℝ) hY.tangent_continuousOn)).mul
      (hV.cont.fst.inner (𝕜 := ℝ) hY.cont.fst))

theorem hasDerivAt_term (hV : Weak τ V) (hY : Regular τ Y) (n : ℕ) (ht : t ∈ Ioo 0 τ) :
    HasDerivAt (term V Y n) (flux V hY n t) t := by
  have hs := Icc_mem_nhds ht.1 ht.2
  have hm := Ioo_subset_Icc_self ht
  obtain ⟨hvx, hvp⟩ := hV.ode t hm n
  obtain ⟨hyx, hyp⟩ := hY.ode t hm n
  have hkin := (hvp.hasDerivAt hs).fun_mul (hyp.hasDerivAt hs)
  have hpot := ((hY.hasDerivAt_sq ht).const_add 1).fun_mul
    ((hvx.hasDerivAt hs).fun_mul (hyx.hasDerivAt hs))
  apply (hkin.fun_add hpot).congr_deriv
  rw [flux, hY.tangent_apply hm n]
  ring

/-- A summable bound for the flux after cancellation. Only the regular
trajectory is required to have a frequency-weighted majorant. -/
theorem majorant (hV : Weak τ V) (hY : Regular τ Y) :
    ∃ A : ℕ → ℝ, Summable A ∧ ∀ n, ∀ r ∈ Icc 0 τ, ‖flux V hY n r‖ ≤ A n := by
  obtain ⟨M, hM, hbound⟩ := hY.rapid
  let a (r : ℝ) := ‖(Y r).1‖ ^ 2 - ‖(V r).1‖ ^ 2
  let b (r : ℝ) := 2 * ⟪(Y r).1, hY.tangent r⟫
  let m (r : ℝ) := (|a r| + |b r|) * ‖(V r).1‖
  have ha : ContinuousOn a (Icc 0 τ) := (hY.cont.fst.norm.pow 2).sub (hV.cont.fst.norm.pow 2)
  have hb : ContinuousOn b (Icc 0 τ) :=
    continuousOn_const.mul (hY.cont.fst.inner (𝕜 := ℝ) hY.tangent_continuousOn)
  have hmc : ContinuousOn m (Icc 0 τ) := (ha.abs.add hb.abs).mul hV.cont.fst.norm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hmc
  refine ⟨fun n => C * M n, hM.mul_left C, fun n r hr => ?_⟩
  have hf : 1 ≤ freq n := by simp [freq]
  have hn : 0 ≤ freq n := zero_le_one.trans hf
  have hD : |hY.tangent r n| ≤ M n := by
    rw [hY.tangent_apply hr n, abs_mul, abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hn).trans
      (hbound r hr n)
  have hYx : |(Y r).1 n| ≤ M n := calc
    _ ≤ |(Y r).1 n| + |(Y r).2 n| := le_add_of_nonneg_right (abs_nonneg _)
    _ ≤ freq n * (|(Y r).1 n| + |(Y r).2 n|) :=
      le_mul_of_one_le_left (by positivity) hf
    _ ≤ M n := hbound r hr n
  have hVx : |(V r).1 n| ≤ ‖(V r).1‖ := by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) (V r).1 n
  have hmn : m r ≤ C := (le_abs_self _).trans (hC r hr)
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ |a r| * (‖(V r).1‖ * M n) + |b r| * (‖(V r).1‖ * M n) := by
      rw [← abs_mul (2 : ℝ)]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul hVx hD (abs_nonneg _) (norm_nonneg _))
          (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (mul_le_mul hVx hYx (abs_nonneg _) (norm_nonneg _))
          (abs_nonneg _))
    _ = m r * M n := by rw [← add_mul, ← mul_assoc]
    _ ≤ C * M n := mul_le_mul_of_nonneg_right hmn ((abs_nonneg _).trans hYx)

/-- The projection may use an arbitrary finite set of physical modes.
The stiffness still comes from the full trajectories. -/
theorem integral_finset (hV : Weak τ V) (hY : Regular τ Y) (s : Finset ℕ)
    (ht : t ∈ Icc 0 τ) :
    (∫ r in (0 : ℝ)..t, ∑ n ∈ s, flux V hY n r) =
      (∑ n ∈ s, term V Y n t) - ∑ n ∈ s, term V Y n 0 := by
  have hs : Icc (0 : ℝ) t ⊆ Icc 0 τ := Icc_subset_Icc_right ht.2
  have hc := continuousOn_finsetSum s (fun n _ => continuousOn_term hV hY.toWeak n)
  have hd := continuousOn_finsetSum s (fun n _ => continuousOn_flux hV hY n)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hc.mono hs) ?_
    ((hd.mono hs).intervalIntegrable_of_Icc ht.1)
  intro r hr
  exact HasDerivAt.fun_sum (fun n _ => hasDerivAt_term hV hY n ⟨hr.1, hr.2.trans_le ht.2⟩)

end Cross

open Cross

/-- Integral testing identity on the full closed interval. It is obtained
as a limit of integrated finite tests. -/
theorem Weak.integral_cross (hV : Weak τ V) (hY : Regular τ Y) (ht : t ∈ Icc 0 τ) :
    (∫ r in (0 : ℝ)..t, rate V hY r) = cross (V t) (Y t) - cross (V 0) (Y 0) := by
  obtain ⟨A, hA, hbound⟩ := majorant hV hY
  have hs : Ioc (0 : ℝ) t ⊆ Icc 0 τ := fun _ hr => ⟨hr.1.le, hr.2.trans ht.2⟩
  have hA₀ (n : ℕ) : 0 ≤ A n := (norm_nonneg _).trans (hbound n t ht)
  have hilim : Tendsto
      (fun N : ℕ => ∫ r in (0 : ℝ)..t, ∑ n ∈ Finset.range N, flux V hY n r)
      atTop (𝓝 (∫ r in (0 : ℝ)..t, rate V hY r)) := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    apply tendsto_integral_of_dominated_convergence (fun _ => ∑' n, A n)
    · intro N
      exact ((continuousOn_finsetSum (Finset.range N)
        (fun n _ => continuousOn_flux hV hY n)).mono hs).aestronglyMeasurable measurableSet_Ioc
    · exact integrable_const _
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (fun n _ => hbound n r (hs hr))).trans (hA.sum_le_tsum _ (fun n _ => hA₀ n)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
      exact (hasSum_flux V hY r).tendsto_sum_nat
  have hclim := (hasSum_term V Y t).tendsto_sum_nat.sub (hasSum_term V Y 0).tendsto_sum_nat
  exact tendsto_nhds_unique hilim (hclim.congr' (Eventually.of_forall
    fun N => (integral_finset hV hY (Finset.range N) ht).symm))

/-- Only the cross pairing is differentiated. No energy inequality for
the weak trajectory is assumed in this identity. -/
theorem Weak.hasDerivAt_cross (hV : Weak τ V) (hY : Regular τ Y) (ht : t ∈ Ioo 0 τ) :
    HasDerivAt (fun r => cross (V r) (Y r))
      ((‖(Y t).1‖ ^ 2 - ‖(V t).1‖ ^ 2) * ⟪(V t).1, hY.tangent t⟫ +
        2 * ⟪(Y t).1, hY.tangent t⟫ * ⟪(V t).1, (Y t).1⟫) t := by
  have hc := continuousOn_rate hV hY
  have hm := Icc_mem_nhds ht.1 ht.2
  have hi := intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt hm)
  apply (hi.add_const (cross (V 0) (Y 0))).congr_of_eventuallyEq
  filter_upwards [hm] with r hr
  rw [hV.integral_cross hY hr, sub_add_cancel]

end Kirchhoff.Second
