module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Smooth truncation near a level set

The map applied to a scalar value is zero near zero and equals the identity
outside a shrinking interval. Its derivative stays bounded regardless of the
width of the interval. At a zero of the function, every truncated derivative
is zero. The possible contribution from such points is taken into account
when passing to the graph closure.
-/

noncomputable section

namespace Kirchhoff.Domains.Truncation

open Filter Metric
open scoped Topology ContDiff

def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private theorem smooth_bump : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff

def cut (n : ℕ) (r : ℝ) : ℝ := (1 - bump (n * r)) * r

def slope (y : ℝ) : ℝ := 1 - bump y - deriv (bump : ℝ → ℝ) y * y

theorem smooth (n : ℕ) : ContDiff ℝ ∞ (cut n) :=
  (contDiff_const.sub (smooth_bump.comp (contDiff_const.mul contDiff_id))).mul contDiff_id

theorem near_zero (n : ℕ) (r : ℝ) (h : |(n : ℝ) * r| ≤ 1) : cut n r = 0 := by
  have hm : (n : ℝ) * r ∈ closedBall (0 : ℝ) bump.rIn := by
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, bump] using h
  rw [cut, bump.one_of_mem_closedBall hm, sub_self, zero_mul]

theorem bound (n : ℕ) (r : ℝ) : |cut n r| ≤ |r| := by
  rw [cut, abs_mul, abs_of_nonneg (sub_nonneg.mpr bump.le_one)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ bump.nonneg)

theorem hasDeriv (n : ℕ) (r : ℝ) : HasDerivAt (cut n) (slope (n * r)) r := by
  have hb := (smooth_bump.differentiable (by simp) (n * r)).hasDerivAt
  have hn : HasDerivAt (fun t => (n : ℝ) * t) (n : ℝ) r := by
    simpa using (hasDerivAt_id' r).const_mul (n : ℝ)
  have h := ((hb.comp r hn).const_sub (1 : ℝ)).mul (hasDerivAt_id' r)
  convert h using 1
  · rfl
  simp only [slope, Function.comp_apply]
  ring

theorem slope_zero : slope 0 = 0 := by
  have h : (0 : ℝ) ∈ closedBall 0 bump.rIn := mem_closedBall_self bump.rIn_pos.le
  rw [slope, bump.one_of_mem_closedBall h, mul_zero, sub_self, sub_self]

theorem slope_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |slope y| ≤ C := by
  have hc : HasCompactSupport (fun y => deriv (bump : ℝ → ℝ) y * y) :=
    bump.hasCompactSupport.deriv.mul_right (f' := id)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous
    ((smooth_bump.continuous_deriv (by simp)).mul continuous_id)
  refine ⟨1 + C, add_nonneg zero_le_one ((norm_nonneg _).trans (hC 0)), fun y => ?_⟩
  refine (abs_sub _ _).trans (add_le_add ?_ (by simpa only [Real.norm_eq_abs] using hC y))
  rw [abs_of_nonneg (sub_nonneg.mpr bump.le_one)]
  exact sub_le_self _ bump.nonneg

theorem eventually_id {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ n : ℕ in atTop, cut n r = r ∧ slope (n * r) = 1 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * |r|) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hr)
  filter_upwards [ht.eventually (eventually_gt_atTop (2 : ℝ))] with n hn
  have hn' : (n : ℝ) * r ∉ tsupport (bump : ℝ → ℝ) := by
    rw [bump.tsupport_eq, mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_mul, Nat.abs_cast, not_le]
    exact hn
  simp only [cut, slope, image_eq_zero_of_notMem_tsupport hn', deriv_of_notMem_tsupport hn',
    sub_zero, zero_mul, one_mul, and_self]

end Kirchhoff.Domains.Truncation
