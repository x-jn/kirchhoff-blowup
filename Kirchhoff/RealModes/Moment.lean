module

public import Kirchhoff.RealModes.Orbit
public import Kirchhoff.PDE.Reconstruction

@[expose] public section

/-!
# Comparing spectral moments with the counting weight

A linear upper bound on the physical frequencies suffices for summability.
With a matching lower bound, changing the moment weight preserves the two
sides of the rate estimate on the same left neighborhood of the endpoint.
-/

noncomputable section

namespace Kirchhoff.RealModes

open Set Filter
open scoped Topology

variable {ν : ℕ → ℝ} {c C T t s σ : ℝ} {X V : ℝ → ℕ → ℝ}

/-- Rapid decay in the index controls every nonnegative real power of a
nonnegative frequency family with at most linear growth. -/
theorem summable_rpow_weight (hX : RapidOn T X) (ht : t ∈ Ico 0 T)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hν : ∀ n, 0 ≤ ν n) (hu : ∀ n, ν n ≤ C * freq n) :
    Summable (fun n => ν n ^ s * X t n) := by
  refine ((hX.summable_rpow ht s).norm.mul_left (C ^ s)).of_norm_bounded ?_
  intro n
  rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hν n) _),
    Real.norm_eq_abs (freq n ^ s), abs_of_nonneg (Real.rpow_nonneg (freq_pos n).le _),
    ← mul_assoc, ← Real.mul_rpow hC (freq_pos n).le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hν n) (hu n) hs) (norm_nonneg _)

theorem summable_moment (hX : RapidOn T X) (hV : RapidOn T V) (ht : t ∈ Ico 0 T)
    (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hν : ∀ n, 0 ≤ ν n) (hu : ∀ n, ν n ≤ C * freq n) :
    Summable (fun n => ν n ^ (4 * σ) * (X t n ^ 2 + V t n ^ 2)) :=
  summable_rpow_weight (hX.square.add hV.square) ht (by positivity) hC hν hu

/-- The comparison constants do not depend on the observation time. -/
theorem moment_bounds (hX : RapidOn T X) (hV : RapidOn T V) (ht : t ∈ Ico 0 T)
    (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hν : ∀ n, c * freq n ≤ ν n ∧ ν n ≤ C * freq n) :
    c ^ (4 * σ) * Moment freq σ (X t) (V t) ≤ Moment ν σ (X t) (V t) ∧
      Moment ν σ (X t) (V t) ≤ C ^ (4 * σ) * Moment freq σ (X t) (V t) := by
  have hn (n : ℕ) := (mul_nonneg hc (freq_pos n).le).trans (hν n).1
  have hf := (hX.square.add hV.square).summable_rpow ht (4 * σ)
  have hv := summable_moment hX hV ht hσ hC hn (fun n => (hν n).2)
  have hs : 0 ≤ 4 * σ := by positivity
  unfold Moment
  constructor
  · refine hasSum_le ?_ (hf.hasSum.mul_left _) hv.hasSum
    intro n
    rw [← mul_assoc, ← Real.mul_rpow hc (freq_pos n).le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg hc (freq_pos n).le) (hν n).1 hs)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · refine hasSum_le ?_ hv.hasSum (hf.hasSum.mul_left _)
    intro n
    rw [← mul_assoc, ← Real.mul_rpow hC (freq_pos n).le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hn n) (hν n).2 hs)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem compare_rate_of_bounds (hT : 0 < T) (hσ : 0 < σ)
    (hX : RapidOn T X) (hV : RapidOn T V) (hc : 0 < c) (hC : 0 < C)
    (hν : ∀ n, c * freq n ≤ ν n ∧ ν n ≤ C * freq n)
    (h : RateBounds T σ (fun t => Moment freq σ (X t) (V t))) :
    RateBounds T σ (fun t => Moment ν σ (X t) (V t)) := by
  obtain ⟨l, hl, u, hu, hb⟩ := h
  have lc := Real.rpow_pos_of_pos hc (4 * σ)
  have uC := Real.rpow_pos_of_pos hC (4 * σ)
  refine ⟨_, mul_pos lc hl, _, mul_pos uC hu, ?_⟩
  filter_upwards [hb, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)]
    with t ht htT ht0
  obtain ⟨hlo, hhi⟩ := moment_bounds hX hV (t := t) ⟨le_of_lt ht0, htT⟩ hσ.le hc.le hC.le hν
  rw [mul_assoc, mul_assoc (C ^ (4 * σ))]
  exact ⟨(mul_le_mul_of_nonneg_left ht.1 lc.le).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_left ht.2 uC.le)⟩

-- The comparison is uniform over grids, including grids other than the sine instance.
set_option linter.concreteInstances false in
/-- On the normalized grid the actual weights cost at most a factor of
`2^(4σ)` in each direction. -/
theorem compare_rate [G : Grid] {T σ : ℝ} {X V : ℝ → ℕ → ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (hX : RapidOn T X) (hV : RapidOn T V)
    (h : RateBounds T σ (fun t => Moment freq σ (X t) (V t))) :
    RateBounds T σ (fun t => Moment Grid.ν σ (X t) (V t)) := by
  refine compare_rate_of_bounds hT hσ hX hV (half_pos one_pos) zero_lt_two ?_ h
  intro n
  refine ⟨?_, Grid.upper n⟩
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact Grid.lower n

end Kirchhoff.RealModes
