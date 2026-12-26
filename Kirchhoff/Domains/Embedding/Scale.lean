module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Scale estimates for inward averages

In the variable `s = t²` the chain rule gains one power of `t`. A finite
iteration therefore turns crude bounds for averages of derivatives into
bounds uniform down to the boundary. Subtracting the first scale derivative
times `s` then approximates the trace with a quadratic error.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Embedding

open Filter Set
open scoped Topology

variable {F G J : ℝ → ℝ} {B C t : ℝ} {k : ℕ}

/-- One gain of a half power of the averaging scale. -/
theorem scale_gain (ht : t ∈ Ioc 0 1) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h1 : |F 1| ≤ B) (hd : ∀ r ∈ Icc t 1, HasDerivAt F (G (r ^ 2)) (r ^ 2))
    (hg : ∀ r ∈ Icc t 1, |G (r ^ 2)| ≤ C / r ^ (k + 1)) :
    |F (t ^ 2)| ≤ (B + 2 * C) / t ^ k := by
  have hu (r : ℝ) (hr : r ∈ Icc t 1) :
      HasDerivWithinAt (fun r => F (r ^ 2)) (G (r ^ 2) * (2 * r)) (Icc t 1) r := by
    have h : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact (HasDerivAt.comp r (h := fun x : ℝ => x ^ 2) (hd r hr) h).hasDerivWithinAt
  have hb (r : ℝ) (hr : r ∈ Icc t 1) : ‖G (r ^ 2) * (2 * r)‖ ≤ 2 * C / t ^ k := by
    have hr0 := ht.1.trans_le hr.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
    calc
      _ ≤ C / r ^ (k + 1) * (2 * r) := mul_le_mul_of_nonneg_right (hg r hr) (by positivity)
      _ = 2 * C / r ^ k := by rw [pow_succ]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos ht.1 _)
        (pow_le_pow_left₀ ht.1.le hr.1 _)
  have h := (convex_Icc t (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hu hb
    (right_mem_Icc.mpr ht.2) (left_mem_Icc.mpr ht.2)
  rw [Real.norm_eq_abs, one_pow, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.2)] at h
  have he := h.trans (mul_le_of_le_one_right (div_nonneg (by positivity) (pow_pos ht.1 _).le)
    (by linarith [ht.1]))
  calc
    _ ≤ |F (t ^ 2) - F 1| + |F 1| := by simpa using abs_add_le (F (t ^ 2) - F 1) (F 1)
    _ ≤ 2 * C / t ^ k + B / t ^ k := add_le_add he
      (h1.trans (le_div_self hB (pow_pos ht.1 _) (pow_le_one₀ ht.1.le ht.2)))
    _ = _ := by rw [← add_div, add_comm (2 * C)]

private theorem cauchy_of_bounded_derivative (hB : 0 ≤ B)
    (hd : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt F (G s) s)
    (hb : ∀ s ∈ Ioc (0 : ℝ) 1, |G s| ≤ B) :
    Cauchy (map F (𝓝[>] 0)) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  let δ := min 1 (ε / (B + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have he : B * δ < ε := by
    calc
      _ < (B + 1) * δ := by nlinarith
      _ ≤ ε := (le_div_iff₀' (by positivity : 0 < B + 1)).mp (min_le_right _ _)
  refine ⟨F '' Ioc 0 δ, mem_map.mpr <| mem_of_superset (Ioc_mem_nhdsGT hδ)
    (subset_preimage_image _ _), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h (u : ℝ) (hu : u ∈ Ioc 0 δ) : u ∈ Ioc (0 : ℝ) 1 :=
    ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  rw [dist_eq_norm]
  refine ((convex_Ioc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u (h u hu)).hasDerivWithinAt)
    (fun u hu => (Real.norm_eq_abs _).trans_le (hb u (h u hu))) hy hx).trans_lt ?_
  apply lt_of_le_of_lt _ he
  rw [Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The uncorrected averages have a limit. The corrected ones approximate
that same limit with a quadratic, uniform error. -/
theorem scale_limit (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt F (G s) s)
    (hd' : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt G (J s) s)
    (hb : ∀ s ∈ Ioc (0 : ℝ) 1, |G s| ≤ B)
    (hc : ∀ s ∈ Ioc (0 : ℝ) 1, |J s| ≤ C) :
    ∃ l : ℝ, Tendsto F (𝓝[>] 0) (𝓝 l) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, |F s - s * G s - l| ≤ C * s ^ 2 := by
  obtain ⟨l, hl⟩ := CompleteSpace.complete (cauchy_of_bounded_derivative hB hd hb)
  have hF : Tendsto F (𝓝[>] 0) (𝓝 l) := hl
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hG : Tendsto (fun s => s * G s) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun s => s * B) (𝓝[>] 0) (𝓝 0) by simpa using ht.mul_const B)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]
    exact mul_le_mul_of_nonneg_left (hb s hs) hs.1.le
  let A (s : ℝ) := F s - s * G s
  have hA : Tendsto A (𝓝[>] 0) (𝓝 l) := by simpa [A] using hF.sub hG
  have hA' (s : ℝ) (hs : s ∈ Ioc 0 1) : HasDerivAt A (-(s * J s)) s := by
    have h := (hd s hs).sub ((hasDerivAt_id' s).mul (hd' s hs))
    simpa [A, Pi.mul_def, Pi.sub_def] using h
  refine ⟨l, hF, fun s hs => le_of_tendsto ((tendsto_const_nhds (x := A s)).sub hA).abs ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hs.1] with t ht'
  have h (u : ℝ) (hu : u ∈ Ioc 0 s) : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs.2⟩
  have b (u : ℝ) (hu : u ∈ Ioc 0 s) : ‖-(u * J u)‖ ≤ C * s := by
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos hu.1, mul_comm C]
    exact mul_le_mul hu.2 (hc u (h u hu)) (abs_nonneg _) hs.1.le
  have hle := (convex_Ioc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hA' u (h u hu)).hasDerivWithinAt) b ht' (right_mem_Ioc.mpr hs.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'.2)] at hle
  refine hle.trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ ht'.1.le) (mul_nonneg hC hs.1.le)

end Kirchhoff.Domains.Embedding
