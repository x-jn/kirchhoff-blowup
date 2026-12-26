module

public import Kirchhoff.Domains.Embedding.Definitions
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Derivatives up to the edge of a patch by inward approximation

The patch need not be convex. We compare two of its points at distance
`δ * s` by applying the mean value inequality to a smooth approximation
on the entire closed ball of this radius around the first point. A quadratic
error at the two endpoints costs only a linear error in the difference
quotient. The coordinate derivatives so obtained assemble into smooth jets
without requiring a unique differentiability hypothesis on the patch.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Embedding

open Filter Metric Set
open scoped ContDiff Topology

variable {d : ℕ}

private def weightSum (a : Fin d → ℝ) : ℝ :=
  ∑ i, a i * ‖EuclideanSpace.proj (𝕜 := ℝ) i‖

private theorem weightSum_nonneg {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ weightSum a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (norm_nonneg _)

private theorem vec_bound {v a : Fin d → ℝ} (h : ∀ i, |v i| ≤ a i) :
    ‖vec v‖ ≤ weightSum a := by
  apply norm_sum_le_of_le
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

private theorem vec_sub_bound {v w a : Fin d → ℝ} {r : ℝ}
    (h : ∀ i, ‖v i - w i‖ ≤ a i * r) :
    ‖vec v - vec w‖ ≤ weightSum a * r := by
  simp only [vec, weightSum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i _
  have hs := sub_smul (v i) (w i) (EuclideanSpace.proj i : Space d →L[ℝ] ℝ)
  rw [← hs, norm_smul, mul_right_comm (a i)]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

private theorem vec_limit {u : ℝ → Fin d → ℝ} {v : Fin d → ℝ}
    (h : ∀ i, Tendsto (fun s => u s i) (𝓝[>] 0) (𝓝 (v i))) :
    Tendsto (fun s => vec (u s)) (𝓝[>] 0) (𝓝 (vec v)) := by
  unfold vec
  exact tendsto_finsetSum _ fun i _ => (h i).smul tendsto_const_nhds

/-- Uniform second derivatives on the shrinking tube control the variation
of the first derivative along any short chord of the patch. -/
private theorem tube_gradient {A : Set (Space d)} {δ : ℝ} (hδ : 0 < δ)
    {G : ℝ → Space d → Fin d → ℝ} {H : ℝ → Space d → Fin d → Fin d → ℝ}
    (hG : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z, Tube A δ s z → ∀ i,
      HasFDerivAt (fun y => G s y i) (vec (H s z i)) z)
    (hH : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z, Tube A δ s z → |H s z i j| ≤ C) :
    ∃ L : ℝ, ∀ x ∈ A, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z ∈ closedBall x (δ * s),
      ‖vec (G s z) - vec (G s x)‖ ≤ L * (δ * s) := by
  choose C hC hbound using hH
  refine ⟨weightSum (fun i => weightSum (C i)), ?_⟩
  intro x hx s hs z hz
  have ht : ∀ y ∈ closedBall x (δ * s), Tube A δ s y :=
    fun y hy => ⟨x, hx, mem_closedBall_iff_norm.mp hy⟩
  have hx' : x ∈ closedBall x (δ * s) := mem_closedBall_self (mul_pos hδ hs.1).le
  apply vec_sub_bound
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz)
    (weightSum_nonneg (hC i)))
  exact (convex_closedBall x (δ * s)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hG s hs y (ht y hy) i).hasFDerivWithinAt)
    (fun y hy => vec_bound (fun j => hbound i j s hs y (ht y hy))) hx' hz

/-- The chord error is controlled by the two endpoint errors and by the
uniform gradient error measured on the surrounding ball. -/
private theorem chord_error {A : Set (Space d)} {δ C L s : ℝ}
    {f F : Space d → ℝ} {G : Space d → Fin d → ℝ} {x y : Space d}
    (hδ : 0 < δ) (v : Fin d → ℝ) (hx : x ∈ A) (hy : y ∈ A) (hs : δ * s = ‖y - x‖)
    (hF : ∀ z, Tube A δ s z → HasFDerivAt F (vec (G z)) z)
    (hG : ∀ z ∈ closedBall x (δ * s), ‖vec (G z) - vec (G x)‖ ≤ L * (δ * s))
    (hf : ∀ z ∈ A, |F z - f z| ≤ C * s ^ 2) :
    ‖f y - f x - vec v (y - x)‖ ≤
      (2 * C / δ * s + (L * (δ * s) + ‖vec (G x) - vec v‖)) * ‖y - x‖ := by
  have hy' : y ∈ closedBall x (δ * s) := mem_closedBall_iff_norm.mpr hs.ge
  have hx' : x ∈ closedBall x (δ * s) := mem_closedBall_self (hs.symm ▸ norm_nonneg _)
  have hgrad : ∀ z ∈ closedBall x (δ * s),
      ‖vec (G z) - vec v‖ ≤ L * (δ * s) + ‖vec (G x) - vec v‖ :=
    fun z hz => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add_left (hG z hz) _)
  have hr : ‖F y - F x - vec v (y - x)‖ ≤
      (L * (δ * s) + ‖vec (G x) - vec v‖) * ‖y - x‖ :=
    (convex_closedBall x (δ * s)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hF z ⟨x, hx, mem_closedBall_iff_norm.mp hz⟩).hasFDerivWithinAt)
      hgrad hx' hy'
  calc
    _ = ‖(F x - f x - (F y - f y)) + (F y - F x - vec v (y - x))‖ := by
      congr 1
      ring
    _ ≤ (‖F x - f x‖ + ‖F y - f y‖) + ‖F y - F x - vec v (y - x)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (C * s^2 + C * s^2) + (L * (δ * s) + ‖vec (G x) - vec v‖) * ‖y - x‖ := by
      apply add_le_add _ hr
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (hf x hx) (hf y hy)
    _ = _ := by
      rw [← hs]
      field_simp
      ring

/-- A quadratic approximation on the patch, pointwise convergence of the
gradients and bounded Hessians on tubes determine the relative derivative. -/
theorem approx_hasFDerivWithinAt {A : Set (Space d)} {δ : ℝ} (hδ : 0 < δ)
    {f : Space d → ℝ} {v : Space d → Fin d → ℝ}
    {F : ℝ → Space d → ℝ} {G : ℝ → Space d → Fin d → ℝ}
    {H : ℝ → Space d → Fin d → Fin d → ℝ}
    (hF : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z, Tube A δ s z → HasFDerivAt (F s) (vec (G s z)) z)
    (hG : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z, Tube A δ s z → ∀ i,
      HasFDerivAt (fun y => G s y i) (vec (H s z i)) z)
    (hH : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z, Tube A δ s z → |H s z i j| ≤ C)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ A, |F s x - f x| ≤ C * s ^ 2)
    (hv : ∀ x ∈ A, ∀ i, Tendsto (fun s => G s x i) (𝓝[>] 0) (𝓝 (v x i))) :
    ∀ x ∈ A, HasFDerivWithinAt f (vec (v x)) A x := by
  obtain ⟨C, _, hC⟩ := hf
  obtain ⟨L, hL⟩ := tube_gradient hδ hG hH
  intro x hx
  let err (s : ℝ) := 2 * C / δ * s + (L * (δ * s) + ‖vec (G s x) - vec (v x)‖)
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hg := vec_limit (u := fun s => G s x) (hv x hx)
  have he : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    simpa [err] using (ht.const_mul (2 * C / δ)).add
      (((ht.const_mul δ).const_mul L).add (hg.sub_const (vec (v x))).norm)
  refine HasFDerivWithinAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr ?_)
  intro ε hε
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 1 ∧ err s < ε :=
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and (he.eventually (gt_mem_nhds hε))
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ * r, mul_pos hδ hr, ?_⟩
  rintro y ⟨hy, hyA⟩
  change ‖f y - f x - vec (v x) (y - x)‖ ≤ ε * ‖y - x‖
  by_cases h : y = x
  · simp [h]
  let s := ‖y - x‖ / δ
  have hs : 0 < s := div_pos (norm_sub_pos_iff.mpr h) hδ
  have hs' : δ * s = ‖y - x‖ := mul_div_cancel₀ _ hδ.ne'
  have hsr : s < r := by
    rw [Metric.mem_ball, dist_eq_norm, ← hs'] at hy
    exact lt_of_mul_lt_mul_left hy hδ.le
  have hsb : s ∈ ball (0 : ℝ) r :=
    Metric.mem_ball.mpr (by rwa [Real.dist_eq, sub_zero, abs_of_pos hs])
  obtain ⟨hs1, hse⟩ := hsmall (show s ∈ ball (0 : ℝ) r ∩ Ioi 0 from ⟨hsb, hs⟩)
  exact (chord_error hδ (v x) hx hyA hs' (hF s hs1) (hL x hx s hs1) (hC s hs1)).trans
    (mul_le_mul_of_nonneg_right hse.le (norm_nonneg _))

/-- All compatible coordinate jets on a patch give smoothness within it. -/
theorem jets_contDiffOn {A : Set (Space d)} (f : List (Fin d) → Space d → ℝ)
    (hf : ∀ w, ∀ x ∈ A, HasFDerivWithinAt (f w) (vec (fun i => f (i :: w) x)) A x) :
    ∀ w, ContDiffOn ℝ ∞ (f w) A := by
  intro w
  rw [contDiffOn_infty]
  intro n
  induction n generalizing w with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hf w x hx).continuousWithinAt
  | succ n ih =>
    intro x hx
    rw [Nat.cast_succ, contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp),
      insert_eq_of_mem hx]
    refine ⟨A, self_mem_nhdsWithin, by simp, fun y => vec (fun i => f (i :: w) y),
      hf w, ?_⟩
    unfold vec
    apply ContDiffWithinAt.sum
    exact fun i _ => (ih (i :: w) x hx).smul contDiffWithinAt_const

end Kirchhoff.Domains.Embedding
