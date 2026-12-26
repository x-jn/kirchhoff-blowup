module

public import Kirchhoff.Domains.Jets.Chords
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth sums on nonconvex closed domains

A summable bound on the derivatives controls all normalized first-order
remainders near a fixed point, by the mean value inequality on the two
segments furnished by the short-chord property. Dominated convergence for
series then identifies the relative derivative. Iteration applies to
series taking values in any real Banach space.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.ShortChords

open Set Filter
open scoped Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {ι : Type*}

private theorem on_segment {f : E → F} {g : E → E →L[ℝ] F} {M : ℝ}
    (hf : ∀ x ∈ S, HasFDerivWithinAt f (g x) S x)
    (hg : ∀ x ∈ S, ‖g x‖ ≤ M) {x z : E} (h : segment ℝ x z ⊆ S) :
    ‖f z - f x‖ ≤ M * ‖z - x‖ :=
  (convex_segment x z).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hf y (h hy)).mono h) (fun y hy => hg y (h hy))
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)

private theorem remainder_bound {f : E → F} {g : E → E →L[ℝ] F} {M K : ℝ}
    (hf : ∀ x ∈ S, HasFDerivWithinAt f (g x) S x)
    (hg : ∀ x ∈ S, ‖g x‖ ≤ M) (hK : 0 ≤ K)
    {x y z : E} (hx : segment ℝ x z ⊆ S) (hy : segment ℝ y z ⊆ S)
    (hz : ‖z - x‖ + ‖z - y‖ ≤ K * ‖y - x‖) :
    ‖‖y - x‖⁻¹ • (f y - f x - g x (y - x))‖ ≤ (K + 1) * M := by
  have hop := hg x (hx (left_mem_segment _ _ _))
  have hM := (norm_nonneg (g x)).trans hop
  by_cases he : y = x
  · simpa [he] using (mul_nonneg (add_nonneg hK zero_le_one) hM)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  apply (inv_mul_le_iff₀ (norm_sub_pos_iff.mpr he)).mpr
  have hfxy : ‖f y - f x‖ ≤ M * (K * ‖y - x‖) := by
    rw [norm_sub_rev]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f z) _).trans
    rw [norm_sub_rev (f x)]
    apply (add_le_add (on_segment hf hg hx) (on_segment hf hg hy)).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hz hM
  have hgro := (g x).le_of_opNorm_le hop (y - x)
  exact (norm_sub_le _ _).trans ((add_le_add hfxy hgro).trans_eq (by ring))

variable [CompleteSpace F]

/-- Termwise relative differentiation on the closed patch, with pointwise
summability of values and a single uniform summable derivative bound. -/
theorem hasFDerivWithinAt_tsum {f : ι → E → F} {g : ι → E → E →L[ℝ] F} {M : ι → ℝ}
    (h : ShortChords S) (hM : Summable M)
    (hf : ∀ i, ∀ x ∈ S, HasFDerivWithinAt (f i) (g i x) S x)
    (hg : ∀ i, ∀ x ∈ S, ‖g i x‖ ≤ M i)
    (hs : ∀ x ∈ S, Summable (fun i => f i x)) (x : E) (hx : x ∈ S) :
    HasFDerivWithinAt (fun y => ∑' i, f i y) (∑' i, g i x) S x := by
  obtain ⟨K, hK, hline⟩ := h x hx
  let r (y : E) (i : ι) := ‖y - x‖⁻¹ • (f i y - f i x - g i x (y - x))
  have hlim (i : ι) : Tendsto (fun y => r y i) (𝓝[S] x) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [r, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact hasFDerivWithinAt_iff_tendsto.mp (hf i x hx)
  have hdom : ∀ᶠ y in 𝓝[S] x, ∀ i, ‖r y i‖ ≤ (K + 1) * M i := by
    filter_upwards [hline] with y hy
    obtain ⟨z, hxz, hyz, hz⟩ := hy
    exact fun i => remainder_bound (hf i) (hg i) hK hxz hyz hz
  have hsum := tendsto_tsum_of_dominated_convergence (f := r) (g := fun _ => (0 : F))
    (hM.mul_left (K + 1)) hlim hdom
  rw [tsum_zero, tendsto_zero_iff_norm_tendsto_zero] at hsum
  apply hasFDerivWithinAt_iff_tendsto.mpr
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hs' : Summable (fun i => g i x) := hM.of_norm_bounded (fun i => hg i x hx)
  let L := ContinuousLinearMap.apply ℝ F (y - x)
  have hv : Summable (fun i => L (g i x)) := hs'.mapL L
  change ‖∑' i, ‖y - x‖⁻¹ • (f i y - f i x - L (g i x))‖ = _
  rw [Summable.tsum_const_smul _ (((hs y hy).sub (hs x hx)).sub hv),
    ((hs y hy).sub (hs x hx)).tsum_sub hv, (hs y hy).tsum_sub (hs x hx),
    ← L.map_tsum hs', norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  rfl

private theorem sum_derivative {f : ι → E → F} (h : ShortChords S) (hu : UniqueDiffOn ℝ S)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) S)
    (hb : ∀ k : ℕ, ∃ M : ι → ℝ, Summable M ∧ ∀ i, ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ k (f i) S x‖ ≤ M i) (x : E) (hx : x ∈ S) :
    HasFDerivWithinAt (fun y => ∑' i, f i y) (∑' i, fderivWithin ℝ (f i) S x) S x := by
  obtain ⟨M₀, hm, h₀⟩ := hb 0
  obtain ⟨M₁, hn, h₁⟩ := hb 1
  refine h.hasFDerivWithinAt_tsum (g := fun i => fderivWithin ℝ (f i) S) hn
    (fun i y hy => ((hf i).differentiableOn (by simp) y hy).hasFDerivWithinAt)
    ?_ ?_ x hx
  · intro i y hy
    rw [← norm_iteratedFDerivWithin_one (f i) (hu y hy)]
    exact h₁ i y hy
  · intro y hy
    exact hm.of_norm_bounded fun i => by
      simpa only [norm_iteratedFDerivWithin_zero] using h₀ i y hy

/-- Smoothness of a normally convergent series with normally convergent
derivatives of each order. All bounds use the relative derivatives on S. -/
theorem contDiffOn_tsum {f : ι → E → F} (h : ShortChords S) (hu : UniqueDiffOn ℝ S)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) S)
    (hb : ∀ k : ℕ, ∃ M : ι → ℝ, Summable M ∧ ∀ i, ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ k (f i) S x‖ ≤ M i) :
    ContDiffOn ℝ ∞ (fun x => ∑' i, f i x) S := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (h.sum_derivative hu hf hb x hx).continuousWithinAt
  | succ m ih =>
    let g (i : ι) := fderivWithin ℝ (f i) S
    have hgs : ∀ i, ContDiffOn ℝ ∞ (g i) S :=
      fun i => ((contDiffOn_infty_iff_fderivWithin hu).mp (hf i)).2
    have hgd : ContDiffOn ℝ m (fun x => ∑' i, g i x) S := by
      apply ih hgs
      intro k
      obtain ⟨M, hM, hB⟩ := hb (k+1)
      refine ⟨M, hM, ?_⟩
      intro i x hx
      unfold g
      rw [norm_iteratedFDerivWithin_fderivWithin hu hx]
      exact hB i x hx
    intro x hx
    rw [Nat.cast_succ, contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp),
      insert_eq_of_mem hx]
    exact ⟨S, self_mem_nhdsWithin, by simp, fun y => ∑' i, g i y,
      h.sum_derivative hu hf hb, hgd x hx⟩

end Kirchhoff.Domains.ShortChords
