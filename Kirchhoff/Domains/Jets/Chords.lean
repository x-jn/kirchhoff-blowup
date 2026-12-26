module

public import Kirchhoff.Domains.Cone.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Short broken lines in a closed smooth domain

At every boundary point choose an inward kernel direction. For a nearby
point, the inward cone lets both points see a common point reached by
moving a distance proportional to their separation. These two straight
segments suffice for a mean value estimate, also on a space-time slab.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains

open Set Metric Filter
open scoped Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {T : Set F}

/-- Nearby points are joined inside the set by two segments of total
length bounded by a local constant times their distance. -/
def ShortChords (S : Set E) : Prop :=
  ∀ x ∈ S, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝[S] x,
    ∃ z, segment ℝ x z ⊆ S ∧ segment ℝ y z ⊆ S ∧
      ‖z - x‖ + ‖z - y‖ ≤ K * ‖y - x‖

private theorem segment_product {x y : E × F}
    (h : segment ℝ x.1 y.1 ⊆ S) (k : segment ℝ x.2 y.2 ⊆ T) :
    segment ℝ x y ⊆ S ×ˢ T := by
  rw [segment_subset_iff] at h k ⊢
  intro a b ha hb hab
  exact ⟨h a b ha hb hab, k a b ha hb hab⟩

theorem ShortChords.prod (hS : ShortChords S) (hT : ShortChords T) :
    ShortChords (S ×ˢ T) := by
  rintro ⟨x, u⟩ ⟨hx, hu⟩
  obtain ⟨K, hK, h⟩ := hS x hx
  obtain ⟨L, hL, k⟩ := hT u hu
  have hf : Tendsto Prod.fst (𝓝[S ×ˢ T] (x, u)) (𝓝[S] x) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hy => hy.1)
  have hg : Tendsto Prod.snd (𝓝[S ×ˢ T] (x, u)) (𝓝[T] u) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hy => hy.2)
  refine ⟨K + L, add_nonneg hK hL, ?_⟩
  filter_upwards [hf.eventually h, hg.eventually k] with y h₁ h₂
  obtain ⟨z, hzx, hzy, hz⟩ := h₁
  obtain ⟨v, hvu, hvy, hv⟩ := h₂
  refine ⟨(z, v), segment_product hzx hvu, segment_product hzy hvy, ?_⟩
  have ha (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : max a b ≤ a + b :=
    max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, add_mul]
  have h1 := mul_le_mul_of_nonneg_left
    (le_max_left ‖y.1 - x‖ ‖y.2 - u‖) hK
  have h2 := mul_le_mul_of_nonneg_left
    (le_max_right ‖y.1 - x‖ ‖y.2 - u‖) hL
  apply (add_le_add (ha _ _ (norm_nonneg _) (norm_nonneg _))
    (ha _ _ (norm_nonneg _) (norm_nonneg _))).trans
  linarith

theorem ShortChords.of_convex (h : Convex ℝ S) : ShortChords S := by
  intro x hx
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ⟨y, h.segment_subset hx hy, h.segment_subset hy hy, by simp⟩

variable {d : ℕ} {Ω : Set (Space d)}

namespace Embedding.Cone

variable {U A : Set (Space d)}

/-- A single direction in the kernel support works on the entire patch. -/
private theorem direction (c : Cone U A) : ∃ w, w ∈ tsupport c.φ.f := by
  have h : c.φ.f ≠ 0 := by
    intro h
    have hm := c.mass
    simp [h] at hm
  exact (Function.support_nonempty_iff.mpr h).mono (subset_tsupport _)

private theorem segment_in (c : Cone U A) (hU : U ⊆ closure Ω) (hA : A ⊆ closure Ω)
    {w : Space d} (hw : w ∈ tsupport c.φ.f) {s : ℝ} (hs : s ∈ Ioc 0 1)
    {x y : Space d} (hy : y ∈ A) (hyx : ‖x - y‖ ≤ c.δ * s) :
    segment ℝ y (x + s • w) ⊆ closure Ω := by
  rw [segment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h] using hA hy
  have hts : t * s ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos h hs.1, (mul_le_of_le_one_left hs.1.le ht.2).trans hs.2⟩
  have hTube : Tube A c.δ (t * s) (y + t • (x - y)) := by
    refine ⟨y, hy, ?_⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h, mul_left_comm c.δ]
    exact mul_le_mul_of_nonneg_left hyx h.le
  have he : y + t • (x + s • w - y) = y + t • (x - y) + (t*s) • w := by
    rw [add_sub_right_comm, smul_add, mul_smul, add_assoc]
  change y + t • (x + s • w - y) ∈ closure Ω
  rw [he]
  exact hU (c.fits hts hTube w hw)

theorem broken_line (c : Cone U A) (hU : U ⊆ closure Ω) (hA : A ⊆ closure Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ A, ∀ y ∈ A, dist y x < c.δ →
      ∃ z, segment ℝ x z ⊆ closure Ω ∧ segment ℝ y z ⊆ closure Ω ∧
        ‖z - x‖ + ‖z - y‖ ≤ K * ‖y - x‖ := by
  obtain ⟨w, hw⟩ := c.direction
  have hδ := c.pos
  refine ⟨2 * ‖w‖ / c.δ + 1, by positivity, ?_⟩
  intro x hx y hy hxy
  by_cases h : y = x
  · subst y
    exact ⟨x, by simpa using hA hx, by simpa using hA hx, by simp⟩
  let s := ‖y - x‖ / c.δ
  have hs : s ∈ Ioc (0 : ℝ) 1 := by
    rw [dist_eq_norm] at hxy
    exact ⟨div_pos (norm_sub_pos_iff.mpr h) hδ, (div_le_one hδ).mpr hxy.le⟩
  have he : c.δ * s = ‖y - x‖ := mul_div_cancel₀ _ hδ.ne'
  refine ⟨x + s • w, c.segment_in hU hA hw hs hx (by simp [he]),
    c.segment_in hU hA hw hs hy (by rw [he, norm_sub_rev]), ?_⟩
  apply (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ x _) _).trans
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, norm_sub_rev x y]
  unfold s
  exact le_of_eq (by field_simp; ring)

end Embedding.Cone

/-- The construction is local and requires no global convexity or
connectivity of the domain. -/
theorem SmoothBounded.shortChords_closure (h : SmoothBounded Ω) :
    ShortChords (closure Ω) := by
  intro x hx
  by_cases hi : x ∈ Ω
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp h.isOpen x hi
    have hb : ball x r ⊆ closure Ω := hsub.trans subset_closure
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
    exact ⟨y, ((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans hb,
      ((convex_ball x r).segment_subset hy hy).trans hb, by simp⟩
  have hfr : x ∈ frontier Ω := by rwa [h.isOpen.frontier_eq, Set.mem_sdiff, and_iff_right hx]
  obtain ⟨c⟩ := h.charts x hfr
  obtain ⟨r, hr, _, ⟨C⟩⟩ := Embedding.cone_exists c
  obtain ⟨K, hK, hk⟩ := C.broken_line (Ω := Ω) (inter_subset_left.trans subset_closure)
    inter_subset_left
  refine ⟨K, hK, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x C.pos)] with y hy hball hd
  exact hk x ⟨hx, mem_ball_self hr⟩ y ⟨hy, hball⟩ hd

end Kirchhoff.Domains
