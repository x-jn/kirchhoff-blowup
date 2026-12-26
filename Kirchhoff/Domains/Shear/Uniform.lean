module

public import Kirchhoff.Domains.Shear.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Uniform convergence of tangential difference quotients

Compact sets of points and bounded sets of steps yield a common compact set
of translates. The real mean value theorem on the parameter interval
`[0, 1]` then works for steps of either sign.
-/

noncomputable section

namespace Kirchhoff.Domains.Chart

open Filter Set Metric
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d} (c : Chart Ω p)

/-- One compact set contains all translates of a fixed support for `|h| ≤ 1`. -/
theorem compact_shifts (k : Fin d) {f : Space d → ℝ} (hf : HasCompactSupport f) :
    ∃ K : Set (Space d), IsCompact K ∧ tsupport f ⊆ K ∧ ∀ h : ℝ, |h| ≤ 1 →
      tsupport (fun x => f (c.shift k h x)) ⊆ K := by
  let K := Icc (-1 : ℝ) 1 ×ˢ tsupport f
  let F : ℝ × Space d → Space d := fun z => c.shift k z.1 z.2
  have hK : IsCompact K := isCompact_Icc.prod hf
  refine ⟨F '' K, hK.image (c.smooth_shift_joint k).continuous, ?_, ?_⟩
  · intro x hx
    exact ⟨(0, x), ⟨⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩, hx⟩, c.shift_zero k x⟩
  · intro h hh
    change tsupport (f ∘ c.shiftHomeomorph k h) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro x hx
    exact ⟨(-h, c.shift k h x), ⟨abs_le.mp (by rwa [abs_neg]), hx⟩, c.shift_neg_shift k h x⟩

theorem tendstoUniformlyOn_shift (k : Fin d) {Y : Type*} [PseudoMetricSpace Y] {f : Space d → Y}
    (hf : Continuous f) {K : Set (Space d)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun h x => f (c.shift k h x)) f (𝓝 0) K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  have hd := (hf.comp continuous_snd).dist (hf.comp (c.smooth_shift_joint k).continuous)
  exact hd.continuousAt.eventually (gt_mem_nhds (by simpa using hε))

theorem tendstoUniformly_shift (k : Fin d) {f : Space d → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    TendstoUniformly (fun h x => f (c.shift k h x)) f (𝓝 0) := by
  obtain ⟨K, hK, hsub, hsup⟩ := c.compact_shifts k hc
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (c.tendstoUniformlyOn_shift k hf hK) ε hε,
      closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h ht hh x
  by_cases hx : x ∈ K
  · exact ht x hx
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hh
  have h₁ : f x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hsub x) hx)
  have h₂ : f (c.shift k h x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => f (c.shift k h y)) (mt (@hsup h hh x) hx)
  rwa [h₁, h₂, dist_self]

theorem exists_shift_quotient (k : Fin d) {f : Space d → ℝ} (hf : Differentiable ℝ f)
    {h : ℝ} (hh : h ≠ 0) (x : Space d) :
    ∃ u : ℝ, |u| ≤ |h| ∧ (f (c.shift k h x) - f x) / h =
      partialD k f (c.shift k u x) +
        partialD k c.g (c.shift k u x) * partialD c.i f (c.shift k u x) := by
  let F := fun t : ℝ => f (c.shift k (t * h) x)
  let D := fun y => partialD k f y + partialD k c.g y * partialD c.i f y
  let F' := fun t : ℝ => D (c.shift k (t * h) x) * h
  have hd (t : ℝ) : HasDerivAt F (F' t) t := by
    have ht : HasDerivAt (fun r => r * h) h t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const h
    exact (c.hasDerivAt_comp_shift k (t * h) x (hf _)).comp t ht
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one hc.continuousOn (fun t _ => hd t)
  refine ⟨t * h, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos ht.1]
    exact mul_le_of_le_one_left (abs_nonneg h) ht.2.le
  · apply (div_eq_iff hh).mpr
    simpa only [F', F, D, zero_mul, one_mul, c.shift_zero, sub_zero, div_one] using he.symm

private theorem quotient_of_uniform (k : Fin d) {f : Space d → ℝ} (hf : Differentiable ℝ f)
    {K : Set (Space d)}
    (hd : TendstoUniformlyOn
      (fun h x => partialD k f (c.shift k h x) +
        partialD k c.g (c.shift k h x) * partialD c.i f (c.shift k h x))
      (fun x => partialD k f x + partialD k c.g x * partialD c.i f x) (𝓝 0) K) :
    TendstoUniformlyOn (fun (h : ℝ) x => (f (c.shift k h x) - f x) / h)
      (fun x => partialD k f x + partialD k c.g x * partialD c.i f x) (𝓝[≠] (0 : ℝ)) K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hm⟩ := Metric.eventually_nhds_iff.mp (Metric.tendstoUniformlyOn_iff.mp hd ε hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℝ) hδ)]
    with h hh hb x hx
  obtain ⟨u, hu, he⟩ := c.exists_shift_quotient k hf hh x
  rw [mem_ball, Real.dist_eq, sub_zero] at hb
  rw [he]
  exact hm (by simpa only [Real.dist_eq, sub_zero] using hu.trans_lt hb) x hx

private theorem continuous_tangential (k : Fin d) {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => partialD k f x + partialD k c.g x * partialD c.i f x) := by
  have hp {g : Space d → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin d) : Continuous (partialD j g) :=
    (hg.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  exact (hp hf k).add ((hp c.smooth k).mul (hp hf c.i))

theorem tendstoUniformlyOn_shift_quotient (k : Fin d) {f : Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) {K : Set (Space d)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (h : ℝ) x => (f (c.shift k h x) - f x) / h)
      (fun x => partialD k f x + partialD k c.g x * partialD c.i f x) (𝓝[≠] (0 : ℝ)) K :=
  c.quotient_of_uniform k (hf.differentiable (by simp))
    (c.tendstoUniformlyOn_shift k (c.continuous_tangential k hf) hK)

theorem tendstoUniformly_shift_quotient (k : Fin d) {f : Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    TendstoUniformly (fun (h : ℝ) x => (f (c.shift k h x) - f x) / h)
      (fun x => partialD k f x + partialD k c.g x * partialD c.i f x) (𝓝[≠] (0 : ℝ)) := by
  rw [← tendstoUniformlyOn_univ]
  apply c.quotient_of_uniform k (hf.differentiable (by simp))
  rw [tendstoUniformlyOn_univ]
  have hc' : HasCompactSupport (partialD k f + partialD k c.g * partialD c.i f) :=
    (hc.fderiv_apply ℝ (dir k)).add (hc.fderiv_apply ℝ (dir c.i)).mul_left
  exact c.tendstoUniformly_shift k (c.continuous_tangential k hf) hc'

end Kirchhoff.Domains.Chart
