module

public import Kirchhoff.Domains.Basic
public import Kirchhoff.Domains.Shear.Invariant
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Tangential translations in a smooth graph chart

The global flow is a translation conjugated by vertical shears. Lebesgue
measure is invariant globally. Membership in the open set is preserved
whenever the two points lie in the chart and the translation is tangential.
A compactly supported cutoff permits uniform choices of the small steps.
-/

noncomputable section

namespace Kirchhoff.Domains

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d}

namespace Chart

/-- In an interior chart the graph may be taken constant below the ball. -/
theorem of_interior (i : Fin d) (ho : IsOpen Ω) (hp : p ∈ Ω) : Nonempty (Chart Ω p) := by
  have hU : IsOpen {x : Space d | p i - 1 < x i} :=
    isOpen_lt continuous_const (PiLp.continuous_apply _ _ i)
  obtain ⟨r, hr, hu⟩ := Metric.isOpen_iff.mp (ho.inter hU) p
    ⟨hp, show p i - 1 < p i by linarith⟩
  refine ⟨⟨i, 1, abs_one, fun _ => p i - 1, contDiff_const, fun _ _ => rfl, r, hr,
    fun x hx => ?_⟩⟩
  rw [one_mul]
  exact iff_of_true (hu hx).1 (sub_pos.mpr (hu hx).2)

variable (c : Chart Ω p)

/-- A cutoff with a positive margin on both sides of its transition annulus. -/
def bump : ContDiffBump p :=
  ⟨c.r / 4, c.r / 3, by linarith [c.pos], by linarith [c.pos]⟩

def cutoff : Space d → ℝ := c.bump

theorem smooth_cutoff : ContDiff ℝ ∞ c.cutoff := c.bump.contDiff

theorem compact_cutoff : HasCompactSupport c.cutoff := c.bump.hasCompactSupport

theorem tsupport_cutoff : tsupport c.cutoff ⊆ ball p (c.r / 2) := by
  rw [cutoff, c.bump.tsupport_eq]
  exact closedBall_subset_ball (show c.r / 3 < c.r / 2 by linarith [c.pos])

theorem inside_cutoff : tsupport c.cutoff ⊆ ball p c.r :=
  c.tsupport_cutoff.trans (ball_subset_ball (by linarith [c.pos]))

theorem cutoff_one {x : Space d} (hx : x ∈ ball p (c.r / 4)) : c.cutoff x = 1 :=
  c.bump.one_of_mem_closedBall (ball_subset_closedBall hx)

theorem cutoff_mem (x : Space d) : c.cutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨c.bump.nonneg, c.bump.le_one⟩

theorem partialD_i_g : partialD c.i c.g = 0 := by
  funext x
  exact Shear.fderiv_zero (c.smooth.differentiable (by simp)) c.flat x

theorem partialD_flat (j : Fin d) (x : Space d) (t : ℝ) :
    partialD j c.g (x + t • dir c.i) = partialD j c.g x := by
  rw [partialD, Shear.fderiv_flat (c.smooth.differentiable (by simp)) c.flat, partialD]

/-- Translation in the base variables with the vertical component corrected
to keep the signed height fixed for `k ≠ c.i`. -/
def shift (k : Fin d) (h : ℝ) (x : Space d) : Space d :=
  x + h • dir k + (c.g (x + h • dir k) - c.g x) • dir c.i

def tangent (k : Fin d) (x : Space d) : Space d :=
  dir k + partialD k c.g x • dir c.i

@[simp] theorem shift_zero (k : Fin d) (x : Space d) : c.shift k 0 x = x := by
  simp [shift]

theorem shift_add (k : Fin d) (h t : ℝ) (x : Space d) :
    c.shift k (h + t) x = c.shift k h (c.shift k t x) := by
  rw [add_comm h t]
  simp only [shift]
  rw [add_right_comm (x + t • dir k) (_ • dir c.i) (h • dir k), c.flat, c.flat,
    add_assoc x (t • dir k) (h • dir k), ← add_smul,
    add_assoc (x + (t+h) • dir k), ← add_smul, add_comm (_ - _) (_ - _), sub_add_sub_cancel]

@[simp] theorem shift_neg_shift (k : Fin d) (h : ℝ) (x : Space d) :
    c.shift k (-h) (c.shift k h x) = x := by
  rw [← c.shift_add, neg_add_cancel, c.shift_zero]

@[simp] theorem shift_shift_neg (k : Fin d) (h : ℝ) (x : Space d) :
    c.shift k h (c.shift k (-h) x) = x := by
  rw [← c.shift_add, add_neg_cancel, c.shift_zero]

theorem smooth_shift (k : Fin d) (h : ℝ) : ContDiff ℝ ∞ (c.shift k h) := by
  have htr : ContDiff ℝ ∞ (fun x : Space d => x + h • dir k) := contDiff_id.add contDiff_const
  exact htr.add (((c.smooth.comp htr).sub c.smooth).smul_const _)

theorem smooth_shift_joint (k : Fin d) :
    ContDiff ℝ ∞ (fun z : ℝ × Space d => c.shift k z.1 z.2) := by
  have htr : ContDiff ℝ ∞ (fun z : ℝ × Space d => z.2 + z.1 • dir k) :=
    contDiff_snd.add (contDiff_fst.smul_const _)
  exact htr.add (((c.smooth.comp htr).sub (c.smooth.comp contDiff_snd)).smul_const _)

def shiftHomeomorph (k : Fin d) (h : ℝ) : Space d ≃ₜ Space d where
  toFun := c.shift k h
  invFun := c.shift k (-h)
  left_inv := c.shift_neg_shift k h
  right_inv := c.shift_shift_neg k h
  continuous_toFun := (c.smooth_shift k h).continuous
  continuous_invFun := (c.smooth_shift k (-h)).continuous

theorem measurableEmbedding_shift (k : Fin d) (h : ℝ) : MeasurableEmbedding (c.shift k h) :=
  (c.shiftHomeomorph k h).measurableEmbedding

theorem measurePreserving_shift (k : Fin d) (h : ℝ) :
    MeasurePreserving (c.shift k h) volume volume := by
  let w := h • dir k
  let b : Space d → ℝ := fun x => c.g (x + w) - c.g x
  have hg := c.smooth.differentiable (by simp)
  have hb : Differentiable ℝ b := (hg.comp (differentiable_id.add_const w)).sub hg
  have hf : ∀ x : Space d, ∀ t : ℝ, b (x + t • dir c.i) = b x := by
    intro x t
    simp only [b, add_right_comm x (t • dir c.i) w, c.flat]
  have heq : c.shift k h = (fun x => x + w) ∘ (fun x => x + b x • dir c.i) := by
    funext x
    exact add_right_comm x w (b x • dir c.i)
  rw [heq]
  exact (measurePreserving_add_right volume w).comp (Shear.measurePreserving volume hb hf)

theorem partialD_shift (k j : Fin d) (h : ℝ) (x : Space d) :
    partialD j c.g (c.shift k h x) = partialD j c.g (x + h • dir k) :=
  c.partialD_flat j _ _

theorem fderiv_shift_apply (k j : Fin d) (h : ℝ) (x : Space d) :
    fderiv ℝ (c.shift k h) x (dir j) =
      dir j + (partialD j c.g (c.shift k h x) - partialD j c.g x) • dir c.i := by
  have hg := c.smooth.differentiable (by simp)
  have ha := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (h • dir k)
  have hb := ((hg _).hasFDerivAt.comp x ha).sub (hg x).hasFDerivAt
  have hs := ha.add (hb.smul_const (dir c.i))
  rw [c.partialD_shift]
  exact congrArg (fun F : Space d →L[ℝ] Space d => F (dir j)) hs.fderiv

theorem partialD_comp_shift (k j : Fin d) (h : ℝ) (x : Space d) {f : Space d → ℝ}
    (hf : DifferentiableAt ℝ f (c.shift k h x)) :
    partialD j (fun y => f (c.shift k h y)) x =
      partialD j f (c.shift k h x) +
        (partialD j c.g (c.shift k h x) - partialD j c.g x) * partialD c.i f (c.shift k h x) := by
  have hs := (c.smooth_shift k h).differentiable (by simp) x
  change fderiv ℝ (f ∘ c.shift k h) x (dir j) = _
  rw [fderiv_comp x hf hs, ContinuousLinearMap.comp_apply, c.fderiv_shift_apply, map_add, map_smul]
  rfl

theorem hasDerivAt_shift (k : Fin d) (h : ℝ) (x : Space d) :
    HasDerivAt (fun t => c.shift k t x) (c.tangent k (c.shift k h x)) h := by
  have hs := Shear.hasDerivAt_line x (dir k) h
  have hg := (c.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt h hs
  rw [tangent, c.partialD_shift]
  exact hs.add ((hg.sub_const (c.g x)).smul_const _)

theorem hasDerivAt_comp_shift (k : Fin d) (h : ℝ) (x : Space d) {f : Space d → ℝ}
    (hf : DifferentiableAt ℝ f (c.shift k h x)) :
    HasDerivAt (fun t => f (c.shift k t x))
      (partialD k f (c.shift k h x) + partialD k c.g (c.shift k h x) *
        partialD c.i f (c.shift k h x)) h := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt h (c.hasDerivAt_shift k h x)
  rw [tangent, map_add, map_smul] at hd
  exact hd

/-- A tangential step preserves the defining function exactly. -/
theorem height_shift {k : Fin d} (hk : k ≠ c.i) (h : ℝ) (x : Space d) :
    c.shift k h x c.i - c.g (c.shift k h x) = x c.i - c.g x := by
  rw [shift, c.flat]
  simp [dir, Ne.symm hk]
  linarith

theorem mem_shift_iff {k : Fin d} (hk : k ≠ c.i) {h : ℝ} {x : Space d}
    (hx : x ∈ ball p c.r) (hy : c.shift k h x ∈ ball p c.r) : c.shift k h x ∈ Ω ↔ x ∈ Ω := by
  rw [c.graph _ hy, c.graph _ hx, c.height_shift hk]

theorem eventually_shift_mem {k : Fin d} (hk : k ≠ c.i) {K : Set (Space d)} (hK : IsCompact K)
    (hsub : K ⊆ ball p c.r) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ K, c.shift k h x ∈ ball p c.r ∧ (c.shift k h x ∈ Ω ↔ x ∈ Ω) := by
  have h : ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ K, c.shift k h x ∈ ball p c.r := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact (c.smooth_shift_joint k).continuous.continuousAt.eventually
      (isOpen_ball.eventually_mem (by simpa only [c.shift_zero] using hsub hx))
  filter_upwards [h] with t ht x hx
  exact ⟨ht x hx, c.mem_shift_iff hk (hsub hx) (ht x hx)⟩

theorem eventually_shift_segment {k : Fin d} (hk : k ≠ c.i) {K : Set (Space d)} (hK : IsCompact K)
    (hsub : K ⊆ ball p c.r) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ t : ℝ, |t| ≤ |h| → ∀ x ∈ K,
      c.shift k t x ∈ ball p c.r ∧ (c.shift k t x ∈ Ω ↔ x ∈ Ω) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (c.eventually_shift_mem hk hK hsub)
  filter_upwards [ball_mem_nhds (0 : ℝ) hε] with s hs t ht
  rw [mem_ball, Real.dist_eq, sub_zero] at hs
  exact h (by simpa only [Real.dist_eq, sub_zero] using ht.trans_lt hs)

end Chart

theorem SmoothBounded.chart_closure (hΩ : SmoothBounded Ω) (hd : 0 < d) :
    ∀ p ∈ closure Ω, Nonempty (Chart Ω p) := by
  intro x hx
  by_cases h : x ∈ Ω
  · exact Chart.of_interior ⟨0, hd⟩ hΩ.isOpen h
  · exact hΩ.charts _ ⟨hx, fun hi => h (interior_subset hi)⟩

end Kirchhoff.Domains
