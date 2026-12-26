module

public import Kirchhoff.Domains.Cone.Chart
public import Kirchhoff.Domains.Embedding.Definitions
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A uniform inward cone for one-sided smoothing

In a chart of radius `R` the kernel is centered at the inward displacement
of length `R / 16`. Its radius and the admissible displacement of the
averaging center have the same width. The height estimate absorbs both
errors, even at the boundary.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Embedding

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d}

private theorem width_exists {a : ℝ} (ha : 0 < a) (K : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ a ∧ (K : ℝ) * (2 * δ) < a := by
  let δ := a / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * (2 * ((K : ℝ) + 1)) = a := div_mul_cancel₀ _ (by positivity)
  have hn := mul_nonneg hδ.le K.coe_nonneg
  exact ⟨δ, hδ, by linarith, by linarith⟩

private theorem tube_perturbation {x z w v : Space d} {s δ : ℝ}
    (hs : 0 < s) (hz : ‖z - x‖ ≤ δ * s) (hw : w ∈ closedBall v δ) :
    dist (z + s • w) (x + s • v) ≤ 2 * δ * s := by
  apply (dist_add_add_le z _ x _).trans
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hs, dist_eq_norm z x]
  linarith [mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) hs.le]

private theorem fits_ball (c : Chart Ω p) {a δ : ℝ} (ha : 0 < a) (har : a = c.r / 16)
    {K : ℝ≥0} (hK : LipschitzOnWith K c.height (closedBall p (c.r / 4)))
    (hδa : 2 * δ ≤ a) (hδK : (K : ℝ) * (2 * δ) < a)
    {s : ℝ} (hs : s ∈ Ioc 0 1) {z : Space d} (hz : Tube (closure Ω ∩ ball p a) δ s z)
    {w : Space d} (hw : w ∈ closedBall ((a * c.sign) • dir c.i) δ) :
    z + s • w ∈ Ω ∩ ball p (c.r / 4) := by
  obtain ⟨x, ⟨hx, hxp⟩, hz⟩ := hz
  let v := (a * c.sign) • dir c.i
  have hv : ‖v‖ = a := by
    have hn : ‖dir c.i‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one c.i
    simp only [v, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ha, c.unit, hn, mul_one]
  have hdx : dist x p < a := hxp
  have hsx : s * a ≤ a := mul_le_of_le_one_left ha.le hs.2
  have hcenter : dist (x + s • v) p < 2 * a := by
    apply (dist_triangle _ x _).trans_lt
    rw [add_comm x, dist_add_self_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, hv]
    linarith
  have hdiff : dist (z + s • w) (x + s • v) ≤ 2 * δ * s :=
    tube_perturbation hs.1 hz hw
  have hb : z + s • w ∈ ball p (c.r / 4) := by
    rw [mem_ball]
    apply (dist_triangle _ (x + s • v) _).trans_lt
    linarith [mul_le_mul_of_nonneg_right hδa hs.1.le]
  have hcl : x + s • v ∈ closedBall p (c.r / 4) := mem_closedBall.mpr (by linarith)
  have hh := hK.dist_le_mul _ hcl _ (ball_subset_closedBall hb)
  rw [Real.dist_eq, dist_comm (x + s • v)] at hh
  have he : c.height (x + s • v) = c.height x + s * a := by
    rw [show s • v = (s * a * c.sign) • dir c.i by rw [mul_assoc, mul_smul]]
    exact c.height_add_vertical _ _
  have hx0 := c.height_nonneg hx (mem_ball.mpr (by linarith))
  refine ⟨(c.graph _ (ball_subset_ball (by linarith) hb)).mpr ?_, hb⟩
  change 0 < c.height (z + s • w)
  linarith [le_abs_self (c.height (x + s • v) - c.height (z + s • w)),
    mul_le_mul_of_nonneg_left hdiff K.coe_nonneg, mul_lt_mul_of_pos_right hδK hs.1]

/-- The same mass-one kernel fits around every point of the closed patch,
including centers perturbed by a fixed multiple of the smoothing scale. -/
theorem cone_exists (c : Chart Ω p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ c.r / 4 ∧
      Nonempty (Cone (Ω ∩ ball p (c.r / 4)) (closure Ω ∩ ball p r)) := by
  obtain ⟨K, hK⟩ := c.height_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall p (c.r / 4)) (isCompact_closedBall _ _)
  let a := c.r / 16
  have ha : 0 < a := by have := c.pos; unfold a; positivity
  obtain ⟨δ, hδ, hδa, hδK⟩ := width_exists ha K
  let v := (a * c.sign) • dir c.i
  let b : ContDiffBump v := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let φ : Kernel d := ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed⟩
  refine ⟨a, ha, by unfold a; linarith [c.pos], ⟨⟨δ, hδ, φ, b.integral_normed, ?_⟩⟩⟩
  intro s hs z hz w hw
  change w ∈ tsupport (b.normed volume) at hw
  rw [b.tsupport_normed_eq] at hw
  exact fits_ball c ha rfl hK hδa hδK hs hz hw

end Kirchhoff.Domains.Embedding
