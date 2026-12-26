module

public import Kirchhoff.Domains.Identification.UniqueDiff
public import Kirchhoff.Domains.Test.Interior
public import Kirchhoff.Domains.Test.Extension
import Kirchhoff.Domains.Difference.Limit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# Pointwise zero trace from the zero extension

Suppose the value at a boundary point is nonzero. Near this point
the zero extension makes a jump bounded away from zero whenever membership
in the open set changes. Its local vertical difference quotients are bounded
in L². The volume of the intersection of the domain with a translated ball
therefore varies at most quadratically in the translation step. This would
force that volume to be constant, contrary to the local graph chart.
-/

noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d}

private def weightedIndicator (Ω : Set (Space d)) (a : ℝ) : Space d → ℝ :=
  Ω.indicator (fun _ => a)

private theorem weightedIndicator_jump {f : Space d → ℝ} {a : ℝ} (ha : 0 < a)
    {x y : Space d} (hx : x ∈ Ω → a ≤ f x ^ 2) (hy : y ∈ Ω → a ≤ f y ^ 2) :
    ‖weightedIndicator Ω a y - weightedIndicator Ω a x‖ ≤ (Ω.indicator f y - Ω.indicator f x) ^ 2 := by
  by_cases hi : x ∈ Ω <;> by_cases hj : y ∈ Ω <;>
    simp [weightedIndicator, Real.norm_of_nonneg ha.le, sq_nonneg, *]

/-- The volume of the part of the translated patch in the open set,
multiplied by a lower bound for the squared representative. -/
private def translatedMass (Ω U : Set (Space d)) (a : ℝ) (i : Fin d) (t : ℝ) : ℝ :=
  ∫ y in U, weightedIndicator Ω a (y + t • dir i)

private theorem translatedMass_bound (hΩ : SmoothBounded Ω) (u : V Ω)
    {f : Space d → ℝ} (he : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f)
    (c : Chart Ω p) {a : ℝ} (ha : 0 < a) {U : Set (Space d)} (hu : MeasurableSet U)
    {s h : ℝ} (hh : h ≠ 0)
    (hU : ∀ y ∈ U, c.cutoff (y + s • dir c.i) = 1)
    (h₁ : ∀ y ∈ U, y + s • dir c.i ∈ Ω → a ≤ f (y + s • dir c.i) ^ 2)
    (h₂ : ∀ y ∈ U, y + (s + h) • dir c.i ∈ Ω → a ≤ f (y + (s + h) • dir c.i) ^ 2) :
    ‖translatedMass Ω U a c.i (s + h) - translatedMass Ω U a c.i s‖ ≤
      h ^ 2 * ‖mulOp c.cutoff (c.delta c.i h (zeroExt hΩ.isOpen (V.val u)))‖ ^ 2 := by
  let Z := zeroExt hΩ.isOpen (V.val u)
  let D := mulOp c.cutoff (c.delta c.i h Z)
  let z := s • dir c.i
  have hZ : Z =ᵐ[volume] Ω.indicator f :=
    (zeroExt_ae _ _).trans ((ae_eq_restrict_iff_indicator_ae_eq hΩ.isOpen.measurableSet).mp he)
  have hD : D =ᵐ[volume] fun x => c.cutoff x * (h⁻¹ *
      (Ω.indicator f (x + h • dir c.i) - Ω.indicator f x)) := by
    filter_upwards [mulOp_ae c.smooth_cutoff.continuous c.compact_cutoff (c.delta c.i h Z),
      c.delta_ae_of c.i h hZ] with x hx hy
    dsimp only [D]
    rw [hx, hy]
    simp [Chart.shift, c.flat]
  have hi : Integrable (weightedIndicator Ω a) volume :=
    (integrable_indicator_iff hΩ.isOpen.measurableSet).mpr
      (integrableOn_const hΩ.bounded.measure_lt_top.ne)
  have hB : Integrable (fun y => h ^ 2 * D (y + z) ^ 2) volume :=
    ((Lp.memLp D).integrable_sq.comp_add_right z).const_mul _
  rw [translatedMass, translatedMass, ← integral_sub (hi.comp_add_right _).integrableOn
    (hi.comp_add_right _).integrableOn]
  refine (norm_integral_le_of_norm_le hB.integrableOn ?_).trans
    ((setIntegral_le_integral hB (Eventually.of_forall fun _ => mul_nonneg
      (sq_nonneg _) (sq_nonneg _))).trans_eq ?_)
  · filter_upwards [ae_restrict_mem hu, ae_restrict_of_ae
      ((measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp hD)] with y hy heq
    refine (weightedIndicator_jump ha (h₁ y hy) (h₂ y hy)).trans_eq ?_
    simp only [Function.comp_apply] at heq
    rw [heq, show c.cutoff (y + z) = 1 from hU y hy, one_mul, ← mul_pow,
      mul_inv_cancel_left₀ hh, add_smul, ← add_assoc]
  · rw [integral_const_mul, integral_add_right_eq_self (fun x => D x ^ 2) z,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, sq]
    rfl

private theorem translatedMass_deriv (hΩ : SmoothBounded Ω) (u : V Ω)
    {f : Space d → ℝ} (he : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f)
    (c : Chart Ω p) {a : ℝ} (ha : 0 < a) {U : Set (Space d)} (hu : MeasurableSet U)
    {S : Set ℝ} (ho : IsOpen S)
    (hU : ∀ s ∈ S, ∀ y ∈ U, c.cutoff (y + s • dir c.i) = 1 ∧
      (y + s • dir c.i ∈ Ω → a ≤ f (y + s • dir c.i) ^ 2))
    (s : ℝ) (hs : s ∈ S) : HasDerivAt (translatedMass Ω U a c.i) 0 s := by
  have ht : Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hd := c.delta_lim hΩ.isOpen c.i u c.smooth_cutoff.continuous c.compact_cutoff
  have hlim := ht.abs.mul (hd.norm.pow 2)
  rw [abs_zero, zero_mul] at hlim
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' ?_ hlim
  have hn : ∀ᶠ h : ℝ in 𝓝[≠] 0, s + h ∈ S :=
    (ht.const_add s).eventually (ho.mem_nhds (by simpa using hs))
  filter_upwards [self_mem_nhdsWithin, hn] with h hh hsh
  have hnz : h ≠ 0 := hh
  rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hnz),
    ← mul_assoc, id_eq, ← sq, sq_abs]
  exact translatedMass_bound hΩ u he c ha hu hnz (fun y hy => (hU s hs y hy).1)
    (fun y hy => (hU s hs y hy).2) (fun y hy => (hU _ hsh y hy).2)

/-- Every representative of a Dirichlet vector continuous on the closure
is zero at every boundary point. -/
theorem boundary_zero (hΩ : SmoothBounded Ω) (u : V Ω)
    {f : Space d → ℝ} (hf : ContinuousOn f (closure Ω))
    (he : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f) : ∀ x ∈ frontier Ω, f x = 0 := by
  intro p hp
  obtain ⟨c⟩ := hΩ.charts p hp
  by_contra hne
  let a := f p ^ 2 / 2
  have ha : 0 < a := half_pos (sq_pos_of_ne_zero hne)
  have hh : ∀ᶠ x in 𝓝 p, c.cutoff x = 1 ∧ (x ∈ Ω → a ≤ f x ^ 2) := by
    have ht := (hf p (frontier_subset_closure hp)).tendsto.pow 2
    have hn := ht.eventually (le_mem_nhds (half_lt_self (sq_pos_of_ne_zero hne)))
    filter_upwards [eventually_nhdsWithin_iff.mp hn,
      ball_mem_nhds p (show 0 < c.r / 4 by linarith [c.pos])] with x hx hb
    exact ⟨c.cutoff_one hb, fun hx' => hx (subset_closure hx')⟩
  have hline : Tendsto (fun z : Space d × ℝ => z.1 + z.2 • dir c.i)
      (𝓝 p ×ˢ 𝓝 0) (𝓝 p) := by
    simpa using (tendsto_fst (f := 𝓝 p) (g := 𝓝 (0 : ℝ))).add
      (tendsto_snd.smul_const (dir c.i))
  obtain ⟨A, hpA, S, hS, hAS⟩ := mem_prod_iff.mp (hline.eventually hh)
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨t, ht, hleft, hright⟩ := (Eventually.and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 r from Ioo_mem_nhdsGT hr)
    (c.cross hΩ.isOpen hp)).exists
  let s := t * c.sign
  have hs : s ∈ ball (0 : ℝ) r := by
    simp [mem_ball, s, abs_of_pos ht.1, c.unit, ht.2]
  have hs' : -s ∈ ball (0 : ℝ) r := by simpa using hs
  have hshift (v : ℝ) : Continuous (fun x : Space d => x + v • dir c.i) :=
    continuous_id.add continuous_const
  have h1 := (hshift s).continuousAt.preimage_mem_nhds (hΩ.isOpen.mem_nhds hleft)
  have h2 := (hshift (-s)).continuousAt.preimage_mem_nhds
    (isClosed_closure.isOpen_compl.mem_nhds hright)
  obtain ⟨δ, hδ, hA⟩ := Metric.mem_nhds_iff.mp (inter_mem hpA (inter_mem h1 h2))
  let U := ball p δ
  have hd (z : ℝ) (hz : z ∈ ball (0 : ℝ) r) :
      HasDerivAt (translatedMass Ω U a c.i) 0 z := by
    refine translatedMass_deriv hΩ u he c ha measurableSet_ball isOpen_ball ?_ z hz
    intro b hb y hy
    exact hAS (show (y, b) ∈ A ×ˢ S from ⟨(hA hy).1, hrS hb⟩)
  have hlt := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) (C := 0) (fun _ _ => by simp) hs' hs
  have hv : 0 < volume.real U :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hδ).ne' isBounded_ball.measure_lt_top.ne
  have habs : translatedMass Ω U a c.i s = volume.real U * a := by
    have h : EqOn (fun x => weightedIndicator Ω a (x + s • dir c.i)) (fun _ => a) U :=
      fun x hx => indicator_of_mem (show x + s • dir c.i ∈ Ω from (hA hx).2.1) (fun _ => a)
    rw [translatedMass, setIntegral_congr_fun measurableSet_ball h, setIntegral_const, smul_eq_mul]
  have hzero : translatedMass Ω U a c.i (-s) = 0 := by
    have h : EqOn (fun x => weightedIndicator Ω a (x + (-s) • dir c.i)) (fun _ => (0 : ℝ)) U :=
      fun x hx => indicator_of_notMem (show x + (-s) • dir c.i ∉ Ω from
        fun h => (hA hx).2.2 (subset_closure h)) (fun _ => a)
    rw [translatedMass, setIntegral_congr_fun measurableSet_ball h, integral_zero]
  rw [habs, hzero, sub_zero, zero_mul, norm_le_zero_iff] at hlt
  exact (mul_pos hv ha).ne' hlt

/-- The boundary condition for a smooth representative of a form vector. -/
theorem boundary_zero_of_smooth (hΩ : SmoothBounded Ω) (u : V Ω) {f : Space d → ℝ}
    (hf : ContDiffOn ℝ ∞ f (closure Ω)) (he : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f) :
    ∀ x ∈ frontier Ω, f x = 0 :=
  boundary_zero hΩ u hf.continuousOn he

end Kirchhoff.Domains.Embedding
