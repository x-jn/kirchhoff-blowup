module

public import Kirchhoff.Domains.Commutator.Coefficients

/-!
# Commuting a smooth multiplier through the principal difference

The backward difference has the same denominator as the forward difference.
Its product rule therefore has the opposite limiting sign. These identities
are on the full Lebesgue space, before restriction to the graph.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Commutator

open MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d} (c : Chart Ω p) (k : Fin d)

/-- The ambient principal operator, with localization after differencing. -/
def forward (h : ℝ) : Full d →L[ℝ] Full d :=
  mulOp c.cutoff ∘L (h⁻¹ • ((c.pull k h).toContinuousLinearMap -
    ContinuousLinearMap.id ℝ (Full d)))

/-- Its adjoint localizes first. -/
def backward (h : ℝ) : Full d →L[ℝ] Full d :=
  (h⁻¹ • ((c.pull k (-h)).toContinuousLinearMap - ContinuousLinearMap.id ℝ (Full d))) ∘L
    mulOp c.cutoff

theorem forward_apply (h : ℝ) (y : Full d) :
    forward c k h y = mulOp c.cutoff (c.delta k h y) := rfl

theorem backward_apply (h : ℝ) (y : Full d) :
    backward c k h y = c.deltaAdj k h (mulOp c.cutoff y) := rfl

theorem adjoint (h : ℝ) (y z : Full d) :
    ⟪forward c k h y, z⟫_ℝ = ⟪y, backward c k h z⟫_ℝ := by
  rw [forward_apply, backward_apply, mulOp_inner c.smooth_cutoff.continuous c.compact_cutoff,
    c.delta_inner]

theorem mul_commute {a b : Space d → ℝ} (ha : Continuous a) (hak : HasCompactSupport a)
    (hb : Continuous b) (hbk : HasCompactSupport b) (y : Full d) :
    mulOp a (mulOp b y) = mulOp b (mulOp a y) := by
  rw [← mulOp_mul ha hak hb hbk, mul_comm a b, mulOp_mul hb hbk ha hak]

theorem mul_neg {a : Space d → ℝ} (ha : Continuous a) (hak : HasCompactSupport a) (y : Full d) :
    mulOp (-a) y = -(mulOp a y) := by
  apply Lp.ext
  filter_upwards [mulOp_ae ha.neg hak.neg y, Lp.coeFn_neg (mulOp a y),
    mulOp_ae ha hak y] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.neg_apply, Pi.neg_apply, neg_mul, h₃]

/-- Exact product rule for the shear difference, including at zero step. -/
theorem delta_mul {b : Space d → ℝ} (hb : Continuous b) (hk : HasCompactSupport b)
    (h : ℝ) (y : Full d) :
    c.delta k h (mulOp b y) =
      mulOp b (c.delta k h y) + mulOp (quotient c k b h) (c.pull k h y) := by
  apply Lp.ext
  filter_upwards [c.delta_ae_of k h (mulOp_ae hb hk y),
    Lp.coeFn_add (mulOp b (c.delta k h y)) (mulOp (quotient c k b h) (c.pull k h y)),
    mulOp_ae hb hk (c.delta k h y), c.delta_ae_of k h (f := y) (F := y) EventuallyEq.rfl,
    mulOp_ae (continuous_quotient c k hb h) (compact_quotient c k hk h) (c.pull k h y),
    c.pull_ae k h y] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, h₆, quotient, div_eq_mul_inv]
  ring

theorem deltaAdj_eq (h : ℝ) (y : Full d) :
    c.deltaAdj k h y = -c.delta k (-h) y := by
  rw [Chart.deltaAdj, Chart.delta, inv_neg, neg_smul, neg_neg]

/-- No derivative of the L² input occurs in the limit of the commutator. -/
theorem delta_comm_lim {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (y : Full d) :
    Tendsto (fun h => c.delta k h (mulOp b y) - mulOp b (c.delta k h y))
      (𝓝[≠] 0) (𝓝 (mulOp (tangentD c k b) y)) := by
  refine (apply_limit (quotient_lim c k hb hk) (pull_limit c k y)).congr' ?_
  filter_upwards with h
  rw [delta_mul c k hb.continuous hk, add_sub_cancel_left]

theorem deltaAdj_comm_lim {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (y : Full d) :
    Tendsto (fun h => mulOp b (c.deltaAdj k h y) - c.deltaAdj k h (mulOp b y))
      (𝓝[≠] 0) (𝓝 (mulOp (tangentD c k b) y)) := by
  refine ((delta_comm_lim c k hb hk y).comp neg_punctured).congr' ?_
  filter_upwards with h
  rw [deltaAdj_eq, deltaAdj_eq, map_neg, neg_sub_neg]
  rfl

/-- The forward difference commutes with a multiplier up to the negative
localized tangential derivative of its symbol. -/
theorem scalar_forward : ScalarLimit (forward c k) := by
  intro b hb hk
  have ht := smooth_tangentD c k hb
  have htk := compact_tangentD c k hk
  refine ⟨-(c.cutoff * tangentD c k b), (c.smooth_cutoff.mul ht).neg,
    c.compact_cutoff.mul_right.neg, fun y => ?_⟩
  rw [mul_neg (a := c.cutoff * tangentD c k b) (c.smooth_cutoff.mul ht).continuous
    c.compact_cutoff.mul_right,
    mulOp_mul c.smooth_cutoff.continuous c.compact_cutoff ht.continuous htk]
  refine (((mulOp c.cutoff).continuous.tendsto _).comp
    (delta_comm_lim c k hb hk y)).neg.congr' ?_
  filter_upwards with h
  rw [Function.comp_apply, map_sub, neg_sub, forward_apply, forward_apply,
    mul_commute hb.continuous hk c.smooth_cutoff.continuous c.compact_cutoff]

/-- For the adjoint difference, the sign is reversed. -/
theorem scalar_backward : ScalarLimit (backward c k) := by
  intro b hb hk
  have ht := smooth_tangentD c k hb
  have htk := compact_tangentD c k hk
  refine ⟨tangentD c k b * c.cutoff, ht.mul c.smooth_cutoff, c.compact_cutoff.mul_left,
    fun y => ?_⟩
  rw [mulOp_mul ht.continuous htk c.smooth_cutoff.continuous c.compact_cutoff]
  refine (deltaAdj_comm_lim c k hb hk (mulOp c.cutoff y)).congr' ?_
  filter_upwards with h
  rw [backward_apply, backward_apply,
    mul_commute hb.continuous hk c.smooth_cutoff.continuous c.compact_cutoff]

end Kirchhoff.Domains.Commutator
