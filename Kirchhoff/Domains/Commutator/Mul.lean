module

public import Kirchhoff.Domains.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Tactic.Ring

/-!
# Multiplication on the ambient real Hilbert space

Extending test functions by zero lets us perform all changes of variables on the
whole Euclidean space. The multipliers converging in the commutator calculation
are controlled in operator norm by uniform bounds for their scalar symbols.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

/-- Real Lebesgue space on the full ambient Euclidean space. -/
abbrev Full (d : ℕ) := Lp ℝ 2 (volume : Measure (Space d))

variable {d : ℕ} {a b : Space d → ℝ}

/-- Multiplication by an essentially bounded scalar coefficient. -/
def mulOp (b : Space d → ℝ) : Full d →L[ℝ] Full d := by
  classical
  exact if h : MemLp b ∞ volume then
    (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2 (h.toLp b)
  else 0

theorem mulOp_ae_of_memLp (hb : MemLp b ∞ volume) (u : Full d) :
    mulOp b u =ᵐ[volume] fun x => b x * u x := by
  rw [mulOp, dite_eq_left hb]
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hb.toLp b) u,
    hb.coeFn_toLp] with x hx hbx
  exact hx.trans (congrArg (fun z => z * u x) hbx)

theorem mulOp_ae (hbc : Continuous b) (hbk : HasCompactSupport b) (u : Full d) :
    mulOp b u =ᵐ[volume] fun x => b x * u x :=
  mulOp_ae_of_memLp (hbc.memLp_top_of_hasCompactSupport hbk volume) u

theorem mulOp_inner (hbc : Continuous b) (hbk : HasCompactSupport b) (u v : Full d) :
    ⟪mulOp b u, v⟫_ℝ = ⟪u, mulOp b v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulOp_ae hbc hbk u, mulOp_ae hbc hbk v] with x hxu hxv
  rw [hxu, hxv]
  change v x * (b x * u x) = b x * v x * u x
  ring

theorem mulOp_mul (hac : Continuous a) (hak : HasCompactSupport a)
    (hbc : Continuous b) (hbk : HasCompactSupport b) (u : Full d) :
    mulOp (a * b) u = mulOp a (mulOp b u) := by
  apply Lp.ext
  filter_upwards [mulOp_ae (hac.mul hbc) hak.mul_right u,
    mulOp_ae hac hak (mulOp b u), mulOp_ae hbc hbk u] with x hx hy hz
  rw [hx, hy, hz, Pi.mul_apply, mul_assoc]

theorem mulOp_norm_le (hbc : Continuous b) (hbk : HasCompactSupport b)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, ‖b x‖ ≤ M) :
    ‖mulOp b‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulOp_ae hbc hbk u] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem mulOp_dist_le (hac : Continuous a) (hak : HasCompactSupport a)
    (hbc : Continuous b) (hbk : HasCompactSupport b)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, dist (a x) (b x) ≤ M) :
    dist (mulOp a) (mulOp b) ≤ M := by
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro u
  change ‖mulOp a u - mulOp b u‖ ≤ M * ‖u‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (mulOp a u) (mulOp b u), mulOp_ae hac hak u,
    mulOp_ae hbc hbk u] with x hs hx hy
  rw [hs, Pi.sub_apply, hx, hy, ← sub_mul, norm_mul, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

/-- A uniform limit of coefficients gives an operator-norm limit. -/
theorem tendsto_mulOp {ι : Type*} {l : Filter ι} {f : ι → Space d → ℝ}
    (hbc : Continuous b) (hbk : HasCompactSupport b)
    (hf : ∀ᶠ i in l, Continuous (f i) ∧ HasCompactSupport (f i))
    (hu : TendstoUniformly f b l) :
    Tendsto (fun i => mulOp (f i)) l (𝓝 (mulOp b)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hf, Metric.tendstoUniformly_iff.mp hu (ε / 2) (half_pos hε)] with i hi h
  rw [dist_comm]
  exact lt_of_le_of_lt
    (mulOp_dist_le hbc hbk hi.1 hi.2 (half_pos hε).le (fun x => (h x).le))
    (half_lt_self hε)

end Kirchhoff.Domains
