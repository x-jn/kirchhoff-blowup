module

public import Kirchhoff.Domains.Commutator.Principal
public import Kirchhoff.Domains.Commutator.Scheme
public import Kirchhoff.Domains.Difference.Graph

/-!
# First-order rows for the gradient remainders

The gradient of a localized graph difference has terms from the differentiated
cutoff and the differentiated shear. These terms have limits on the full
ambient space expressed directly in the value and gradient of the input.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Commutator

open Filter
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d} (c : Chart Ω p)
    (ho : IsOpen Ω) (k : Fin d)

/-- An arbitrary compact localization of the directional derivative of the input. -/
def localized (b : Space d → ℝ) : V Ω →L[ℝ] Full d :=
  (mulOp b ∘L gradient ho k) + (mulOp (b * partialD k c.g) ∘L gradient ho c.i)

theorem localized_row {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :
    Row (value ho) (gradient ho) (localized c ho k b) :=
  .add (.mul (.grad k) hb hk)
    (.mul (.grad c.i) (hb.mul (smooth_pd c.smooth k)) hk.mul_right)

/-- The backward difference acts on the product before taking the limit. -/
def localizedAdj (b : Space d → ℝ) : V Ω →L[ℝ] Full d :=
  -(localized c ho k b + (mulOp (tangentD c k b) ∘L value ho))

theorem localizedAdj_row {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b)
    (hk : HasCompactSupport b) :
    Row (value ho) (gradient ho) (localizedAdj c ho k b) :=
  .neg (.add (localized_row c ho k hb hk)
    (.mul .value (smooth_tangentD c k hb) (compact_tangentD c k hk)))

theorem localizedAdj_lim {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b)
    (hk : HasCompactSupport b) (u : V Ω)
    (h₀ : Tendsto (fun h => mulOp b (c.delta k h (value ho u))) (𝓝[≠] 0)
      (𝓝 (localized c ho k b u))) :
    Tendsto (fun h => c.deltaAdj k h (mulOp b (value ho u))) (𝓝[≠] 0)
      (𝓝 (localizedAdj c ho k b u)) := by
  have h₁ := delta_comm_lim c k hb hk (value ho u)
  refine ((h₀.add h₁).comp neg_punctured).neg.congr' ?_
  filter_upwards with h
  rw [Function.comp_apply, deltaAdj_eq]
  abel

/-- Limiting scalar coefficient contributed by the shear gradient. -/
def shearTerm (j : Fin d) (b : Space d → ℝ) (P : V Ω →L[ℝ] Full d) :
    V Ω →L[ℝ] Full d :=
  mulOp (b * tangentD c k (partialD j c.g)) ∘L P

theorem shearTerm_row (j : Fin d) {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b)
    (hk : HasCompactSupport b) {P : V Ω →L[ℝ] Full d} (hP : Row (value ho) (gradient ho) P) :
    Row (value ho) (gradient ho) (shearTerm c k j b P) :=
  .mul hP (hb.mul (smooth_tangentD c k (smooth_pd c.smooth j))) hk.mul_right

theorem forward_value {k : Fin d} (hk : k ≠ c.i) :
    RowLimit (value ho) (gradient ho) (c.step ho k) (forward c k) (value ho) := by
  refine ⟨0, .zero, fun u => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [c.step_val ho hk] with h hh
  rw [value_apply, forward_apply, value_apply, hh u, sub_self]
  rfl

theorem backward_value {k : Fin d} (hk : k ≠ c.i) :
    RowLimit (value ho) (gradient ho) (c.back ho k) (backward c k) (value ho) := by
  refine ⟨0, .zero, fun u => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [c.back_val ho hk] with h hh
  rw [value_apply, backward_apply, value_apply, hh u, sub_self]
  rfl

end Kirchhoff.Domains.Commutator
