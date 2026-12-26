module

public import Kirchhoff.Domains.Commutator.Rows

/-!
# The gradient commutators

Only differences of order zero in the graph have to converge strongly. The
uncontrolled differences of first derivatives are exactly the principal
terms, which disappear in the bilinear pairing.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Commutator

open Filter
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d} (c : Chart Ω p)
    (ho : IsOpen Ω) {k : Fin d}

/-- The forward remainder consists of the differentiated shear and cutoff. -/
theorem forward_gradient (hk : k ≠ c.i) (j : Fin d)
    (h₀ : ∀ u, Tendsto (fun h => mulOp (partialD j c.cutoff) (c.delta k h (value ho u)))
      (𝓝[≠] 0) (𝓝 (localized c ho k (partialD j c.cutoff) u))) :
    RowLimit (value ho) (gradient ho) (c.step ho k) (forward c k) (gradient ho j) := by
  refine ⟨shearTerm c k j c.cutoff (gradient ho c.i) + localized c ho k (partialD j c.cutoff),
    .add (shearTerm_row c ho k j c.smooth_cutoff c.compact_cutoff (.grad _))
      (localized_row c ho k (smooth_pd c.smooth_cutoff j) (compact_pd c.compact_cutoff j)), ?_⟩
  intro u
  have hs := apply_limit (dq_lim c k c.smooth_cutoff.continuous c.compact_cutoff j)
    (pull_limit c k (gradient ho c.i u))
  refine (hs.add (h₀ u)).congr' ?_
  filter_upwards [c.step_grad ho hk] with h hh
  rw [gradient_apply ho j (c.step ho k h u), hh u j, forward_apply, gradient_apply ho j u,
    add_assoc, add_sub_cancel_left]
  rfl

/-- For the adjoint the cutoff is differentiated inside the backward
difference. The shear correction is pulled back after multiplication. -/
theorem backward_gradient (hk : k ≠ c.i) (j : Fin d)
    (h₀ : ∀ u, Tendsto (fun h => mulOp (partialD j c.cutoff) (c.delta k h (value ho u)))
      (𝓝[≠] 0) (𝓝 (localized c ho k (partialD j c.cutoff) u))) :
    RowLimit (value ho) (gradient ho) (c.back ho k) (backward c k) (gradient ho j) := by
  have hci := smooth_pd c.smooth_cutoff c.i
  have hki := compact_pd c.compact_cutoff c.i
  have hcj := smooth_pd c.smooth_cutoff j
  have hkj := compact_pd c.compact_cutoff j
  refine ⟨localizedAdj c ho k (partialD j c.cutoff) +
    -(shearTerm c k j c.cutoff (gradient ho c.i) +
      shearTerm c k j (partialD c.i c.cutoff) (value ho)),
    .add (localizedAdj_row c ho k hcj hkj) (.neg (.add
      (shearTerm_row c ho k j c.smooth_cutoff c.compact_cutoff (.grad _))
      (shearTerm_row c ho k j hci hki .value))), ?_⟩
  intro u
  have hs := apply_limit (dq_lim c k c.smooth_cutoff.continuous c.compact_cutoff j)
    (tendsto_const_nhds (x := gradient ho c.i u))
  have ht := apply_limit (dq_lim c k hci.continuous hki j)
    (tendsto_const_nhds (x := value ho u))
  have hr := localizedAdj_lim c ho k hcj hkj u (h₀ u)
  refine (hr.add (pull_limit_variable c k (hs.add ht)).neg).congr' ?_
  filter_upwards [c.back_grad ho hk] with h hh
  rw [gradient_apply ho j (c.back ho k h u), hh u j, backward_apply, gradient_apply ho j u,
    show ∀ a b z : Full d, a + b - z - a = b + -z from fun a b z => by abel]
  rfl

end Kirchhoff.Domains.Commutator
