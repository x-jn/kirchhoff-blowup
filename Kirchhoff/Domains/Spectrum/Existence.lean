module

public import Kirchhoff.Domains.Spectrum.Basis
public import Kirchhoff.Domains.Spectrum.Resolvent
public import Kirchhoff.Domains.Compact.Rellich
public import Kirchhoff.Domains.Test.Green

@[expose] public section

/-!
# Existence of the Dirichlet eigenbasis

Compactness of the form embedding and density of its range give the
spectral resolution. Poincaré's inequality rules out zero frequency.
This argument requires no regularity of the boundary.
-/

noncomputable section

namespace Kirchhoff.Domains

open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

private theorem val_lt_graph (hd : 0 < d) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : V Ω) (hu : V.proj Ω u ≠ 0) : ‖V.proj Ω u‖ ^ 2 < ‖u‖ ^ 2 := by
  have hg : V.grad u ≠ 0 := fun h => hu (V.val_eq_zero_of_grad_eq_zero hd ho hb u h)
  rw [← real_inner_self_eq_norm_sq u, V.inner_eq, V.mass, V.energy,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg))

private theorem energy_eq_of_graph {x : H Ω} {m z : V Ω} {ν : ℝ}
    (hm : V.proj Ω m = x) (h : ⟪m, z⟫_ℝ = (1 + ν ^ 2) * ⟪x, V.proj Ω z⟫_ℝ) :
    V.energy m z = ν ^ 2 * ⟪x, V.val z⟫_ℝ := by
  rw [V.inner_eq, V.mass, V.val, V.val, hm, add_mul, one_mul] at h
  exact add_left_cancel h

/-- A real orthonormal basis of positive Dirichlet modes on every bounded
open set in positive dimension. -/
theorem exists_dirichletBasis (hd : 0 < d) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    Nonempty (DirichletBasis Ω) := by
  obtain ⟨ι, e, ν, m, hν, hm, hw⟩ :=
    exists_form_basis (F := V Ω) (E := H Ω) (V.proj Ω)
      (V.compact_proj ho hb) (fun x h => eq_zero_of_inner_test ho (u := x) (fun φ => h φ.toV))
      (val_lt_graph hd ho hb)
  exact ⟨⟨ι, e, ν, hν, m, hm, fun i z => energy_eq_of_graph (hm i) (hw i z)⟩⟩

/-- One choice of basis for the concrete problem. -/
def dirichletBasis (hd : 0 < d) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    DirichletBasis Ω :=
  Classical.choice (exists_dirichletBasis hd ho hb)

end Kirchhoff.Domains
