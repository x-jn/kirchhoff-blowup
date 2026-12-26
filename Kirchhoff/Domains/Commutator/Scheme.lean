module

public import Kirchhoff.Domains.Commutator.Forms
public import Kirchhoff.Domains.Difference.Extension
public import Kirchhoff.Domains.Regularity.Tangential

/-!
# First-order forms on the Dirichlet graph

The L² value and gradient of a graph element are extended by zero separately.
This only uses the mass isometry, so even the form-domain inner product has
exactly its original normalization.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains

open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

namespace Commutator

def value (ho : IsOpen Ω) : V Ω →L[ℝ] Full d :=
  (zeroExt ho).toContinuousLinearMap ∘L V.proj Ω

def gradient (ho : IsOpen Ω) (j : Fin d) : V Ω →L[ℝ] Full d :=
  (zeroExt ho).toContinuousLinearMap ∘L
    (PiLp.proj 2 (fun _ : Fin d => H Ω) j ∘L V.gradient Ω)

theorem value_apply (ho : IsOpen Ω) (u : V Ω) :
    value ho u = zeroExt ho (V.val u) := rfl

theorem gradient_apply (ho : IsOpen Ω) (j : Fin d) (u : V Ω) :
    gradient ho j u = zeroExt ho (V.grad u j) := rfl

theorem inner_mem (ho : IsOpen Ω) : Form (value ho) (gradient ho) (innerSL ℝ (E := V Ω)) := by
  have h : (innerSL ℝ (E := V Ω) : V Ω →L[ℝ] V Ω →L[ℝ] ℝ) =
      term (value ho) (value ho) + ∑ j : Fin d, term (gradient ho j) (gradient ho j) := by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    change ⟪u, v⟫_ℝ = ⟪zeroExt ho (V.val u), zeroExt ho (V.val v)⟫_ℝ +
      (∑ j : Fin d, term (gradient ho j) (gradient ho j)) u v
    rw [V.inner_eq, V.mass, V.energy, PiLp.inner_apply, LinearIsometry.inner_map_map,
      sum_apply, sum_apply]
    refine congrArg (_ + ·) <| Finset.sum_congr rfl fun j _ => ?_
    exact ((zeroExt ho).inner_map_map (V.grad u j) (V.grad v j)).symm
  rw [h]
  exact .add (.pair .value .value) (.sum _ fun j => .pair (.grad j) (.grad j))

end Commutator

/-- An explicit scheme for the full graph norm of the Dirichlet form domain. -/
def Regularity.scheme (Ω : Set (Space d)) (ho : IsOpen Ω) : Regularity.Scheme (V Ω) (H Ω) where
  J := V.proj Ω
  forms := {B | Commutator.Form (Commutator.value ho) (Commutator.gradient ho) B}
  inner_mem := Commutator.inner_mem ho
  neg_mem := fun h => Commutator.Form.neg h

end Kirchhoff.Domains
