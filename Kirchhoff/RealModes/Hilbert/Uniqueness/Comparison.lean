module

public import Kirchhoff.RealModes.Hilbert.Powers
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative energy for a positive self-adjoint operator

The mass of the displacement difference is included in the comparison
energy. This controls the difference of the two scalar coefficients even
for an operator whose positive spectrum has no lower bound. Symmetry of
the operator cancels the terms involving its action on the velocity.
-/

noncomputable section

namespace Kirchhoff.RealModes.Hilbert.Stability

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic comparison with the first trajectory's stiffness. -/
def energy (u v a w z p : ℝ → E) (t : ℝ) : ℝ :=
  ‖u t - w t‖ ^ 2 + ‖v t - z t‖ ^ 2 +
  (1 + ⟪a t, u t⟫) * ⟪a t - p t, u t - w t⟫

def change (u v a w z p : ℝ → E) (t : ℝ) : ℝ :=
  2 * ⟪u t - w t, v t - z t⟫ -
  2 * ⟪a t + p t, u t - w t⟫ * ⟪v t - z t, p t⟫ +
  2 * ⟪a t, v t⟫ * ⟪a t - p t, u t - w t⟫

def rate (v a p : ℝ → E) (t : ℝ) : ℝ :=
  1 + (‖a t + p t‖ ^ 2 + ‖p t‖ ^ 2) + |2 * ⟪a t, v t⟫|

private theorem two_inner (x y : E) :
    |2 * ⟪x, y⟫| ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  linarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem product_bound (x y p q : E) :
    |2 * ⟪p, x⟫ * ⟪y, q⟫| ≤ ‖p‖ ^ 2 * ‖x‖ ^ 2 + ‖q‖ ^ 2 * ‖y‖ ^ 2 := by
  have hab (a b : ℝ) : |2 * a * b| ≤ a ^ 2 + b ^ 2 := by
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  apply (hab _ _).trans
  have h (s r : E) : ⟪s, r⟫ ^ 2 ≤ ‖s‖ ^ 2 * ‖r‖ ^ 2 := by
    simpa only [sq, real_inner_self_eq_norm_mul_norm] using real_inner_mul_inner_self_le s r
  rw [real_inner_comm q y]
  exact add_le_add (h p x) (h q y)

variable [CompleteSpace E] {A : E →ₗ.[ℝ] E} {S T t : ℝ}
  {u v a b w z p q : ℝ → E}

/-- Symmetry expressed using the two actual graph pairs. -/
theorem graph_symm (hA : IsSelfAdjoint A) {x y a b : E}
    (hx : (x, a) ∈ A.graph) (hy : (y, b) ∈ A.graph) : ⟪a, y⟫ = ⟪b, x⟫ := by
  exact (HasPower.symmetry hA hx hy).trans (real_inner_comm _ _)

theorem deriv_energy (h : Solution A T u v a b) (h' : Solution A S w z p q)
    (hA : IsSelfAdjoint A) (ht : t ∈ Ico 0 T) (hs : t ∈ Ico 0 S) :
    HasDerivWithinAt (energy u v a w z p) (change u v a w z p t) (Ici 0) t := by
  have hu := (h.du t ht).fun_sub (h'.du t hs)
  have hv := (h.dv t ht).fun_sub (h'.dv t hs)
  have ha := (h.da t ht).fun_sub (h'.da t hs)
  have hc := ((h.da t ht).inner ℝ (h.du t ht)).const_add 1
  apply ((hu.norm_sq.fun_add hv.norm_sq).fun_add (hc.fun_mul (ha.inner ℝ hu))).congr_deriv
  have e₁ := graph_symm hA (h.Av t ht) (h.Au t ht)
  have e₂ := graph_symm hA (h'.Au t hs) (h.Au t ht)
  have e₃ : ⟪b t - q t, u t - w t⟫ = ⟪a t - p t, v t - z t⟫ :=
    graph_symm hA (A.graph.sub_mem (h.Av t ht) (h'.Av t hs))
      (A.graph.sub_mem (h.Au t ht) (h'.Au t hs))
  have e₄ : ⟪a t - p t, v t - z t⟫ = ⟪v t - z t, a t⟫ - ⟪v t - z t, p t⟫ := by
    rw [real_inner_comm, inner_sub_right]
  have e₅ : ⟪a t + p t, u t - w t⟫ = ⟪a t, u t⟫ - ⟪p t, w t⟫ := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, e₂]
    ring
  dsimp only [change]
  rw [e₁, e₃, e₄, e₅, inner_sub_right (v t - z t), real_inner_smul_right,
    real_inner_smul_right]
  ring

omit [CompleteSpace E] in
theorem lower (h : Solution A T u v a b) (h' : Solution A S w z p q)
    (hpos : Positive A) (ht : t ∈ Ico 0 T) (hs : t ∈ Ico 0 S) :
    ‖u t - w t‖ ^ 2 + ‖v t - z t‖ ^ 2 + ⟪a t - p t, u t - w t⟫ ≤ energy u v a w z p t := by
  have h₁ := hpos _ _ (h.Au t ht)
  have h₂ : 0 ≤ ⟪a t - p t, u t - w t⟫ :=
    hpos _ _ (A.graph.sub_mem (h.Au t ht) (h'.Au t hs))
  unfold energy
  linarith only [mul_nonneg h₁ h₂]

omit [CompleteSpace E] in
theorem change_bound (h : Solution A T u v a b) (h' : Solution A S w z p q)
    (hpos : Positive A) (ht : t ∈ Ico 0 T) (hs : t ∈ Ico 0 S) :
    ‖change u v a w z p t‖ ≤ rate v a p t * ‖energy u v a w z p t‖ := by
  have h₀ : 0 ≤ ⟪a t - p t, u t - w t⟫ :=
    hpos _ _ (A.graph.sub_mem (h.Au t ht) (h'.Au t hs))
  have he := (lower h h' hpos ht hs).trans (le_abs_self _)
  let D := ‖energy u v a w z p t‖
  have h₁ : ‖u t - w t‖ ^ 2 + ‖v t - z t‖ ^ 2 ≤ D :=
    (le_add_of_nonneg_right h₀).trans he
  have h₂ : ‖u t - w t‖ ^ 2 ≤ D := (le_add_of_nonneg_right (sq_nonneg _)).trans h₁
  have h₃ : ‖v t - z t‖ ^ 2 ≤ D := (le_add_of_nonneg_left (sq_nonneg _)).trans h₁
  have h₄ : ⟪a t - p t, u t - w t⟫ ≤ D :=
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans he
  unfold change rate
  rw [Real.norm_eq_abs, add_mul, add_mul, one_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((two_inner _ _).trans h₁) ?_)) ?_)
  · exact (product_bound _ _ _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
      (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)))
  · rw [abs_mul, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)

end Kirchhoff.RealModes.Hilbert.Stability
