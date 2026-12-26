module

public import Kirchhoff.Domains.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative energy on the Dirichlet form domain

Compare two trajectories using the full graph norm of the displacement
difference, weighted by the stiffness of the first one. This includes an
extra mass term. Its derivative costs a bounded multiple of the energy and
makes coercivity immediate. The principal part cancels by the weak equation
with the velocity difference as test function.
-/

noncomputable section

namespace Kirchhoff.Domains

open Set
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {T S t : ℝ}

/-- A strong trajectory with its variational Dirichlet Laplacian. -/
structure StrongPath (Ω : Set (Space d)) (T : ℝ) where
  u : ℝ → V Ω
  v : ℝ → V Ω
  lap : ℝ → H Ω
  du : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (v t) (Ici 0) t
  dv : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun r => V.val (v r))
    ((-(1 + ‖V.grad (u t)‖ ^ 2)) • lap t) (Ici 0) t
  cv : ContinuousOn v (Ico 0 T)
  cl : ContinuousOn lap (Ico 0 T)
  form : ∀ t ∈ Ico 0 T, ∀ z : V Ω, V.energy (u t) z = ⟪lap t, V.val z⟫

namespace StrongPath

variable (a : StrongPath Ω T) (b : StrongPath Ω S)

def state (t : ℝ) : V Ω × H Ω := (a.u t, V.val (a.v t))

theorem cu : ContinuousOn a.u (Ico 0 T) :=
  fun _ ht => (a.du _ ht).continuousWithinAt.mono Ico_subset_Ici_self

theorem continuous_state : ContinuousOn a.state (Ico 0 T) :=
  a.cu.prodMk ((V.proj Ω).continuous.comp_continuousOn a.cv)

/-- Kirchhoff stiffness of the first trajectory. -/
def c (t : ℝ) : ℝ := 1 + ‖V.grad (a.u t)‖ ^ 2

def dc (t : ℝ) : ℝ := 2 * ⟪V.grad (a.u t), V.grad (a.v t)⟫

theorem c_ge (t : ℝ) : 1 ≤ a.c t := le_add_of_nonneg_right (sq_nonneg _)

theorem deriv_c (ht : t ∈ Ico 0 T) : HasDerivWithinAt a.c (a.dc t) (Ici 0) t :=
  HasDerivWithinAt.const_add 1
    (((V.gradient Ω).hasFDerivAt.comp_hasDerivWithinAt t (a.du t ht)).norm_sq)

theorem continuous_c : ContinuousOn a.c (Ico 0 T) :=
  fun _ ht => (a.deriv_c ht).continuousWithinAt.mono Ico_subset_Ici_self

theorem continuous_dc : ContinuousOn a.dc (Ico 0 T) :=
  continuousOn_const.mul (((V.gradient Ω).continuous.comp_continuousOn a.cu).inner
    ((V.gradient Ω).continuous.comp_continuousOn a.cv))

def energy (t : ℝ) : ℝ :=
  ‖V.val (a.v t) - V.val (b.v t)‖ ^ 2 + a.c t * ‖a.u t - b.u t‖ ^ 2

def change (t : ℝ) : ℝ :=
  let x := a.u t - b.u t
  let w := V.val (a.v t) - V.val (b.v t)
  a.dc t * ‖x‖ ^ 2 + 2 * a.c t * ⟪V.val x, w⟫ +
    2 * (b.c t - a.c t) * ⟪w, b.lap t⟫

/-- The gradients of the velocity difference have canceled. -/
theorem deriv_energy (ht : t ∈ Ico 0 T) (hs : t ∈ Ico 0 S) :
    HasDerivWithinAt (a.energy b) (a.change b t) (Ici 0) t := by
  have hk := ((a.dv t ht).fun_sub (b.dv t hs)).norm_sq
  have hp := (a.deriv_c ht).fun_mul (HasDerivWithinAt.norm_sq (F := V Ω) ((a.du t ht).fun_sub (b.du t hs)))
  apply (hk.fun_add hp).congr_deriv
  have he : ⟪a.u t - b.u t, a.v t - b.v t⟫ =
      ⟪V.val (a.u t - b.u t), V.val (a.v t) - V.val (b.v t)⟫ +
      (⟪V.val (a.v t) - V.val (b.v t), a.lap t⟫ -
        ⟪V.val (a.v t) - V.val (b.v t), b.lap t⟫) := by
    rw [V.inner_eq, V.mass]
    have hx : V.energy (a.u t - b.u t) (a.v t - b.v t) =
        V.energy (a.u t) (a.v t - b.v t) - V.energy (b.u t) (a.v t - b.v t) := by
      rw [V.energy, V.grad, map_sub, inner_sub_left]
      rfl
    rw [hx, a.form t ht, b.form t hs, show V.val (a.v t - b.v t) =
      V.val (a.v t) - V.val (b.v t) from map_sub (V.proj Ω) _ _,
      real_inner_comm _ (a.lap t), real_inner_comm _ (b.lap t)]
  dsimp only [change]
  rw [he, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  unfold c
  ring

end StrongPath
end Kirchhoff.Domains
