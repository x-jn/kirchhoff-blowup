module

public import Kirchhoff.Domains.Uniqueness.Realization
public import Kirchhoff.Domains.Test.Boundary
public import Kirchhoff.Domains.Spacetime.Strong

@[expose] public section

/-!
# Maximal classical lifetime

Every smooth solution of the pointwise equation gives a strong path. In
particular this applies to an arbitrary competing solution, with no prior
spectral representation and no bounds at its right endpoint.
-/

noncomputable section

namespace Kirchhoff.Domains.SmoothSolution

open Set MeasureTheory Filter
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {T S : ℝ}
  {u v w z : ℝ → Space d → ℝ} {u₀ u₁ : Space d → ℝ}

private theorem lift (hΩ : SmoothBounded Ω)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ closure Ω))
    (hz : ∀ t ∈ Ico 0 T, ∀ x ∈ frontier Ω, u t x = 0) :
    ∃ U : ℝ → V Ω, ∀ t ∈ Ico 0 T, (V.val (U t) : Space d → ℝ) =ᵐ[μ Ω] u t := by
  have h (t : ℝ) : ∃ p : V Ω, t ∈ Ico 0 T → (V.val p : Space d → ℝ) =ᵐ[μ Ω] u t := by
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨p, hp⟩ := exists_dirichlet hΩ.isOpen hΩ.bounded (Spacetime.smooth_slice hs ht) (hz t ht)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose U hU using h
  exact ⟨U, hU⟩

/-- The weak Dirichlet operator on the displacement agrees with its classical
negative Laplacian. The stiffness is the one defined by the gradient form. -/
theorem strong_path (hu : SmoothSolution Ω u v T u₀ u₁) (hΩ : SmoothBounded Ω)
    (hT : 0 < T) : ∃ a : StrongPath Ω T, a.Represents u v := by
  obtain ⟨U, hU⟩ := lift hΩ hu.smoothU fun t ht x hx => (hu.boundary t ht x hx).1
  obtain ⟨W, hW⟩ := lift hΩ hu.smoothV fun t ht x hx => (hu.boundary t ht x hx).2
  obtain ⟨L, hL, cl, cv, du, dv⟩ := hu.strong hΩ hT hU hW
  have hu' (t : ℝ) (ht : t ∈ Ico 0 T) : ContDiffOn ℝ ∞ (u t) Ω :=
    (Spacetime.smooth_slice hu.smoothU ht).mono subset_closure
  have hs (t : ℝ) (ht : t ∈ Ico 0 T) : ‖V.grad (U t)‖ ^ 2 = strain Ω (u t) := by
    rw [← real_inner_self_eq_norm_sq]
    exact V.energy_self_integral hΩ.isOpen (U t) (hu' t ht) (hU t ht)
  let a : StrongPath Ω T := {
    u := U
    v := W
    lap := L
    du := du
    dv := fun t ht => by rw [hs t ht]; exact dv t ht
    cv := cv
    cl := cl
    form := fun t ht => V.energy_of_negLap hΩ.isOpen (U t) (hu' t ht) (hU t ht) (hL t ht)
  }
  exact ⟨a, fun t ht => ⟨hU t ht, hW t ht⟩⟩

/-- The initial pair determines the solution and its time derivative
everywhere on the common cylinder, up to and including its lateral boundary. -/
theorem unique (hu : SmoothSolution Ω u v T u₀ u₁)
    (hw : SmoothSolution Ω w z S u₀ u₁) (hΩ : SmoothBounded Ω)
    {t : ℝ} (ht : t ∈ Ico 0 T) (hs : t ∈ Ico 0 S) (x : Space d) (hx : x ∈ closure Ω) :
    u t x = w t x ∧ v t x = z t x := by
  obtain ⟨_, ha⟩ := hu.strong_path hΩ (ht.1.trans_lt ht.2)
  obtain ⟨_, hb⟩ := hw.strong_path hΩ (hs.1.trans_lt hs.2)
  exact hu.unique_of_paths hw hΩ.isOpen ha hb ht hs x hx

/-- Loss of the strong energy limit precludes every longer smooth solution
with the same initial data. -/
theorem maximal (hu : SmoothSolution Ω u v T u₀ u₁) (hΩ : SmoothBounded Ω) (hT : 0 < T)
    (Z : ℝ → V Ω × H Ω)
    (hZ : ∀ t ∈ Ico 0 T, (V.val (Z t).1 : Space d → ℝ) =ᵐ[μ Ω] u t ∧
      ((Z t).2 : Space d → ℝ) =ᵐ[μ Ω] v t)
    (hno : ∀ z, ¬ Tendsto Z (𝓝[<] T) (𝓝 z)) : IsGreatest (lifespans Ω u₀ u₁) T := by
  refine ⟨⟨hT, u, v, hu⟩, ?_⟩
  rintro S ⟨hS, w, z, hw⟩
  by_contra! hTS
  obtain ⟨a, ha⟩ := hu.strong_path hΩ hT
  obtain ⟨b, hb⟩ := hw.strong_path hΩ hS
  exact hno (b.state T) (hu.continuation_limit hw hΩ.isOpen ha hb hT hTS Z hZ)

end Kirchhoff.Domains.SmoothSolution
