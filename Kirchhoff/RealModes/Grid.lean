module

public import Kirchhoff.PDE.Series
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Real frequencies indexed by the natural numbers

The index weight `freq n = n+1` is convenient for compactness. The physical
frequency in the normalized clock is always `Grid.ν n`. The two comparisons
allow us to reuse polynomial majorants, without identifying the two numbers.
The low-priority instance recovers the original sine construction.
-/

noncomputable section

namespace Kirchhoff

class Grid where
  ν : ℕ → ℝ
  lower : ∀ n, freq n / 2 ≤ ν n
  upper : ∀ n, ν n ≤ 2 * freq n
  pick : ℝ → ℕ
  near : ∀ r : ℝ, 1 ≤ r → |ν (pick r) - r| ≤ 1 / 2

namespace Grid

set_option linter.concreteInstances false in
theorem pos [Grid] (n : ℕ) : 0 < ν n :=
  lt_of_lt_of_le (by unfold freq; positivity) (lower n)

instance (priority := low) sine : Grid where
  ν := freq
  lower n := half_le_self (by unfold freq; positivity)
  upper n := by
    have : 0 < freq n := by unfold freq; positivity
    linarith
  pick r := (round r).toNat - 1
  near r hr := by
    have hp : (1 : ℝ) ≤ (round r : ℝ) := by
      by_contra! h
      have hi : round r < 1 := by exact_mod_cast h
      have hn : (round r : ℝ) ≤ 0 := by exact_mod_cast (show round r ≤ 0 by omega)
      linarith [(abs_le.mp (abs_sub_round r)).2]
    have h₀ : 1 ≤ round r := by exact_mod_cast hp
    have h₁ : 1 ≤ (round r).toNat := by omega
    have h₂ : ((round r).toNat : ℝ) = (round r : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ round r by omega)
    rw [freq, Nat.cast_sub h₁, Nat.cast_one, sub_add_cancel, h₂, abs_sub_comm]
    exact abs_sub_round _

end Grid

/-- The actual modal system, with `x` weighted by the eigenfrequency.
`RapidOn` is a decay condition in the counting index. -/
structure Driven (ν : ℕ → ℝ) (b T : ℝ) (x v : ℝ → ℕ → ℝ) : Prop where
  rapidX : RapidOn T x
  rapidV : RapidOn T v
  dx : ∀ t ∈ Set.Ico 0 T, ∀ n,
    HasDerivWithinAt (fun s => x s n) (ν n * v t n) (Set.Ici 0) t
  dv : ∀ t ∈ Set.Ico 0 T, ∀ n,
    HasDerivWithinAt (fun s => v s n) (-ν n * (b + modalStrain x t) * x t n) (Set.Ici 0) t

theorem Driven.sine {b T : ℝ} {x v : ℝ → ℕ → ℝ} (h : Driven freq b T x v) :
    ModalSolution b T x v := ⟨h.rapidX, h.rapidV, h.dx, h.dv⟩

end Kirchhoff
