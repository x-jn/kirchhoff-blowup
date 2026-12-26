module

public import Kirchhoff.Second.Basic

@[expose] public section

/-! # Uniform separation on one energy surface -/

noncomputable section
namespace Kirchhoff.Second

/-- The same constants work at every positive observation time and scale. -/
def Separation : Prop :=
  ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧
    ∀ T : ℝ, 0 < T → ∀ m : ℕ, 0 < m →
      ∃ Z W : ℝ → X, Global Z ∧ Global W ∧ Physical Z ∧ Physical W ∧
        Two m Z ∧ Two m W ∧ energy (Z 0) = 2002000 ∧ energy (W 0) = 2002000 ∧
        (∀ t : ℝ, t ≤ T → gap (Z t) (W t) ≤ C * Real.exp (-c * (m : ℝ) * (T-t))) ∧
        ∀ t : ℝ, T ≤ t → δ ≤ gap (Z t) (W t)

/-- Failure of uniform continuity at every fixed positive time. -/
def Nonuniform : Prop :=
  ∀ T : ℝ, 0 < T → ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
    ∃ (m : ℕ) (Z W : ℝ → X), 0 < m ∧ Global Z ∧ Global W ∧ Physical Z ∧ Physical W ∧
      Two m Z ∧ Two m W ∧ energy (Z 0) = 2002000 ∧ energy (W 0) = 2002000 ∧
      gap (Z 0) (W 0) < η ∧ ε ≤ gap (Z T) (W T)

/-- No positive Hölder exponent survives any fixed finite loss at the output. -/
def NoHolder : Prop :=
  ∀ T : ℝ, 0 < T → ∀ s : ℝ, 0 ≤ s → ∀ α : ℝ, 0 < α → ∀ L : ℝ, 0 < L →
    ∃ (m : ℕ) (Z W : ℝ → X), 0 < m ∧ Global Z ∧ Global W ∧ Physical Z ∧ Physical W ∧
      Two m Z ∧ Two m W ∧ energy (Z 0) = 2002000 ∧ energy (W 0) = 2002000 ∧
      L * (gap (Z 0) (W 0)) ^ α < weakGap s (Z T) (W T)

end Kirchhoff.Second
