module

public import Kirchhoff.RealModes.Orbit
public import Kirchhoff.PDE.Bootstrap
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-!
# Time derivatives for real-frequency orbits

The counting weight controls every fixed polynomial multiplier. This gives
the physical frequency cost in the equation at each step of the induction.
Division by the frequency recovers the actual displacement coefficients.
The towers below include the right derivatives at the initial time.
-/

noncomputable section

namespace Kirchhoff

open Set TimeJet
open scoped ContDiff

variable {T : ℝ} {f : ℝ → ℕ → ℝ} {w : ℕ → ℝ} {C : ℝ} {j k : ℕ}

/-- A multiplier of polynomial growth costs a fixed number of moments. -/
theorem RapidOn.mul_weight (hf : RapidOn T f) (hC : 0 ≤ C)
    (hw : ∀ n, |w n| ≤ C * freq n ^ j) :
    RapidOn T (fun t n => w n * f t n) := by
  intro τ hτ m
  obtain ⟨M, hM, h⟩ := hf τ hτ (m + j)
  refine ⟨_, hM.mul_left C, fun t ht n => ?_⟩
  have hn : 0 ≤ freq n := by unfold freq; positivity
  rw [abs_mul]
  calc
    _ ≤ freq n ^ m * (C * freq n ^ j * |f t n|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw n) (abs_nonneg _))
        (pow_nonneg hn _)
    _ = C * (freq n ^ (m + j) * |f t n|) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h t ht n) hC

/-- The multiplier is time independent, so the same bound works at
every order of differentiation. -/
theorem TimeJet.Jet.mul_weight (hf : Jet T k f) (hC : 0 ≤ C)
    (hw : ∀ n, |w n| ≤ C * freq n ^ j) :
    Jet T k (fun t n => w n * f t n) := by
  induction k generalizing f with
  | zero => exact RapidOn.mul_weight hf hC hw
  | succ _ ih =>
    obtain ⟨ha, f', hd, h'⟩ := hf
    exact ⟨ha.mul_weight hC hw, _, fun t ht n => (hd t ht n).const_mul _, ih h'⟩

/-- On a closed initial interval the same tower computes the iterated
Fréchet derivative in the time variable. This yields a summable majorant
for each spatial weight on every such interval. -/
theorem TimeJet.norm_iteratedFDerivWithin_le {T τ : ℝ} (hτ : τ ∈ Ioo 0 T)
    {f : ℝ → ℕ → ℝ} (h : ∀ k, Jet T k f) (k l : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ t ∈ Icc 0 τ, ∀ n,
      freq n ^ l * ‖iteratedFDerivWithin ℝ k (fun r => f r n) (Icc 0 τ) t‖ ≤ M n := by
  obtain ⟨F, hF, hR, hD⟩ := derivative_tower h
  have he (n k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) :
      iteratedDerivWithin k (fun r => f r n) (Icc 0 τ) t = F k t n := by
    induction k generalizing t with
    | zero => rw [iteratedDerivWithin_zero, hF]
    | succ k ih =>
      rw [iteratedDerivWithin_succ]
      have hd := (hD k t ⟨ht.1, ht.2.trans_lt hτ.2⟩ n).mono
        (show Icc (0 : ℝ) τ ⊆ Ici 0 from Icc_subset_Ici_self)
      exact (derivWithin_congr (fun y hy => ih y hy) (ih t ht)).trans
        (hd.derivWithin (uniqueDiffOn_Icc hτ.1 t ht))
  obtain ⟨M, hM, hm⟩ := hR k τ ⟨hτ.1.le, hτ.2⟩ l
  refine ⟨M, hM, fun t ht n => ?_⟩
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, he n k t ht, Real.norm_eq_abs]
  exact hm t ht n

namespace RealModes.Orbit

variable {ν : ℕ → ℝ} (o : Orbit ν)

include o in
theorem pos_freq (n : ℕ) : 0 < ν n := by
  obtain ⟨c, hc, _, _, h⟩ := o.bounds
  exact (mul_pos hc (show 0 < freq n by unfold freq; positivity)).trans_le (h n).1

include o in
theorem jet_mul_freq (hf : Jet T k f) : Jet T k (fun t n => ν n * f t n) := by
  obtain ⟨_, _, C, hC, h⟩ := o.bounds
  refine hf.mul_weight (j := 1) hC.le fun n => ?_
  rw [abs_of_pos (o.pos_freq n), pow_one]
  exact (h n).2

/-- The strain is the sum of the squares of the weighted displacements.
The product and summation rules for the jets account for all derivatives
of the common coefficient. -/
theorem jets (k : ℕ) : Jet o.T k o.x ∧ Jet o.T k o.v := by
  induction k with
  | zero => exact ⟨o.motion.rapidX, o.motion.rapidV⟩
  | succ k ih =>
    refine ⟨⟨o.motion.rapidX, _, o.motion.dx, o.jet_mul_freq ih.2⟩,
      ⟨o.motion.rapidV, _, o.motion.dv, ?_⟩⟩
    have hs : Jet o.T k (fun t n => o.x t n ^ 2) := by
      simpa only [sq] using ih.1.mul ih.1
    apply ((o.jet_mul_freq (ih.1.add (hs.tsum_mul ih.1))).const_mul (-1)).congr
    intro t _ n
    unfold modalStrain
    ring

theorem jetX (k : ℕ) : Jet o.T k o.x := (o.jets k).1
theorem jetV (k : ℕ) : Jet o.T k o.v := (o.jets k).2

/-- The displacement coefficient differentiates to the physical velocity,
with no residual factor from the choice of the frequency grid. -/
theorem du : Derives o.T (fun t n => o.x t n / ν n) o.v := by
  intro t ht n
  have h := (o.motion.dx t ht n).div_const (ν n)
  rw [mul_div_cancel_left₀ _ (o.pos_freq n).ne'] at h
  exact h

include o in
theorem rapid_div_freq (hf : RapidOn T f) : RapidOn T (fun t n => f t n / ν n) := by
  obtain ⟨c, hc, _, _, h⟩ := o.bounds
  simp only [div_eq_inv_mul]
  refine hf.bounded_mul (f := fun _ n => (ν n)⁻¹) fun _ _ => ⟨c⁻¹, fun _ _ n => ?_⟩
  rw [abs_of_pos (inv_pos.mpr (o.pos_freq n))]
  exact inv_anti₀ hc ((le_mul_of_one_le_right hc.le (by simp [freq])).trans (h n).1)

theorem jetU (k : ℕ) : Jet o.T k (fun t n => o.x t n / ν n) := by
  have hr := o.rapid_div_freq o.motion.rapidX
  cases k with
  | zero => exact hr
  | succ k => exact ⟨hr, _, o.du, o.jetV k⟩

theorem derivativesX :
    ∃ F : ℕ → ℝ → ℕ → ℝ, F 0 = o.x ∧ (∀ k, RapidOn o.T (F k)) ∧
      ∀ k, Derives o.T (F k) (F (k + 1)) :=
  derivative_tower o.jetX

theorem derivativesV :
    ∃ F : ℕ → ℝ → ℕ → ℝ, F 0 = o.v ∧ (∀ k, RapidOn o.T (F k)) ∧
      ∀ k, Derives o.T (F k) (F (k + 1)) :=
  derivative_tower o.jetV

theorem derivativesU :
    ∃ F : ℕ → ℝ → ℕ → ℝ, F 0 = (fun t n => o.x t n / ν n) ∧
      (∀ k, RapidOn o.T (F k)) ∧ ∀ k, Derives o.T (F k) (F (k + 1)) :=
  derivative_tower o.jetU

theorem contDiffOn_X (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t => o.x t n) (Ico 0 o.T) :=
  contDiffOn_component o.jetX n

theorem contDiffOn_V (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t => o.v t n) (Ico 0 o.T) :=
  contDiffOn_component o.jetV n

theorem contDiffOn_U (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t => o.x t n / ν n) (Ico 0 o.T) :=
  contDiffOn_component o.jetU n

theorem contDiffOn_modalStrain : ContDiffOn ℝ ∞ (modalStrain o.x) (Ico 0 o.T) :=
  TimeJet.contDiffOn_modalStrain o.jetX

end RealModes.Orbit
end Kirchhoff
