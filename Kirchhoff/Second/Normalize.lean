module

public import Kirchhoff.Second.Truncate

@[expose] public section

/-! # Exact energy normalization of finite approximants

The squared scale solves a quadratic equation. Rationalizing its positive
root also covers the case of pure velocity data. Vanishing initial
approximants may be left unchanged, since positive limiting energy rules
them out eventually.
-/

noncomputable section
namespace Kirchhoff.Second

open Filter
open scoped Topology

namespace Normalization

/-- Twice the target energy divided by this denominator gives the
squared radial scale. -/
def denom (H : ℝ) (z : X) : ℝ :=
  sq z + Real.sqrt ((sq z)^2 + 2 * H * (‖z.1‖^2)^2)

theorem denom_self (z : X) : denom (energy z) z = 2 * energy z := by
  rw [denom, show (sq z)^2 + 2 * energy z * (‖z.1‖^2)^2 =
    (sq z + (‖z.1‖^2)^2)^2 by unfold sq energy; ring,
    Real.sqrt_sq (by unfold sq; positivity)]
  unfold sq energy
  ring

theorem denom_sq {H : ℝ} (hH : 0 ≤ H) (z : X) :
    denom H z ^ 2 = 2 * sq z * denom H z + 2 * H * (‖z.1‖^2)^2 := by
  have h := Real.sq_sqrt
    (show 0 ≤ (sq z)^2 + 2 * H * (‖z.1‖^2)^2 by positivity)
  unfold denom
  linear_combination h

theorem smul_energy (a : ℝ) (z : X) :
    energy (a • z) = a^2 * sq z + (a^2)^2 * (‖z.1‖^2)^2 / 2 := by
  simp only [energy, sq, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

theorem scaled_energy {H : ℝ} {z : X} (hH : 0 < H) (hd : 0 < denom H z) :
    energy (Real.sqrt (2 * H / denom H z) • z) = H := by
  rw [smul_energy, Real.sq_sqrt (by positivity)]
  apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
  calc
    _ = H * (2 * sq z * denom H z + 2 * H * (‖z.1‖^2)^2) := by
      field_simp
    _ = _ := by rw [← denom_sq hH.le z]

/-- An arbitrary convergent sequence with positive limiting energy can
be normalized along its tail without changing the limiting data. -/
theorem of_tendsto {z : X} {y : ℕ → X} (hz : 0 < energy z)
    (hy : Tendsto y atTop (𝓝 z)) :
    ∃ a : ℕ → ℝ, (∀ j, 0 < a j) ∧ Tendsto a atTop (𝓝 1) ∧
      ∀ᶠ j in atTop, energy (a j • y j) = energy z := by
  have hp : 0 < 2 * energy z := by positivity
  have hc : Continuous (denom (energy z)) := by unfold denom sq; fun_prop
  have hd : Tendsto (fun j => denom (energy z) (y j)) atTop (𝓝 (2 * energy z)) := by
    rw [← denom_self]
    exact (hc.tendsto z).comp hy
  have he := hd.eventually_const_lt hp
  refine ⟨fun j => if 0 < denom (energy z) (y j) then
      Real.sqrt (2 * energy z / denom (energy z) (y j)) else 1, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split <;> positivity
  · have hl := (tendsto_const_nhds (x := 2 * energy z) |>.div hd hp.ne').sqrt
    rw [div_self hp.ne', Real.sqrt_one] at hl
    exact hl.congr' (he.mono fun j hj => (ite_eq_left hj).symm)
  · filter_upwards [he] with j hj
    rw [ite_eq_left hj]
    exact scaled_energy hz hj

end Normalization

/-- A positive rescaling of the first j sine modes matches the original
doubled energy exactly for all sufficiently large j. -/
theorem normalize {z : X} (hz : 0 < energy z) :
    ∃ a : ℕ → ℝ, (∀ j, 0 < a j) ∧ Tendsto a atTop (𝓝 1) ∧
      ∀ᶠ j in atTop, energy (a j • trunc j z) = energy z :=
  Normalization.of_tendsto hz (trunc_tendsto z)

/-- Scalar normalization preserves the spectral cutoff. -/
theorem FiniteData.smul {z : X} (h : FiniteData z) (a : ℝ) : FiniteData (a • z) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h₁, h₂⟩ := hN n hn
  change a * z.1 n = 0 ∧ a * z.2 n = 0
  simp only [h₁, h₂, mul_zero, and_self]

theorem scaled_trunc_tendsto (z : X) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun j => a j • trunc j z) atTop (𝓝 z) := by
  simpa only [one_smul] using ha.smul (trunc_tendsto z)

end Kirchhoff.Second
