module

public import Kirchhoff.Second.ScaleNorm
public import Kirchhoff.Second.Embed
public import Kirchhoff.Second.Dilate

@[expose] public section

/-!
# Putting the normalized trajectories into the energy space

The physical trajectory contains only the two slots numbered 5m−1 and
18m−1 in the zero-based sequence. Its normalized time equals zero at T.
The bounds hold on both closed half-lines meeting there.
-/

noncomputable section

namespace Kirchhoff.Second.Scale

open Dilate (index tau curve rescale)
open scoped ContDiff

variable {m : ℕ} {T : ℝ} {W P : ℝ → Modal.State (Fin 2)}

def slots (hm : 0 < m) : Fin 2 ↪ ℕ := ⟨index m, Dilate.injective hm⟩

def trajectory (hm : 0 < m) (T : ℝ) (W : ℝ → Modal.State (Fin 2)) : ℝ → X :=
  embed (slots hm) ∘ curve m T W

theorem global_trajectory (hm : 0 < m) (T : ℝ)
    (hW : ∀ t, HasDerivAt W (Modal.field (1 / 2000) ![1, 18 / 5] (W t)) t) :
    Global (trajectory hm T W) :=
  global_embed (slots hm) (Dilate.solves hm T hW)

theorem smooth_trajectory (hm : 0 < m) (T : ℝ)
    (hW : ∀ t, HasDerivAt W (Modal.field (1 / 2000) ![1, 18 / 5] (W t)) t) :
    ContDiff ℝ ∞ (trajectory hm T W) :=
  smooth_embed (slots hm) (Dilate.solves hm T hW)

theorem energy_trajectory (hm : 0 < m) (T : ℝ)
    (hW : ∀ t, Modal.energy (1 / 2000) (W t) = 1001 / 2000) (t : ℝ) :
    energy (trajectory hm T W t) = 2002000 := by
  rw [trajectory, Function.comp_apply, energy_embed]
  exact Dilate.energy (hW _)

theorem two_trajectory (hm : 0 < m) (T : ℝ) (W : ℝ → Modal.State (Fin 2)) :
    Two m (trajectory hm T W) := by
  intro t n h₁ h₂
  have hn : n ∉ Set.range (slots hm) := by
    rintro ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · change 5 * m - 1 + 1 ≠ 5 * m at h₁
      omega
    · change 18 * m - 1 + 1 ≠ 18 * m at h₂
      omega
  exact ⟨embed_fst_zero _ _ hn, embed_snd_zero _ _ hn⟩

theorem rescale_sub (z w : Modal.State (Fin 2)) : rescale (z - w) = rescale z - rescale w := by
  ext i <;> simp only [rescale, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_div]

theorem gap_rescale (e : Fin 2 ↪ ℕ) (z w : Modal.State (Fin 2)) :
    gap (embed e (rescale z)) (embed e (rescale w)) = Real.sqrt (scaledSquare (z - w)) := by
  rw [gap, ← embed_sub, ← rescale_sub, sq, embed_fst_norm_sq, embed_snd_norm_sq]
  rfl

theorem gap_trajectory (hm : 0 < m) (T t : ℝ) (W P : ℝ → Modal.State (Fin 2)) :
    gap (trajectory hm T W t) (trajectory hm T P t) =
      Real.sqrt (scaledSquare (W (tau m T t) - P (tau m T t))) :=
  gap_rescale (slots hm) _ _

theorem past {C c : ℝ} (hm : 0 < m)
    (h : ∀ r : ℝ, r ≤ 0 → ‖W r - P r‖ ≤ C * Real.exp (c * r))
    {t : ℝ} (ht : t ≤ T) :
    gap (trajectory hm T W t) (trajectory hm T P t) ≤
      (3000 * C) * Real.exp (-(5 * c / Real.sqrt (1 / 2000)) * (m : ℝ) * (T - t)) := by
  have hr : tau m T t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)) (Real.sqrt_nonneg _)
  have he : c * tau m T t = -(5 * c / Real.sqrt (1 / 2000)) * (m : ℝ) * (T - t) := by
    unfold tau
    ring
  rw [gap_trajectory, ← he, mul_assoc]
  exact (scaled_le_norm _).trans (mul_le_mul_of_nonneg_left (h _ hr) (by norm_num))

theorem future {δ : ℝ} (hm : 0 < m) (h : ∀ r : ℝ, 0 ≤ r → δ ≤ ‖W r - P r‖)
    {t : ℝ} (ht : T ≤ t) :
    δ ≤ gap (trajectory hm T W t) (trajectory hm T P t) := by
  have hr : 0 ≤ tau m T t :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht)) (Real.sqrt_nonneg _)
  rw [gap_trajectory]
  exact (h _ hr).trans (norm_le_scaled _)

end Kirchhoff.Second.Scale
