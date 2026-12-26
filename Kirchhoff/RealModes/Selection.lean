module

public import Kirchhoff.RealModes.Grid

@[expose] public section

/-!
# Selecting distinct modes from a uniformly covered frequency ray

In the normalized clock the target points are the midpoints of half-unit
intervals covering `[1,∞)`. A physical error of at most `C` costs at most
one eighth in this clock. Thus the chosen frequencies are strictly increasing
even if the original spectral family contains repeated eigenvalues.
-/

noncomputable section

namespace Kirchhoff.Grid

/-- Select a single countable subsystem before choosing any cascade truncation.
The actual frequencies on this subsystem are `q` times the grid frequencies. -/
theorem select {ι : Type*} (ν : ι → ℝ) {C r₀ : ℝ}
    (hC : 0 < C) (hr : 0 < r₀)
    (cover : ∀ r : ℝ, r₀ ≤ r → ∃ i, |ν i - r| ≤ C) :
    ∃ (G : Grid) (q : ℝ) (e : ℕ ↪ ι),
      0 < q ∧ (∀ n, ν (e n) = q * G.ν n) ∧ Function.Injective G.ν := by
  let q := 8 * C + r₀
  have hq : 0 < q := by unfold q; positivity
  have hCq : C ≤ q / 8 := by unfold q; linarith
  let mid (n : ℕ) : ℝ := 5/4 + (n : ℝ)/2
  have large (n : ℕ) : r₀ ≤ q * mid n := by
    have h : r₀ ≤ q := by unfold q; linarith
    exact h.trans (le_mul_of_one_le_right hq.le (by unfold mid; linarith [Nat.cast_nonneg (α := ℝ) n]))
  choose f hf using fun n => cover _ (large n)
  let v (n : ℕ) := ν (f n) / q
  have close (n : ℕ) : mid n - 1/8 ≤ v n ∧ v n ≤ mid n + 1/8 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hf n)
    unfold v
    rw [le_div_iff₀ hq, div_le_iff₀ hq]
    constructor <;> linarith
  have inc : StrictMono v := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h := (close n).2
    have h' := (close (n+1)).1
    simp only [mid, Nat.cast_add, Nat.cast_one] at h h'
    linarith
  have inj : Function.Injective f := by
    intro m n h
    apply inc.injective
    simp only [v, h]
  let G : Grid := {
    ν := v
    lower := by
      intro n
      have h := (close n).1
      unfold mid at h
      unfold freq
      linarith
    upper := by
      intro n
      have h := (close n).2
      unfold mid at h
      unfold freq
      linarith [Nat.cast_nonneg (α := ℝ) n]
    pick := fun r => ⌊2 * (r - 1)⌋₊
    near := by
      intro r hr'
      have hl := Nat.floor_le (show 0 ≤ 2 * (r - 1) by linarith)
      have hu := Nat.lt_floor_add_one (2 * (r - 1))
      obtain ⟨ha, hb⟩ := close ⌊2 * (r - 1)⌋₊
      unfold mid at ha hb
      rw [abs_le]
      constructor <;> linarith }
  refine ⟨G, q, ⟨f, inj⟩, hq, ?_, inc.injective⟩
  intro n
  exact (mul_div_cancel₀ (ν (f n)) hq.ne').symm

end Kirchhoff.Grid
