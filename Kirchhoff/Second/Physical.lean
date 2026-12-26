module

public import Kirchhoff.Second.PhysicalWeak
public import Kirchhoff.PDE.Reconstruction

@[expose] public section

/-! # Classical solutions from finite trajectories

Conservation bounds all Fourier coordinates on the entire real line.
Finite support gives simultaneous summable bounds for each polynomial
weight. Translation in time then permits reconstruction on any strip.
-/

noncomputable section
namespace Kirchhoff.Second

open Set
open scoped ContDiff Topology

variable {Z : ℝ → X}

private theorem rapid_of_finite {Y : ℝ → EnergySeq} {N : ℕ} {E : ℝ}
    (hf : ∀ t : ℝ, ∀ n ≥ N, Y t n = 0) (hb : ∀ t, ‖Y t‖ ^ 2 ≤ E) (a T : ℝ) :
    RapidOn T (fun t n => Y (a + t) n) := by
  intro _ _ k
  refine ⟨fun n => if n < N then freq n ^ k * Real.sqrt E else 0,
    summable_of_ne_finset_zero (s := Finset.range N) ?_, ?_⟩
  · intro n hn
    exact ite_eq_right (mt Finset.mem_range.mpr hn)
  · intro t _ n
    dsimp only
    split_ifs with hn
    · apply mul_le_mul_of_nonneg_left _ (pow_nonneg (freq_pos n).le _)
      rw [← Real.norm_eq_abs]
      apply le_trans (lp.norm_apply_le_norm (by norm_num) (Y (a+t)) n)
      exact (Real.sqrt_sq (norm_nonneg (Y (a+t)))).symm.le.trans (Real.sqrt_le_sqrt (hb _))
    · rw [hf (a+t) n (le_of_not_gt hn), abs_zero, mul_zero]

private theorem translate_deriv {f : ℝ → ℝ} {d a t : ℝ}
    (h : HasDerivWithinAt f d univ (a + t)) :
    HasDerivWithinAt (fun s => f (a + s)) d (Ici 0) t := by
  have h' := (hasDerivWithinAt_univ.mp h).comp t ((hasDerivAt_id' t).const_add a)
  rw [mul_one] at h'
  exact h'.hasDerivWithinAt

/-- Restricting a translated trajectory to a finite strip retains all
moment and derivative estimates of the reconstruction theorem. -/
theorem Global.modal (h : Global Z) (a T : ℝ) :
    ModalSolution 1 T (fun t n => (Z (a + t)).1 n) (fun t n => (Z (a + t)).2 n) := by
  obtain ⟨N, hN⟩ := h.fin
  constructor
  · apply rapid_of_finite (Y := fun s => (Z s).1) (N := N) (E := energy (Z 0))
    · exact fun s n hn => (hN s n hn).1
    · intro s
      rw [← h.conserved s, energy]
      exact le_trans (le_add_of_nonneg_left (sq_nonneg _))
        (le_add_of_nonneg_right (by positivity))
  · apply rapid_of_finite (Y := fun s => (Z s).2) (N := N) (E := energy (Z 0))
    · exact fun s n hn => (hN s n hn).2
    · intro s
      rw [← h.conserved s, energy]
      exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
        (le_add_of_nonneg_right (by positivity))
  · intro t _ n
    exact translate_deriv (h.ode (a+t) (mem_univ _) n).1
  · intro t _ n
    rw [modalStrain, ← EnergySeq.norm_sq]
    exact translate_deriv (h.ode (a+t) (mem_univ _) n).2

/-- A global finite trajectory is an exact physical solution on every
translated forward strip, with its original energy and coordinates. -/
theorem Global.physical (h : Global Z) : Physical Z := by
  intro a T hT
  have H := h.modal a T
  refine ⟨?_, ?_⟩
  · have hs := H.smoothSolution hT
    unfold reconstruct at hs
    dsimp only at hs
    rw [add_zero] at hs
    exact hs
  · intro t ht
    refine ⟨?_, fun n => ⟨H.coeff_x ht n, H.coeff_v ht n⟩⟩
    exact (H.doubledEnergy_eq_modal ht).trans (by
      rw [modalEnergy, one_mul, energy, EnergySeq.norm_sq, EnergySeq.norm_sq]
      rfl)

end Kirchhoff.Second
