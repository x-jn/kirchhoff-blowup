module

public import Kirchhoff.Certificate.Certified
public import Kirchhoff.Certificate.FlightSeparation

@[expose] public section

/-!
# A two-mode transition with disjoint periodic endpoints

Both tails are measured in physical time. The two limiting phase shifts
need not coincide. We absorb each one in the initial point of its own
periodic orbit, leaving the transition point fixed.
-/

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Kirchhoff.Second

open Certificate Certificate.Symbolic Itinerary

/-- The time normalization used by the two-mode certificate. -/
abbrev spliceFlow : Modal.State (Fin 2) → ℝ → Modal.State (Fin 2) :=
  Modal.flow (1 / 2000) Physical.frequencies

private theorem shifted_flow (z : Physical.Point) (d t : ℝ) :
    spliceFlow (Physical.path z d) t = Physical.path z (t + d) := by
  rw [add_comm t d]
  exact (Modal.flow_add _ _ _ _ _).symm

private theorem shifted_period {z : Physical.Point} {T : ℝ}
    (hp : Function.Periodic (Physical.path z) T) (d : ℝ) :
    Function.Periodic (spliceFlow (Physical.path z d)) T := by
  intro t
  rw [shifted_flow, shifted_flow, add_right_comm t T d, hp]

private theorem constant_periodic (i : Word) {a : ℤ → Plane}
    (ha : SectionOrbit Physical.returnMap (labels (fun _ => i)) a) :
    ∃ T : ℝ, 0 < T ∧ Function.Periodic (Physical.path (a 0)) T := by
  have ht := Planar.nominal allRows.raw_bounds
  exact (FlightTails.periodic_iff_word (h := Physical.frequencies) zero_lt_one ht ha).mpr
    ⟨1, one_pos, fun _ => rfl⟩

/-- Even an arbitrary time shift and a reflection of either mode cannot
identify a constant A code with a constant B code. -/
theorem splice_disjoint {a b : ℤ → Plane}
    (ha : SectionOrbit Physical.returnMap (labels (fun _ => Word.a)) a)
    (hb : SectionOrbit Physical.returnMap (labels (fun _ => Word.b)) b)
    (s t : ℝ) {e : Fin 2 → ℝ} (he : ∀ i, e i ^ 2 = 1) :
    Physical.path (a 0) s ≠ Modal.reflectPairs e (Physical.path (b 0) t) := by
  intro h
  obtain ⟨_, _, hcode⟩ := FlightTails.word_shift (h := Physical.frequencies)
    (t := s) (s := t) zero_lt_one ha hb he h
  exact Word.noConfusion (hcode 0)

/-- Physical splice from the all-A orbit to the all-B orbit. Each
initial point lies on the same exact energy surface. The two endpoint
orbits are disjoint at every pair of real times. -/
theorem certified_tracks :
    ∃ u p q : Modal.State (Fin 2), ∃ A B C c : ℝ,
      0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧
      Modal.energy (1 / 2000) u = 1001 / 2000 ∧
      Modal.energy (1 / 2000) p = 1001 / 2000 ∧
      Modal.energy (1 / 2000) q = 1001 / 2000 ∧
      Function.Periodic (spliceFlow p) A ∧ Function.Periodic (spliceFlow q) B ∧
      (∀ s t, spliceFlow p s ≠ spliceFlow q t) ∧
      (∀ t : ℝ, t ≤ 0 → ‖spliceFlow u t - spliceFlow p t‖ ≤ C * Real.exp (c * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖spliceFlow u t - spliceFlow q t‖ ≤ C * Real.exp (-c * t)) ∧
      Tendsto (fun t => dist (spliceFlow u t) (spliceFlow q t)) atTop (𝓝 0) := by
  let σ : ℤ → Word := fun _ => .a
  let τ : ℤ → Word := fun _ => .b
  obtain ⟨a, ha, _⟩ := certified_section σ
  obtain ⟨b, hb, _⟩ := certified_section τ
  obtain ⟨z, hz, _⟩ := path_orbit allRows.raw_bounds (path_splice σ τ)
  obtain ⟨A, hA, hperiodA⟩ := constant_periodic .a ha
  obtain ⟨B, hB, hperiodB⟩ := constant_periodic .b hb
  obtain ⟨d, e, K, c, hK, hc, _, _, hl, hr⟩ :=
    FlightTails.asymptotic_splice (h := Physical.frequencies) zero_lt_one
      (Planar.nominal allRows.raw_bounds) ha hb hz
  refine ⟨Physical.initial (z 0), Physical.path (a 0) d, Physical.path (b 0) e,
    A, B, K+1, c, hA, hB, by positivity, hc, (hz.inBox 0).phase_energy,
    Physical.energy_path (ha.inBox 0) d, Physical.energy_path (hb.inBox 0) e,
    shifted_period hperiodA d, shifted_period hperiodB e, ?_, ?_, ?_, ?_⟩
  · intro s t
    rw [shifted_flow, shifted_flow]
    intro h
    apply splice_disjoint ha hb (s+d) (t+e) (e := 1) (by simp)
    rw [h]
    ext i <;> simp [Modal.reflectPairs]
  · intro t ht
    have h := hl (-t) (neg_nonneg.mpr ht)
    change dist (Physical.path (z 0) (- -t)) (Physical.path (a 0) (- -t + d)) ≤
      K * Real.exp (-c * -t) at h
    rw [neg_neg, neg_mul_neg] at h
    rw [shifted_flow, ← dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.exp_pos _).le)
  · intro t ht
    rw [shifted_flow, ← dist_eq_norm]
    exact (hr t ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.exp_pos _).le)
  · have h := hr.tendsto hc
    apply h.congr'
    exact Eventually.of_forall fun t => congrArg (fun y => dist (Physical.path (z 0) t) y)
      (shifted_flow (b 0) e t).symm

end Kirchhoff.Second
