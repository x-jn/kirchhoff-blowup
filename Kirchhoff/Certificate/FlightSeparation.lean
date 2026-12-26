module

public import Kirchhoff.Certificate.FlightTails

@[expose] public section

/-!
# Recognition of physical flights at arbitrary positive frequencies

A phase shift and constant modal signs can carry one solution into another
only if every registered hit agrees after one integer shift. Absolute high
positions therefore distinguish the complete orbits even without fixing a
phase, and the same test works on signed lifts.
-/

noncomputable section

open Set

namespace Kirchhoff.Certificate.FlightTails

open Kirchhoff.Itinerary (Node Word labels)
open Symbolic Nearby
open BilateralFlight (orientation orientation_sq)

variable {l q : ℤ → Node} {a b : ℤ → Point} {h : Freq}
  {t s : ℝ} {e : Fin 2 → ℝ}

/-- Both infinite sequences of hits exhaust physical time. -/
theorem containing (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a) (t : ℝ) :
    ∃! n : ℤ, clock h a n ≤ t ∧ t < clock h a (n + 1) := by
  obtain ⟨m, M, hm, _, hw⟩ := time_window (H := {h}) isCompact_singleton (by simpa using hh)
  have hwin (n : ℤ) := hw h (mem_singleton _) _ (mem_boxes ha n)
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| / m)
  have hn := (div_lt_iff₀ hm).mp hN
  have ht : t < clock h a N :=
    (le_abs_self t).trans_lt (hn.trans_le (boundary_bounds hwin true N).1)
  have ht' : clock h a (-(N : ℤ)) ≤ t := by
    have hu : -t < -clock h a (-(N : ℤ)) :=
      (neg_le_abs t).trans_lt (hn.trans_le (boundary_bounds hwin false N).1)
    linarith only [hu]
  have hmono := clock_strictMono hh ha
  have hb : ∃ b, ∀ n, clock h a n ≤ t → n ≤ b :=
    ⟨N, fun _ hend => (hmono.lt_iff_lt.mp (hend.trans_lt ht)).le⟩
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n => clock h a n ≤ t) hb ⟨_, ht'⟩
  refine ⟨n, ⟨hn, lt_of_not_ge fun hn' => ?_⟩, ?_⟩
  · have := hmax (n+1) hn'
    omega
  · rintro j ⟨hj,hj'⟩
    have := hmax j hj
    have := hmono.lt_iff_lt.mp (hn.trans_lt hj')
    omega

theorem hit (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a) (n : ℤ) :
    (path h (a 0) (clock h a n)).2 0 = 0 := by
  rw [lift_hit hh ha]
  change orientation l n 0 * 0 = 0
  exact mul_zero _

theorem abs_at_hit (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a) (n : ℤ) :
    |(path h (a 0) (clock h a n)).1 1| = |(a n).1| := by
  have hsg : |orientation l n 1| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, orientation_sq, Real.sqrt_one]
  rw [lift_hit hh ha]
  change |orientation l n 1 * (a n).1| = _
  rw [abs_mul, hsg, one_mul]

/-- There are no unrecorded low-velocity zeros. -/
theorem all_hits (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a) (t : ℝ) :
    (path h (a 0) t).2 0 = 0 ↔ ∃! n : ℤ, clock h a n = t := by
  constructor
  · intro hp
    obtain ⟨n, ⟨h₀, h₁⟩, _⟩ := containing hh ha t
    have h : clock h a n = t := by
      by_contra hne
      have ht : t - clock h a n ∈ Ioo 0 (time h (a n)) := by
        rw [clock_succ] at h₁
        exact ⟨sub_pos.mpr (h₀.lt_of_ne hne), by linarith⟩
      have hneg := (time_spec hh (ha.inBox n)).2.2.2 _ ht
      have hsign : orientation l n 0 ≠ 0 := by
        intro hz
        have := orientation_sq l n 0
        rw [hz] at this
        norm_num at this
      rw [lift_path hh ha n] at hp
      exact mul_ne_zero hsign hneg.ne hp
    exact ⟨n, h, fun m hm => (clock_strictMono hh ha).injective (hm.trans h.symm)⟩
  · rintro ⟨n, rfl, _⟩
    exact hit hh ha n


private theorem step_le {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ n, ∃ m, g m = f n) {n : ℤ} (he : f n = g n) :
    g (n + 1) ≤ f (n + 1) ∧ f (n - 1) ≤ g (n - 1) := by
  obtain ⟨j, hj⟩ := h (n + 1)
  obtain ⟨k, hk⟩ := h (n - 1)
  have hn : g n < g j := by rw [hj, ← he]; exact hf (by omega)
  have hp : g k < g n := by rw [hk, ← he]; exact hf (by omega)
  have hj' := hg.lt_iff_lt.mp hn
  have hk' := hg.lt_iff_lt.mp hp
  rw [← hj, ← hk]
  exact ⟨hg.monotone (by omega), hg.monotone (by omega)⟩


private theorem indexed_eq {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ n, ∃ m, g m = f n) (hgf : ∀ n, ∃ m, f m = g n) (h0 : f 0 = g 0) :
    f = g := by
  funext n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ j ih =>
    exact le_antisymm (step_le hg hf hgf ih.symm).1 (step_le hf hg hfg ih).1
  | pred j ih =>
    exact le_antisymm (step_le hf hg hfg ih).2 (step_le hg hf hgf ih.symm).2

/-- If the sets of zeros differ by a translation, their increasing enumerations
differ by exactly one integer shift. -/
theorem shift_of_hits (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a)
    (hb : SectionOrbit (returnMap h) q b) {d : ℝ}
    (hz : ∀ u, (path h (a 0) u).2 0 = 0 ↔ (path h (b 0) (u + d)).2 0 = 0) :
    ∃ k : ℤ, clock h b k = d ∧ ∀ n, clock h b (n+k) = clock h a n + d := by
  obtain ⟨k,hk,_⟩ := (all_hits hh hb _).mp ((hz _).mp (hit hh ha 0))
  rw [clock_zero, zero_add] at hk
  refine ⟨k,hk,?_⟩
  let f (n : ℤ) := clock h a n + d
  let g (n : ℤ) := clock h b (n + k)
  have hf : StrictMono f := fun _ _ hlt => add_lt_add_left (clock_strictMono hh ha hlt) d
  have hg : StrictMono g := fun _ _ hlt => clock_strictMono hh hb (add_lt_add_left hlt k)
  have hfg (n : ℤ) : ∃ m, g m = f n := by
    obtain ⟨j,hj,_⟩ := (all_hits hh hb _).mp ((hz _).mp (hit hh ha n))
    exact ⟨j - k, by simpa only [g, f, sub_add_cancel] using hj⟩
  have hgf (n : ℤ) : ∃ m, f m = g n := by
    have hz' := hz (clock h b (n + k) - d)
    rw [sub_add_cancel] at hz'
    obtain ⟨j,hj,_⟩ := (all_hits hh ha _).mp (hz'.mpr (hit hh hb (n + k)))
    exact ⟨j, (eq_sub_iff_add_eq.mp hj)⟩
  have he := indexed_eq hf hg hfg hgf (by simp [f, g, hk])
  exact fun n => congrFun he.symm n

private theorem path_add (h : Freq) (z : Point) (t u : ℝ) :
    path h z (t+u) = Modal.flow (1 / 2000) h (path h z t) u :=
  Modal.flow_add _ _ _ _ _

theorem shift_of_equal (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a)
    (hb : SectionOrbit (returnMap h) q b) (he : ∀ j, e j ^ 2 = 1)
    (heq : path h (a 0) t = Modal.reflectPairs e (path h (b 0) s)) :
    ∃ k : ℤ, clock h b k = s-t ∧
      (∀ n, clock h b (n+k) = clock h a n + (s-t)) ∧
      ∀ n, |(a n).1| = |(b (n+k)).1| := by
  have hall (u : ℝ) :
      path h (a 0) u = Modal.reflectPairs e (path h (b 0) (u + (s-t))) := by
    calc
      _ = path h (a 0) (t+(u-t)) := by rw [add_sub_cancel]
      _ = _ := by rw [path_add, heq, Modal.flow_reflect he, ← path_add,
        show s + (u-t) = u + (s-t) by ring]
  have hz (u : ℝ) :
      (path h (a 0) u).2 0 = 0 ↔ (path h (b 0) (u + (s-t))).2 0 = 0 := by
    have hn : e 0 ≠ 0 := by intro h; simpa [h] using he 0
    rw [hall u]
    exact mul_eq_zero.trans (or_iff_right hn)
  obtain ⟨k,hk,hks⟩ := shift_of_hits hh ha hb hz
  refine ⟨k,hk,hks,fun n => ?_⟩
  have hs : |e 1| = 1 := by rw [← Real.sqrt_sq_eq_abs, he, Real.sqrt_one]
  rw [← abs_at_hit hh ha n, ← abs_at_hit hh hb (n+k), hks, hall]
  change |e 1 * _| = _
  rw [abs_mul, hs, one_mul]

/-- Distinct hit sequences up to all shifts and signs give genuinely disjoint
physical orbits. Neither a time shift nor a modal reflection can identify them. -/
theorem disjoint (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a)
    (hb : SectionOrbit (returnMap h) q b)
    (hd : ∀ k : ℤ, ¬ ∀ n : ℤ, |(a n).1| = |(b (n+k)).1|)
    (t s : ℝ) {e : Fin 2 → ℝ} (he : ∀ j, e j ^ 2 = 1) :
    path h (a 0) t ≠ Modal.reflectPairs e (path h (b 0) s) := by
  intro heq
  obtain ⟨k,_,_,habs⟩ := shift_of_equal hh ha hb he heq
  exact hd k habs

theorem shift_of_path (hq : Itinerary.Path q) (k : ℤ) :
    Itinerary.Path (fun n => q (n+k)) := by
  intro n
  change Itinerary.Follows (q (n+k)) (q (n+1+k))
  rw [show n+1+k = n+k+1 by omega]
  exact hq (n+k)

/-- Physical equality at arbitrary times forces agreement of the label codes
up to exactly the corresponding hit shift. -/
theorem label_shift (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a)
    (hb : SectionOrbit (returnMap h) q b) (hl : Itinerary.Path l) (hq : Itinerary.Path q)
    (he : ∀ j, e j ^ 2 = 1)
    (heq : path h (a 0) t = Modal.reflectPairs e (path h (b 0) s)) :
    ∃ k : ℤ, clock h b k = s-t ∧ ∀ n, l n = q (n+k) := by
  obtain ⟨k, hk, _, habs⟩ := shift_of_equal hh ha hb he heq
  have hlabels := Itinerary.path_eq_of_abs_positions hl (shift_of_path hq k)
    ha.inBox (hb.shift k).inBox habs
  exact ⟨k, hk, fun n => congrFun hlabels n⟩

theorem label_shift_iff (hh : 0 < h 0) (ht : Planar.Tested (returnMap h))
    (ha : SectionOrbit (returnMap h) l a) (hb : SectionOrbit (returnMap h) q b)
    (hl : Itinerary.Path l) (hq : Itinerary.Path q) :
    (∃ t s : ℝ, ∃ e : Fin 2 → ℝ, (∀ j, e j ^ 2 = 1) ∧
      path h (a 0) t = Modal.reflectPairs e (path h (b 0) s)) ↔
    ∃ k : ℤ, ∀ n, l n = q (n+k) := by
  constructor
  · rintro ⟨t,s,e,he,heq⟩
    obtain ⟨k,_,hk⟩ := label_shift hh ha hb hl hq he heq
    exact ⟨k,hk⟩
  · rintro ⟨k, hk⟩
    have hb' : SectionOrbit (returnMap h) l (fun n => b (n+k)) := by
      rw [show l = fun n => q (n+k) by exact funext hk]
      exact hb.shift k
    have ha' : a 0 = b k := by simpa using congrFun ((ht.unique hl).unique ha hb') 0
    refine ⟨0,clock h b k,orientation q k,orientation_sq q k,?_⟩
    have he : orientation q k * orientation q k = 1 := funext fun j => by
      rw [Pi.mul_apply, ← sq, orientation_sq, Pi.one_apply]
    rw [path_zero, lift_hit hh hb, ← Modal.reflect_mul, he, ha']
    ext j <;> simp [Modal.reflectPairs]

/-- A shift carrying one complete word code to another must be based at
a word boundary, even if the two codes have different run lengths. -/
theorem word_shift {σ τ : ℤ → Word} (hh : 0 < h 0)
    (ha : SectionOrbit (returnMap h) (labels σ) a)
    (hb : SectionOrbit (returnMap h) (labels τ) b) (he : ∀ j, e j ^ 2 = 1)
    (heq : path h (a 0) t = Modal.reflectPairs e (path h (b 0) s)) :
    ∃ j : ℤ, clock h b (Itinerary.start τ j) = s-t ∧ ∀ n, σ n = τ (n+j) := by
  obtain ⟨k, hk, hl⟩ := label_shift hh ha hb
    (Itinerary.path_labels _) (Itinerary.path_labels _) he heq
  have hstart := Itinerary.labels_start σ 0
  rw [Itinerary.start_zero, hl 0, zero_add] at hstart
  obtain ⟨j, ⟨hlo, hhi⟩, _⟩ := Itinerary.existsUnique_word τ k
  have hj : Itinerary.start τ j = k := by
    rw [Itinerary.labels_val hlo hhi] at hstart
    rw [Itinerary.start_succ] at hhi
    cases hf : τ j <;> simp [hf] at hstart hhi <;> omega
  refine ⟨j, by rwa [hj], fun n => ?_⟩
  have hm : ∀ m, (labels σ (Itinerary.start σ 0 + m)).val = 46 ↔
      (labels τ (Itinerary.start τ j + m)).val = 46 := by
    intro m
    rw [Itinerary.start_zero, zero_add, hl, hj, add_comm k m]
  simpa only [zero_add, add_comm j n] using Itinerary.words_eq_of_shifted_markers σ τ 0 j hm n

/-- Physical periodicity is equivalent to periodicity of the word sequence.
The physical period may include two signed periods. -/
theorem periodic_iff_word {σ : ℤ → Word} (hh : 0 < h 0) (ht : Planar.Tested (returnMap h))
    (ha : SectionOrbit (returnMap h) (labels σ) a) :
    (∃ T : ℝ, 0 < T ∧ Function.Periodic (path h (a 0)) T) ↔
    ∃ j : ℤ, 0 < j ∧ Function.Periodic σ j := by
  constructor
  · rintro ⟨T, hT, hp⟩
    have he : path h (a 0) 0 = Modal.reflectPairs 1 (path h (a 0) T) := by
      have hh := hp 0
      rw [zero_add] at hh
      rw [hh]
      ext k <;> simp [Modal.reflectPairs]
    obtain ⟨j, hj, hj'⟩ := word_shift hh ha ha (by simp) he
    rw [sub_zero] at hj
    refine ⟨j, ?_, fun n => (hj' n).symm⟩
    apply (Itinerary.start_strictMono σ).lt_iff_lt.mp
    rw [Itinerary.start_zero]
    exact (clock_strictMono hh ha).lt_iff_lt.mp (by rw [clock_zero, hj]; exact hT)
  · rintro ⟨j, hj, hp⟩
    have hk := Itinerary.start_strictMono σ hj
    rw [Itinerary.start_zero] at hk
    exact ⟨_, periodic hh ht (Itinerary.path_labels σ) ha hk (Itinerary.periodic_labels hp)⟩

end Kirchhoff.Certificate.FlightTails
