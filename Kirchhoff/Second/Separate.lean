module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Permanent separation from a periodic orbit

The distance of the two disjoint periodic orbits is bounded below.
Tracking the second orbit gives the same conclusion, with half the
lower bound, for all sufficiently late times. A meeting with the first
orbit at any earlier time would persist under the common evolution,
contradicting that bound. Compactness handles the remaining interval.
-/

open Set Filter
open scoped Topology

namespace Kirchhoff.Second

variable {E : Type*} [MetricSpace E]

theorem compact_periodic_range {P : ℝ → E} {a : ℝ}
    (hP : Continuous P) (ha : 0 < a) (hPa : Function.Periodic P a) :
    IsCompact (range P) := by
  rw [← hPa.image_Icc ha 0]
  exact isCompact_Icc.image hP

theorem compact_separation {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hne : ∀ x ∈ K, ∀ y ∈ L, x ≠ y) :
    ∃ d > 0, ∀ x ∈ K, ∀ y ∈ L, d ≤ dist x y := by
  have hc : Continuous (fun z : E × E => dist z.1 z.2) := continuous_fst.dist continuous_snd
  obtain ⟨d, hd, h⟩ := (hK.prod hL).exists_forall_le' hc.continuousOn
    (fun z hz => dist_pos.mpr (hne z.1 hz.1 z.2 hz.2))
  exact ⟨d, hd, fun x hx y hy => h (x, y) ⟨hx, hy⟩⟩

/-- Uniqueness of the common evolution and forward tracking separate the
entire nonnegative half-orbit from every phase of the first orbit. -/
theorem future_separation {W P Q : ℝ → E} {a b : ℝ}
    (hW : Continuous W) (hP : Continuous P) (hQ : Continuous Q)
    (ha : 0 < a) (hPa : Function.Periodic P a)
    (hb : 0 < b) (hQb : Function.Periodic Q b)
    (hpq : ∀ s t, P s ≠ Q t)
    (hu : ∀ s t, W s = P t → ∀ r, W (s+r) = P (t+r))
    (hd : Tendsto (fun t => dist (W t) (Q t)) atTop (𝓝 0)) :
    ∃ d > 0, ∀ t : ℝ, 0 ≤ t → ∀ s, d ≤ dist (W t) (P s) := by
  have hK := compact_periodic_range hP ha hPa
  have hL := compact_periodic_range hQ hb hQb
  obtain ⟨c, hc, hsep⟩ := compact_separation hK hL (by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact hpq s t)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds (half_pos hc)))
  have hlate (t : ℝ) (ht : T ≤ t) (s : ℝ) : c / 2 ≤ dist (W t) (P s) := by
    by_contra! h
    have hlt : dist (P s) (Q t) < c := calc
      _ ≤ dist (P s) (W t) + dist (W t) (Q t) := dist_triangle _ _ _
      _ < c / 2 + c / 2 := add_lt_add (by rwa [dist_comm]) (hT t ht)
      _ = c := add_halves _
    exact hlt.not_ge (hsep _ (mem_range_self s) _ (mem_range_self t))
  have hne (t s : ℝ) : W t ≠ P s := by
    intro h
    have he := hu t s h (T - t)
    rw [add_sub_cancel] at he
    have hpos := (half_pos hc).trans_le (hlate T le_rfl (s + (T - t)))
    exact (dist_pos.mp hpos) he
  obtain ⟨u, hu', hearly⟩ :=
    compact_separation ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hW) hK (by
      rintro _ ⟨t, _, rfl⟩ _ ⟨s, rfl⟩
      exact hne t s)
  refine ⟨min u (c / 2), lt_min hu' (half_pos hc), fun t ht s => ?_⟩
  rcases le_total t T with h | h
  · exact (min_le_left ..).trans (hearly _ (mem_image_of_mem W ⟨ht, h⟩) _ (mem_range_self s))
  · exact (min_le_right ..).trans (hlate t h s)

end Kirchhoff.Second
