module

public import Kirchhoff.Second.SplicePaths
public import Kirchhoff.Second.Separate

@[expose] public section

/-!
# Permanent separation for the normalized two-mode system

A meeting of the transition orbit with the all-A orbit would persist
under the common autonomous flow. Its forward tail instead approaches
the disjoint all-B orbit. Compactness separates the remaining finite
part of the transition from the entire all-A orbit.
-/

noncomputable section

open scoped ContDiff

namespace Kirchhoff.Second

/-- The forward estimate holds against every phase of the periodic orbit. -/
theorem certified_splice_states :
    ∃ u p : Modal.State (Fin 2), ∃ C c δ : ℝ,
      0 < C ∧ 0 < c ∧ 0 < δ ∧
      Modal.energy (1 / 2000) u = 1001 / 2000 ∧
      Modal.energy (1 / 2000) p = 1001 / 2000 ∧
      (∃ A > 0, Function.Periodic (spliceFlow p) A) ∧
      (∀ t : ℝ, t ≤ 0 → ‖spliceFlow u t - spliceFlow p t‖ ≤ C * Real.exp (c * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, δ ≤ ‖spliceFlow u t - spliceFlow p s‖) := by
  obtain ⟨u,p,q,A,B,C,c,hA,hB,hC,hc,hu,hp,_,hP,hQ,hne,hpast,_,hlimit⟩ :=
    certified_tracks
  have hcont (v : Modal.State (Fin 2)) : Continuous (spliceFlow v) :=
    (Modal.contDiff_flow _ _ _).continuous
  have huniq (s t : ℝ) (h : spliceFlow u s = spliceFlow p t) (r : ℝ) :
      spliceFlow u (s+r) = spliceFlow p (t+r) := by
    unfold spliceFlow at h ⊢
    rw [Modal.flow_add, Modal.flow_add, h]
  obtain ⟨δ, hδ, hsep⟩ := future_separation (hcont u) (hcont p) (hcont q)
    hA hP hB hQ hne huniq hlimit
  refine ⟨u, p, C, c, δ, hC, hc, hδ, hu, hp, ⟨A, hA, hP⟩, hpast, ?_⟩
  exact fun t ht s => by rw [← dist_eq_norm]; exact hsep t ht s

/-- Global normalized two-mode solutions whose histories are exponentially
close and whose future states remain a fixed distance apart. -/
theorem certified_splice :
    ∃ W P : ℝ → Modal.State (Fin 2), ∃ C c δ : ℝ,
      0 < C ∧ 0 < c ∧ 0 < δ ∧
      (∀ t, HasDerivAt W (Modal.field (1 / 2000) ![1, 18 / 5] (W t)) t) ∧
      (∀ t, HasDerivAt P (Modal.field (1 / 2000) ![1, 18 / 5] (P t)) t) ∧
      (∀ t, Modal.energy (1 / 2000) (W t) = 1001 / 2000) ∧
      (∀ t, Modal.energy (1 / 2000) (P t) = 1001 / 2000) ∧
      (∀ t : ℝ, t ≤ 0 → ‖W t - P t‖ ≤ C * Real.exp (c * t)) ∧
      (∀ t : ℝ, 0 ≤ t → δ ≤ ‖W t - P t‖) := by
  obtain ⟨u,p,C,c,δ,hC,hc,hδ,hu,hp,_,hpast,hsep⟩ := certified_splice_states
  exact ⟨spliceFlow u, spliceFlow p, C, c, δ, hC, hc, hδ,
    Modal.hasDerivAt_flow _ _ _, Modal.hasDerivAt_flow _ _ _,
    fun t => (Modal.energy_flow _ _ _ t).trans hu,
    fun t => (Modal.energy_flow _ _ _ t).trans hp, hpast, fun t ht => hsep t ht t⟩

end Kirchhoff.Second
