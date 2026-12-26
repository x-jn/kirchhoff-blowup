module

public import Kirchhoff.Second.Embed

@[expose] public section

/-!
# Finite-spectrum solutions on the entire time axis

The coefficient in each projected equation is the full squared norm.
It coincides with a finite sum once the cutoff contains the support of
the trajectory. This permits direct comparison by finite-dimensional
uniqueness on the whole time axis.
-/

noncomputable section
namespace Kirchhoff.Second
open Set
open scoped ContDiff

/-- Restriction to physical frequencies one through `N`. -/
def firstModes (N : ℕ) (z : X) : Modal.State (Fin N) :=
  (fun i => z.1 i.val, fun i => z.2 i.val)

theorem embed_firstModes {N : ℕ} {z : X}
    (hf : ∀ n ≥ N, z.1 n = 0 ∧ z.2 n = 0) :
    embed Fin.valEmbedding (firstModes N z) = z := by
  have ho {n} (hn : ¬ n < N) : n ∉ range (Fin.valEmbedding (n := N)) := by
    rintro ⟨i, rfl⟩
    exact hn i.isLt
  apply Prod.ext
  · apply lp.ext
    funext n
    by_cases hn : n < N
    · exact embed_fst Fin.valEmbedding (firstModes N z) ⟨n, hn⟩
    · exact (embed_fst_zero _ _ (ho hn)).trans (hf n (le_of_not_gt hn)).1.symm
  · apply lp.ext
    funext n
    by_cases hn : n < N
    · exact embed_snd Fin.valEmbedding (firstModes N z) ⟨n, hn⟩
    · exact (embed_snd_zero _ _ (ho hn)).trans (hf n (le_of_not_gt hn)).2.symm

private theorem firstModes_coeff {N : ℕ} {z : X}
    (hf : ∀ n ≥ N, z.1 n = 0 ∧ z.2 n = 0) :
    Modal.coeff 1 (firstModes N z) = 1 + ‖z.1‖ ^ 2 := by
  rw [Modal.coeff, ← embed_fst_norm_sq Fin.valEmbedding, embed_firstModes hf]

variable {Z Y : ℝ → X} {N : ℕ}

theorem Global.firstModes_deriv (h : Global Z)
    (hf : ∀ t, ∀ n ≥ N, (Z t).1 n = 0 ∧ (Z t).2 n = 0) (t : ℝ) :
    HasDerivAt (firstModes N ∘ Z)
      (Modal.field 1 (freq ∘ Fin.val) (firstModes N (Z t))) t := by
  apply Modal.hasDerivAt_field_iff.mpr
  constructor
  · intro i
    exact hasDerivWithinAt_univ.mp (h.ode t (mem_univ t) i.val).1
  · intro i
    simp only [Function.comp_apply, firstModes_coeff (hf t)]
    exact hasDerivWithinAt_univ.mp (h.ode t (mem_univ t) i.val).2

theorem Global.firstModes_eq_flow (h : Global Z)
    (hf : ∀ t, ∀ n ≥ N, (Z t).1 n = 0 ∧ (Z t).2 n = 0) :
    firstModes N ∘ Z = Modal.flow 1 (freq ∘ Fin.val) (firstModes N (Z 0)) :=
  Modal.flow_unique rfl (h.firstModes_deriv hf)

/-- A single common phase point at any time identifies both trajectories. -/
theorem Global.unique_at (hY : Global Y) (hZ : Global Z) {s : ℝ} (hs : Y s = Z s) :
    Y = Z := by
  obtain ⟨M, hM⟩ := hY.fin
  obtain ⟨N, hN⟩ := hZ.fin
  let K := max M N
  have hy (t : ℝ) (n : ℕ) (hn : K ≤ n) := hM t n (le_trans (le_max_left M N) hn)
  have hz (t : ℝ) (n : ℕ) (hn : K ≤ n) := hN t n (le_trans (le_max_right M N) hn)
  have he : EqOn (firstModes K ∘ Y) (firstModes K ∘ Z) univ :=
    Modal.eqOn_of_locallyLipschitz
      (Modal.contDiff_field 1 (freq ∘ Fin.val) 1).locallyLipschitz ordConnected_univ
      (fun t _ => hY.firstModes_deriv hy t) (fun t _ => hZ.firstModes_deriv hz t)
      (mem_univ s) (congrArg (firstModes K) hs)
  funext t
  have hi : firstModes K (Y t) = firstModes K (Z t) := he (mem_univ t)
  exact (embed_firstModes (hy t)).symm.trans
    ((congrArg (embed Fin.valEmbedding) hi).trans (embed_firstModes (hz t)))

theorem Global.unique (hY : Global Y) (hZ : Global Z) (h0 : Y 0 = Z 0) : Y = Z :=
  hY.unique_at hZ h0

/-- An absent mode stays absent, and no active modal pair can reach the origin. -/
theorem Global.mode_zero_iff (h : Global Z) (n : ℕ) (t : ℝ) :
    (Z t).1 n = 0 ∧ (Z t).2 n = 0 ↔ (Z 0).1 n = 0 ∧ (Z 0).2 n = 0 := by
  obtain ⟨M, hM⟩ := h.fin
  by_cases hn : n < M
  · have hp := Modal.flow_pair_zero_iff 1 (freq ∘ Fin.val) (firstModes M (Z 0)) ⟨n, hn⟩ t
    rw [← h.firstModes_eq_flow hM] at hp
    exact hp
  · exact iff_of_true (hM t n (le_of_not_gt hn)) (hM 0 n (le_of_not_gt hn))

/-- The smoothness is with values in the energy space itself. -/
theorem Global.contDiff (h : Global Z) : ContDiff ℝ ∞ Z := by
  obtain ⟨M, hM⟩ := h.fin
  have he : embed Fin.valEmbedding ∘ (firstModes M ∘ Z) = Z :=
    funext fun t => embed_firstModes (hM t)
  rw [← he]
  exact smooth_embed Fin.valEmbedding (h.firstModes_deriv hM)

/-- Every finite datum has a global trajectory, including the empty spectrum. -/
theorem FiniteData.exists_global {z : X} (hz : FiniteData z) :
    ∃ Z : ℝ → X, Global Z ∧ Z 0 = z := by
  obtain ⟨N, hN⟩ := hz
  refine ⟨_, global_flow Fin.valEmbedding (firstModes N z), ?_⟩
  rw [Function.comp_apply, Modal.flow_zero, embed_firstModes hN]

theorem FiniteData.existsUnique_global {z : X} (hz : FiniteData z) :
    ∃! Z : ℝ → X, Global Z ∧ Z 0 = z := by
  obtain ⟨Z, hZ, h₀⟩ := hz.exists_global
  exact ⟨Z, ⟨hZ, h₀⟩, fun _ h => h.1.unique hZ (h.2.trans h₀.symm)⟩

end Kirchhoff.Second
