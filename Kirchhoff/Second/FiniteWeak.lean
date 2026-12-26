module

public import Kirchhoff.Second.Finite

@[expose] public section

/-!
# Weak solutions starting from finite spectra

The coefficient of a strongly continuous weak solution is continuous.
For that fixed coefficient every initially absent oscillator solves a
linear initial value problem with zero data. Once these modes have been
eliminated, the remaining system has the original nonlinear coefficient
and is finite-dimensional. No energy inequality is needed in either step.
-/

noncomputable section
namespace Kirchhoff.Second

open Set

variable {T : ℝ} {V Z : ℝ → X}

/-- The parameter is only continuous. Local Lipschitz bounds of the
joint field are uniform on the two compact graphs. -/
private theorem same_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → E} {c : ℝ → ℝ} {f g : ℝ → E}
    (hF : ContDiff ℝ 1 F) (hc : ContinuousOn c (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (F (c t, f t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (F (c t, g t)) (Icc 0 T) t)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 T) := by
  have cf := HasDerivWithinAt.continuousOn hf
  have cg := HasDerivWithinAt.continuousOn hg
  let S := (fun t => (c t, f t)) '' Icc 0 T ∪ (fun t => (c t, g t)) '' Icc 0 T
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn (hc.prodMk cf)).union
      (isCompact_Icc.image_of_continuousOn (hc.prodMk cg))
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hF.locallyLipschitz.locallyLipschitzOn
  have hlip (t : ℝ) : LipschitzOnWith K (fun z => F (c t, z)) {z | (c t, z) ∈ S} := by
    intro x hx y hy
    simpa [Prod.edist_eq] using hK (x := (c t, x)) hx (y := (c t, y)) hy
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t z => F (c t, z))
    (s := fun t => {z | (c t, z) ∈ S}) (fun t _ => hlip t) cf
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) cg
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h0

/-- The weak solution need not have finite support for this implication. -/
theorem Weak.mode_zero (hV : Weak T V) {n : ℕ}
    (h0 : (V 0).1 n = 0 ∧ (V 0).2 n = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (V t).1 n = 0 ∧ (V t).2 n = 0 := by
  let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p =>
    (freq n * p.2.2, -freq n * p.1 * p.2.1)
  let c := fun r : ℝ => 1 + ‖(V r).1‖ ^ 2
  let v := fun r : ℝ => ((V r).1 n, (V r).2 n)
  have hF : ContDiff ℝ 1 F := by unfold F; fun_prop
  have hc : ContinuousOn c (Icc 0 T) := continuousOn_const.add (hV.cont.fst.norm.pow 2)
  have hv (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt v (F (c s, v s)) (Icc 0 T) s :=
    (hV.ode s hs n).1.prodMk (hV.ode s hs n).2
  have hz (s : ℝ) (_ : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun _ => (0 : ℝ × ℝ)) (F (c s, 0)) (Icc 0 T) s := by
    rw [show F (c s, 0) = 0 by simp [F]]
    exact hasDerivWithinAt_const _ _ _
  have he := same_path hF hc hv hz (Prod.ext h0.1 h0.2) ht
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

private theorem weak_firstModes_deriv (hV : Weak T V) {N : ℕ}
    {t : ℝ} (ht : t ∈ Icc 0 T) (hf : ∀ n ≥ N, (V t).1 n = 0 ∧ (V t).2 n = 0) :
    HasDerivWithinAt (firstModes N ∘ V)
      (Modal.field 1 (freq ∘ Fin.val) (firstModes N (V t))) (Icc 0 T) t := by
  have hc : Modal.coeff 1 (firstModes N (V t)) = 1 + ‖(V t).1‖ ^ 2 := by
    rw [Modal.coeff, ← embed_fst_norm_sq Fin.valEmbedding, embed_firstModes hf]
  have hx : HasDerivWithinAt (fun s => (firstModes N (V s)).1)
      (fun i => freq i.val * (V t).2 i.val) (Icc 0 T) t :=
    hasDerivWithinAt_pi.mpr fun i => (hV.ode t ht i.val).1
  have hv : HasDerivWithinAt (fun s => (firstModes N (V s)).2)
      (fun i => -freq i.val * (1 + ‖(V t).1‖ ^ 2) * (V t).1 i.val) (Icc 0 T) t :=
    hasDerivWithinAt_pi.mpr fun i => (hV.ode t ht i.val).2
  rw [Modal.field, hc]
  exact hx.prodMk hv

/-- Finite initial data determine the weak solution on every compact
time interval, without imposing an energy inequality. -/
theorem Global.unique_weak (hZ : Global Z) (hV : Weak T V) (h0 : V 0 = Z 0) :
    ∀ t ∈ Icc 0 T, V t = Z t := by
  obtain ⟨N, hN⟩ := hZ.fin
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) (n : ℕ) (hn : n ≥ N) :
      (V t).1 n = 0 ∧ (V t).2 n = 0 :=
    hV.mode_zero (by rw [h0]; exact hN 0 n hn) ht
  let F : ℝ × Modal.State (Fin N) → Modal.State (Fin N) :=
    Modal.field 1 (freq ∘ Fin.val) ∘ Prod.snd
  have hF : ContDiff ℝ 1 F := (Modal.contDiff_field _ _ _).comp contDiff_snd
  have he : EqOn (firstModes N ∘ V) (firstModes N ∘ Z) (Icc 0 T) :=
    same_path hF (c := fun _ => 0) continuousOn_const
      (fun t ht => weak_firstModes_deriv hV ht (hf t ht))
      (fun t _ => (hZ.firstModes_deriv hN t).hasDerivWithinAt)
      (congrArg (firstModes N) h0)
  intro t ht
  exact (embed_firstModes (hf t ht)).symm.trans
    ((congrArg (embed Fin.valEmbedding) (he ht)).trans (embed_firstModes (hN t)))

/-- A weak trajectory from a finite datum is the restriction of a
global finite-spectrum trajectory. -/
theorem Weak.eq_global_of_finiteData (hV : Weak T V) (hf : FiniteData (V 0)) :
    ∃ Z, Global Z ∧ Z 0 = V 0 ∧ EqOn V Z (Icc 0 T) := by
  obtain ⟨Z, hZ, h0⟩ := hf.exists_global
  exact ⟨Z, hZ, h0, fun {_} ht => hZ.unique_weak hV h0.symm _ ht⟩

theorem Weak.conserved_of_finiteData (hV : Weak T V) (hf : FiniteData (V 0))
    {t : ℝ} (ht : t ∈ Icc 0 T) : energy (V t) = energy (V 0) := by
  obtain ⟨Z, hZ, h0, he⟩ := hV.eq_global_of_finiteData hf
  rw [he ht, hZ.conserved, h0]

end Kirchhoff.Second
