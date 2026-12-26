module

public import Kirchhoff.Domains.Spectrum.Form
public import Kirchhoff.Domains.Compact.Poincare
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.WeakSpace

@[expose] public section

/-!
# Weak convergence in the physical energy space

A bounded family in a real Hilbert space converges weakly once all basis
coordinates converge. We apply this fact separately to the form basis and
the ambient basis. Poincaré's inequality controls the full graph norm by the
doubled energy. Continuity of that energy excludes every strong subsequential
limit as soon as the weak trace has a strictly smaller energy.
-/

noncomputable section

namespace Kirchhoff.Domains

open Filter
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

/-- The doubled energy with the actual zero-boundary gradient. -/
def stateEnergy (z : V Ω × H Ω) : ℝ :=
  ‖z.2‖ ^ 2 + ‖V.grad z.1‖ ^ 2 + (‖V.grad z.1‖ ^ 2) ^ 2 / 2

theorem continuous_stateEnergy : Continuous (stateEnergy (Ω := Ω)) := by
  unfold stateEnergy V.grad
  fun_prop

namespace WeakLimit

variable {α ι : Type*} {l : Filter α}

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : HilbertBasis ι ℝ E) {x : α → E} {y : E} {C : ℝ}

/-- Finite spectral tests suffice under a uniform bound. -/
theorem inner_tendsto (hb : ∀ᶠ i in l, ‖x i‖ ≤ C)
    (hp : ∀ n, Tendsto (fun i => ⟪b n, x i⟫) l (𝓝 ⟪b n, y⟫))
    (z : E) : Tendsto (fun i => ⟪z, x i⟫) l (𝓝 ⟪z, y⟫) := by
  let part (s : Finset ι) : E := ∑ n ∈ s, b.repr z n • b n
  have hpart : Tendsto part atTop (𝓝 z) := b.hasSum_repr z
  have hsmall : Tendsto (fun s => ‖z - part s‖ * (C + ‖y‖)) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (((tendsto_const_nhds (x := z)).sub hpart).norm.mul_const (C + ‖y‖))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s, hs⟩ := (hsmall.eventually (gt_mem_nhds (half_pos hε))).exists
  have hfin : Tendsto (fun i => ⟪part s, x i⟫) l (𝓝 ⟪part s, y⟫) := by
    simp only [part, sum_inner, real_inner_smul_left]
    exact tendsto_finsetSum s (fun n _ => (hp n).const_mul _)
  filter_upwards [hb, Metric.tendsto_nhds.mp hfin (ε / 2) (half_pos hε)] with i hi hi'
  have htail : ‖⟪z - part s, x i - y⟫‖ < ε / 2 :=
    (norm_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left hi _))
        (norm_nonneg _)).trans_lt hs)
  rw [dist_eq_norm, ← inner_sub_right] at hi' ⊢
  rw [show ⟪z, x i - y⟫ = ⟪z - part s, x i - y⟫ + ⟪part s, x i - y⟫ by
    rw [inner_sub_left, sub_add_cancel]]
  exact (norm_add_le _ _).trans_lt ((add_lt_add htail hi').trans_eq (add_halves ε))

theorem basis_weak [CompleteSpace E] (hb : ∀ᶠ i in l, ‖x i‖ ≤ C)
    (hp : ∀ n, Tendsto (fun i => ⟪b n, x i⟫) l (𝓝 ⟪b n, y⟫)) :
    Tendsto (fun i => toWeakSpace ℝ E (x i)) l (𝓝 (toWeakSpace ℝ E y)) := by
  rw [(LinearMap.IsWeak.isInducing (WeakSpace.pairing ℝ E)).tendsto_nhds_iff, tendsto_pi_nhds]
  intro f
  simpa only [Function.comp_apply, WeakSpace.pairing_apply_toWeakSpace_apply,
    InnerProductSpace.toDual_symm_apply] using
    inner_tendsto b hb hp ((InnerProductSpace.toDual ℝ E).symm f)

end Coordinates

variable {x : α → V Ω × H Ω} {y : V Ω × H Ω} {E : ℝ}

/-- The energy bound controls the graph norm of the displacement and the
ambient norm of the velocity, uniformly in the number of occupied modes. -/
theorem bounded (hd : 0 < d) (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (he : ∀ᶠ i in l, stateEnergy (x i) = E) :
    ∃ C : ℝ, ∀ᶠ i in l, ‖(x i).1‖ ≤ C ∧ ‖(x i).2‖ ≤ E + 1 := by
  obtain ⟨P, hP, hp⟩ := V.poincare hd ho hΩ
  refine ⟨P * (E + 1) + (E + 1), ?_⟩
  filter_upwards [he] with i hi
  have hg : ‖V.grad (x i).1‖ ≤ E + 1 := by
    rw [← hi, stateEnergy]
    nlinarith only [sq_nonneg (‖V.grad (x i).1‖ - 1/2), sq_nonneg ‖(x i).2‖,
      sq_nonneg (‖V.grad (x i).1‖ ^ 2)]
  constructor
  · refine le_trans ?_ (add_le_add ((hp (x i).1).trans
      (mul_le_mul_of_nonneg_left hg hP.le)) hg)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq, V.inner_eq, V.mass, V.energy,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith only [mul_nonneg (norm_nonneg (V.val (x i).1)) (norm_nonneg (V.grad (x i).1))]
  · rw [← hi, stateEnergy]
    nlinarith only [sq_nonneg (‖(x i).2‖ - 1 / 2), sq_nonneg ‖V.grad (x i).1‖,
      sq_nonneg (‖V.grad (x i).1‖ ^ 2)]

/-- Weak convergence of the actual pair as a vector in the product space. -/
theorem of_coefficients (B : DirichletBasis Ω)
    (hd : 0 < d) (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (he : ∀ᶠ i in l, stateEnergy (x i) = E)
    (hp : ∀ n, Tendsto (fun i => ⟪B.basis n, V.val (x i).1⟫) l (𝓝 ⟪B.basis n, V.val y.1⟫))
    (hq : ∀ n, Tendsto (fun i => ⟪B.basis n, (x i).2⟫) l (𝓝 ⟪B.basis n, y.2⟫)) :
    Tendsto (fun i => toWeakSpace ℝ _ (x i)) l (𝓝 (toWeakSpace ℝ _ y)) := by
  obtain ⟨C, hb⟩ := bounded hd ho hΩ he
  have h₁ := basis_weak (B.formBasis ho) (x := fun i => (x i).1) (y := y.1)
    (hb.mono fun _ h => h.1) (fun n => by
      simp only [B.inner_formBasis]
      exact (hp n).const_mul _)
  have h₂ := basis_weak B.basis (x := fun i => (x i).2) (y := y.2)
    (hb.mono fun _ h => h.2) hq
  let f := ContinuousLinearMap.inl ℝ (V Ω) (H Ω)
  let g := ContinuousLinearMap.inr ℝ (V Ω) (H Ω)
  have h := ((WeakSpace.map f).continuous.continuousAt.tendsto.comp h₁).add
    ((WeakSpace.map g).continuous.continuousAt.tendsto.comp h₂)
  have hpair (z : V Ω × H Ω) :
      WeakSpace.map f (toWeakSpace ℝ _ z.1) + WeakSpace.map g (toWeakSpace ℝ _ z.2) =
        toWeakSpace ℝ _ z := by
    change toWeakSpace ℝ _ (f z.1) + toWeakSpace ℝ _ (g z.2) = _
    rw [← map_add]
    simp [f, g]
  simpa only [Function.comp_apply, hpair] using h

/-- Every nontrivial filter tending to the endpoint detects the same loss
of energy. In particular, no subsequence converges strongly. -/
theorem no_strong (hw : Tendsto (fun i => toWeakSpace ℝ _ (x i)) l (𝓝 (toWeakSpace ℝ _ y)))
    (he : ∀ᶠ i in l, stateEnergy (x i) = E) (hgap : stateEnergy y < E)
    {κ : Type*} {k : Filter κ} [k.NeBot] {σ : κ → α} (hσ : Tendsto σ k l)
    (z : V Ω × H Ω) : ¬ Tendsto (x ∘ σ) k (𝓝 z) := by
  intro hz
  have hzy : z = y := (toWeakSpace ℝ _).injective (tendsto_nhds_unique
    (WeakSpace.continuous_toWeakSpace.continuousAt.tendsto.comp hz) (hw.comp hσ))
  subst z
  have hm : Tendsto (fun j => stateEnergy (x (σ j))) k (𝓝 E) :=
    tendsto_const_nhds.congr' ((hσ.eventually he).mono fun _ hj => Eq.symm hj)
  exact hgap.ne (tendsto_nhds_unique
    (continuous_stateEnergy.continuousAt.tendsto.comp hz) hm)

end WeakLimit
end Kirchhoff.Domains
