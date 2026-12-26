module

public import Kirchhoff.Domains.Regularity.Poly

/-!
# Iterating a differentiated variational equation

The terms arising from commutation have a finite tree of lower-order
dependencies. This tree is allowed to grow at each step. Its shape and
all of the bilinear forms in the tree are independent of the eigenfunction index.
The spectral parameter occurs explicitly in the mass term.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Regularity

open Filter
open scoped InnerProductSpace Topology

variable {I V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : Scheme V H} {ρ L : I → ℝ} {u : I → V}

/-- A family in the form domain satisfying a weak equation
with lower-order terms of the same kind. -/
inductive Lifts (S : Scheme V H) (ρ L : I → ℝ) : (I → V) → Prop
  | mk (u : I → V) (hu : Poly ρ u) {K : Type} [Fintype K]
      (g : K → I → V) (B : K → V →L[ℝ] V →L[ℝ] ℝ)
      (hg : ∀ j, Lifts S ρ L (g j))
      (hB : ∀ j, B j ∈ S.forms)
      (eqn : ∀ i v, ⟪u i, v⟫_ℝ =
        L i * ⟪S.J (u i), S.J v⟫_ℝ + ∑ j, B j (g j i) v) :
      Lifts S ρ L u

theorem Lifts.poly (hu : Lifts S ρ L u) : Poly ρ u := by
  cases hu with
  | mk _ h => exact h

theorem Lifts.of_eigen (hu : Poly ρ u)
    (he : ∀ i v, ⟪u i, v⟫_ℝ = L i * ⟪S.J (u i), S.J v⟫_ℝ) :
    Lifts S ρ L u := by
  refine .mk u hu (K := Empty) (fun _ => u) (fun _ => 0)
    (fun j => nomatch j) (fun j => nomatch j) ?_
  simpa using he

variable [CompleteSpace V]

private theorem represent {f : I → V →L[ℝ] ℝ} (hf : Poly ρ f) :
    ∃ y : I → V, Poly ρ y ∧ ∀ i v, ⟪y i, v⟫_ℝ = f i v := by
  refine ⟨fun i => (InnerProductSpace.toDual ℝ V).symm (f i),
    hf.of_le (fun i => (LinearIsometryEquiv.norm_map _ _).le), ?_⟩
  exact fun _ _ => InnerProductSpace.toDual_symm_apply

private theorem represent_form {K : Type} [Fintype K]
    (u : I → V) (hu : Poly ρ u) (hL : Poly ρ L) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (g : K → I → V) (hg : ∀ j, Poly ρ (g j)) (B : K → V →L[ℝ] V →L[ℝ] ℝ) :
    ∃ y : I → V, Poly ρ y ∧ ∀ i v, ⟪y i, v⟫_ℝ = L i * A (u i) v + ∑ j, B j (g j i) v := by
  obtain ⟨y, hy, h⟩ := represent <|
    (hL.smul (hu.map A)).add (Poly.sum (fun j => (hg j).map (B j)))
  refine ⟨y, hy, fun i v => ?_⟩
  rw [h]
  change L i * A (u i) v + (ContinuousLinearMap.apply ℝ ℝ v) (∑ j, B j (g j i)) = _
  rw [map_sum]
  rfl

/-- Scalar probes for weak convergence in the form domain. -/
def WeakLimit (x : ℝ → V) (y : V) : Prop :=
  ∀ q : V →L[ℝ] ℝ, Tendsto (fun h => q (x h)) (𝓝[≠] 0) (𝓝 (q y))

theorem weakLimit_of_inner {x : ℝ → V} {y : V}
    (h : ∀ v, Tendsto (fun t => ⟪x t, v⟫_ℝ) (𝓝[≠] 0) (𝓝 ⟪y,v⟫_ℝ)) :
    WeakLimit x y := by
  intro q
  have hq := h ((InnerProductSpace.toDual ℝ V).symm q)
  simpa only [real_inner_comm ((InnerProductSpace.toDual ℝ V).symm q),
    InnerProductSpace.toDual_symm_apply] using hq

omit [CompleteSpace V] in
theorem Direction.target_eq (D : Direction S) {x y : V}
    (h : WeakLimit (fun t => D.step t x) y) : S.J y = D.target x := by
  apply ext_inner_left ℝ
  intro v
  exact tendsto_nhds_unique (h ((innerSL ℝ v).comp S.J))
    ((tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) (D.lim x))

omit [CompleteSpace V] in
private theorem differentiated_limit {K : Type} [Fintype K]
    (D : Direction S) (x y : V) (l : ℝ) (g dg : K → V)
    (B C : K → V →L[ℝ] V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (hA : ∀ v, Tendsto (fun t => ⟪D.step t x, v⟫_ℝ - ⟪x, D.back t v⟫_ℝ)
      (𝓝[≠] 0) (𝓝 (A x v)))
    (hC : ∀ j v, Tendsto (fun t => B j (D.step t (g j)) v - B j (g j) (D.back t v))
      (𝓝[≠] 0) (𝓝 (C j (g j) v)))
    (hdg : ∀ j, WeakLimit (fun t => D.step t (g j)) (dg j))
    (hx : ∀ v, ⟪x, v⟫_ℝ = l * ⟪S.J x, S.J v⟫_ℝ + ∑ j, B j (g j) v)
    (hy : ∀ v, ⟪y, v⟫_ℝ = l * ⟪D.target x, S.J v⟫_ℝ +
      ∑ j, (B j (dg j) v - C j (g j) v) + A x v) :
    ∀ v, Tendsto (fun t => ⟪D.step t x, v⟫_ℝ) (𝓝[≠] 0) (𝓝 ⟪y,v⟫_ℝ) := by
  intro v
  rw [hy]
  have hmass : Tendsto (fun t => ⟪S.J x, S.J (D.back t v)⟫_ℝ)
      (𝓝[≠] 0) (𝓝 ⟪D.target x, S.J v⟫_ℝ) :=
    ((D.lim x).inner (𝕜 := ℝ) (tendsto_const_nhds (x := S.J v))).congr' (D.adj x v)
  have hterm (j : K) : Tendsto (fun t => B j (g j) (D.back t v))
      (𝓝[≠] 0) (𝓝 (B j (dg j) v - C j (g j) v)) := by
    simpa only [ContinuousLinearMap.flip_apply, sub_sub_cancel] using
      (hdg j ((B j).flip v)).sub (hC j v)
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  refine (((hmass.const_mul l).add hsum).add (hA v)).congr' ?_
  filter_upwards with t
  rw [← hx (D.back t v), add_sub_cancel]

/-- One difference of a family satisfying the recursive weak equation has a
weak limit in the form domain, again satisfying a recursive weak equation. -/
theorem Lifts.weak (hu : Lifts S ρ L u) (hL : Poly ρ L) (D : Direction S) :
    ∃ y, Lifts S ρ L y ∧ ∀ i, WeakLimit (fun t => D.step t (u i)) (y i) := by
  classical
  induction hu with
  | @mk u hu K _ g B hg hB eqn ih =>
    choose dg hdg hlim using ih
    choose C hC hcomm using fun j => D.comm (B j) (hB j)
    obtain ⟨A, hA, hcommA⟩ := D.comm _ S.inner_mem
    -- For each forcing form B(g, ·) the new forcing contains B(g′, ·)
    -- and minus the commutator evaluated on g. The final term is the
    -- commutator of the principal form evaluated on u.
    let F : (K ⊕ K ⊕ Unit) → I → V := Sum.elim dg (Sum.elim g (fun _ => u))
    let E : (K ⊕ K ⊕ Unit) → V →L[ℝ] V →L[ℝ] ℝ :=
      Sum.elim B (Sum.elim (fun j => -C j) (fun _ => A))
    have hF : ∀ j, Lifts S ρ L (F j) := by
      rintro (j | j | _)
      · exact hdg j
      · exact hg j
      · exact .mk u hu g B hg hB eqn
    have hE : ∀ j, E j ∈ S.forms := by
      rintro (j | j | _)
      · exact hB j
      · exact S.neg_mem (hC j)
      · exact hA
    -- The mass term pairs the known H-limit with the test. This does
    -- not require lifting the limit to V before Riesz representation.
    let Q : V →L[ℝ] V →L[ℝ] ℝ :=
      (((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp D.target).flip.comp S.J).flip
    obtain ⟨y, hy, he⟩ := represent_form u hu hL Q F (fun j => (hF j).poly) E
    have hw (i : I) : WeakLimit (fun t => D.step t (u i)) (y i) := by
      apply weakLimit_of_inner
      refine differentiated_limit D (u i) (y i) (L i) (fun j => g j i) (fun j => dg j i)
        B C A (hcommA (u i)) (fun j => hcomm j (g j i)) (fun j => hlim j i) (eqn i) ?_
      intro v
      rw [he]
      simp only [E, F, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
        show ∀ j, (-C j) (g j i) v = -(C j (g j i) v) from fun _ => rfl,
        Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      change L i * ⟪D.target (u i), S.J v⟫_ℝ + _ = _
      ring
    refine ⟨y, .mk y hy F E hF hE ?_, hw⟩
    intro i v
    rw [he, D.target_eq (hw i)]
    rfl

/-- Tangential differentiation preserves membership in the form domain and
the recursive equation. The mass-space derivative is precisely the prescribed
first-order operator. -/
theorem Lifts.diff (hu : Lifts S ρ L u) (hL : Poly ρ L) (D : Direction S) :
    ∃ y, Lifts S ρ L y ∧ ∀ i, S.J (y i) = D.target (u i) := by
  obtain ⟨y, hy, h⟩ := hu.weak hL D
  exact ⟨y, hy, fun i => D.target_eq (h i)⟩

end Kirchhoff.Domains.Regularity
