module

public import Kirchhoff.Domains.Embedding.Definitions
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Gluing smooth representatives on the closed domain

Values agree on the interior of every overlap because they represent the same
Lebesgue class. All derivatives then agree on the open overlap by uniqueness of
the derivative, and on its portion of the boundary by continuity. Compactness
reduces the bounds for a fixed derivative to a finite number of local bounds.
-/

noncomputable section

namespace Kirchhoff.Domains.Embedding.JetsOn

open MeasureTheory Set Filter Metric
open scoped Topology

variable {d : ℕ} {Ω U W : Set (Space d)} {I : Type} {ρ : I → ℝ} {u : I → H Ω}

private theorem vec_dir (v : Fin d → ℝ) (i : Fin d) : vec v (dir i) = v i := by
  simp [vec, dir]

private def Compatible (A : Set (Space d)) (f : List (Fin d) → Space d → ℝ) : Prop :=
  ∀ w, ∀ x ∈ A, HasFDerivWithinAt (f w) (vec (fun i => f (i :: w) x)) A x

variable {f g : List (Fin d) → Space d → ℝ}

private theorem Compatible.cont {A : Set (Space d)} (hf : Compatible A f) (w : List (Fin d)) :
    ContinuousOn (f w) A :=
  fun x hx => (hf w x hx).continuousWithinAt

private theorem agree (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hf : Compatible (closure Ω ∩ U) f) (hg : Compatible (closure Ω ∩ U) g)
    (h : ∀ᵐ x ∂μ Ω, x ∈ U → f [] x = g [] x) (w : List (Fin d)) :
    EqOn (f w) (g w) (closure Ω ∩ U) := by
  have hs : Ω ∩ U ⊆ closure Ω ∩ U := inter_subset_inter_left _ subset_closure
  have ho := hΩ.inter hU
  suffices hn : EqOn (f w) (g w) (Ω ∩ U) from
    hn.of_subset_closure (hf.cont w) (hg.cont w) hs hU.closure_inter
  induction w with
  | nil =>
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ ho ((hf.cont []).mono hs)
      ((hg.cont []).mono hs)
    refine (ae_restrict_iff' ho.measurableSet).mpr ?_
    filter_upwards [ae_imp_of_ae_restrict h] with x hx hxu
    exact hx hxu.1 hxu.2
  | cons i w ih =>
    intro x hx
    have hn := ho.mem_nhds hx
    have hA := mem_of_superset hn hs
    have hdf := (hf w x (hs hx)).hasFDerivAt hA
    have hdg := (hg w x (hs hx)).hasFDerivAt hA
    have he := hdf.unique (hdg.congr_of_eventuallyEq (ih.eventuallyEq_of_mem hn))
    simpa only [vec_dir] using congrArg (fun L : Space d →L[ℝ] ℝ => L (dir i)) he

private theorem Compatible.mono {A B : Set (Space d)}
    (hf : Compatible A f) (h : B ⊆ A) : Compatible B f :=
  fun w x hx => (hf w x (h hx)).mono h

private theorem local_derivative (hU : IsOpen U)
    (hg : Compatible (closure Ω ∩ U) g)
    (he : ∀ w, EqOn (f w) (g w) (closure Ω ∩ U))
    (w : List (Fin d)) {x : Space d} (hx : x ∈ closure Ω ∩ U) :
    HasFDerivWithinAt (f w) (vec (fun i => f (i :: w) x)) (closure Ω ∩ W) x := by
  rw [show (fun i => f (i :: w) x) = (fun i => g (i :: w) x) from
    funext fun i => he (i :: w) hx]
  exact ((hasFDerivWithinAt_inter (hU.mem_nhds hx.2)).mp
    ((hg w x hx).congr' (he w) hx)).mono inter_subset_left

/-- On two open patches, their compatible representatives can be used on
the union, with the larger exponent for each derivative. -/
theorem union (hΩ : IsOpen Ω) (hU : IsOpen U) (hW : IsOpen W)
    (h₁ : JetsOn ρ u U) (h₂ : JetsOn ρ u W) : JetsOn ρ u (U ∪ W) := by
  classical
  obtain ⟨F, hF, dF, bF⟩ := h₁
  obtain ⟨G, hG, dG, bG⟩ := h₂
  have hf (a : I) : Compatible (closure Ω ∩ U) (fun w => F w a) :=
    fun w => dF w a
  have hg (a : I) : Compatible (closure Ω ∩ W) (fun w => G w a) :=
    fun w => dG w a
  have hfg (a : I) (w : List (Fin d)) :
      EqOn (F w a) (G w a) (closure Ω ∩ (U ∩ W)) := by
    apply agree hΩ (hU.inter hW) ((hf a).mono (inter_subset_inter_right _ inter_subset_left))
      ((hg a).mono (inter_subset_inter_right _ inter_subset_right)) _ w
    filter_upwards [hF a, hG a] with x hx hy h
    exact (hx h.1).trans (hy h.2).symm
  let K (w : List (Fin d)) (a : I) (x : Space d) := if x ∈ U then F w a x else G w a x
  have eF (a : I) (w : List (Fin d)) : EqOn (K w a) (F w a) (closure Ω ∩ U) :=
    fun _ hx => ite_eq_left hx.2
  have eG (a : I) (w : List (Fin d)) : EqOn (K w a) (G w a) (closure Ω ∩ W) := by
    intro x hx
    by_cases hu : x ∈ U
    · exact (ite_eq_left hu).trans (hfg a w ⟨hx.1, hu, hx.2⟩)
    · exact ite_eq_right hu
  refine ⟨K, ?_, ?_, ?_⟩
  · intro a
    filter_upwards [hF a, hG a] with x hx hy h
    by_cases hu : x ∈ U
    · exact (ite_eq_left hu).trans (hx hu)
    · exact (ite_eq_right hu).trans (hy (h.resolve_left hu))
  · rintro w a x ⟨hx, hu | hw⟩
    · exact local_derivative hU (hf a) (eF a) w ⟨hx, hu⟩
    · exact local_derivative hW (hg a) (eG a) w ⟨hx, hw⟩
  · intro w
    obtain ⟨C, hc, n, hc'⟩ := bF w
    obtain ⟨D, hd, m, hd'⟩ := bG w
    refine ⟨C + D, add_nonneg hc hd, max n m, ?_⟩
    intro a x hx
    have h : 1 ≤ 1 + |ρ a| := le_add_of_nonneg_right (abs_nonneg _)
    rcases hx with ⟨hx, hu | hw⟩
    · rw [eF a w (show x ∈ closure Ω ∩ U from ⟨hx, hu⟩)]
      exact (hc' a x ⟨hx, hu⟩).trans (mul_le_mul (le_add_of_nonneg_right hd)
        (pow_le_pow_right₀ h (le_max_left _ _)) (pow_nonneg (zero_le_one.trans h) _)
        (add_nonneg hc hd))
    · rw [eG a w (show x ∈ closure Ω ∩ W from ⟨hx, hw⟩)]
      exact (hd' a x ⟨hx, hw⟩).trans (mul_le_mul (le_add_of_nonneg_left hc)
        (pow_le_pow_right₀ h (le_max_right _ _)) (pow_nonneg (zero_le_one.trans h) _)
        (add_nonneg hc hd))

/-- A finite cover of the compact closure suffices for a common set of
representatives with all coordinate derivatives bounded polynomially. -/
theorem global (hΩ : SmoothBounded Ω)
    (hloc : ∀ p ∈ closure Ω, ∃ r > 0, JetsOn ρ u (ball p r)) :
    JetsOn ρ u univ := by
  let P (s : Set (Space d)) := ∃ U, IsOpen U ∧ s ⊆ U ∧ JetsOn ρ u U
  have hP : P (closure Ω) := by
    apply hΩ.bounded.isCompact_closure.induction_on (p := P)
    · obtain ⟨x, hx⟩ := hΩ.nonempty
      obtain ⟨r, _, hr⟩ := hloc x (subset_closure hx)
      exact ⟨ball x r, isOpen_ball, empty_subset _, hr⟩
    · rintro s t hst ⟨U, hU, ht, hu⟩
      exact ⟨U, hU, hst.trans ht, hu⟩
    · rintro s t ⟨U, hU, hs, hu⟩ ⟨W, hW, ht, hw⟩
      exact ⟨U ∪ W, hU.union hW, union_subset_union hs ht, union hΩ.isOpen hU hW hu hw⟩
    · intro x hx
      obtain ⟨r, hr, hj⟩ := hloc x hx
      exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
        ball x r, isOpen_ball, Subset.rfl, hj⟩
  obtain ⟨U, _, hs, F, hf, hd, hb⟩ := hP
  refine ⟨F, ?_, ?_, ?_⟩
  · intro a
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hf a] with x hx h _
    exact h (hs (subset_closure hx))
  · rwa [inter_univ, ← inter_eq_self_of_subset_left hs]
  · rwa [inter_univ, ← inter_eq_self_of_subset_left hs]

end Kirchhoff.Domains.Embedding.JetsOn
