module

public import Kirchhoff.Second.Basic
public import Kirchhoff.Dynamics.Flow

@[expose] public section

/-!
# Extending a finite physical trajectory to all sine modes

Coordinates are inserted at distinct zero-based indices. Every unused
oscillator remains exactly zero. This construction preserves both squared
norms and the nonlinear coefficient, including for the empty system.
-/

noncomputable section

namespace Kirchhoff.Second

open Set Function
open scoped ContDiff

variable {ι : Type*} [Fintype ι] (b : ι ↪ ℕ)

/-- A continuous linear zero extension for one family of coefficients. -/
def embedSeq : (ι → ℝ) →L[ℝ] EnergySeq :=
  ∑ i, (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 (b i)).comp
    (ContinuousLinearMap.proj i)

theorem embedSeq_apply (x : ι → ℝ) (n : ℕ) :
    embedSeq b x n = ∑ i, lp.single (E := fun _ : ℕ => ℝ) 2 (b i) (x i) n := by
  simp only [embedSeq, FunLike.coe_sum, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, lp.singleContinuousLinearMap_apply, Finset.sum_apply]

@[simp] theorem embedSeq_at (x : ι → ℝ) (i : ι) : embedSeq b x (b i) = x i := by
  rw [embedSeq_apply, Finset.sum_eq_single i]
  · exact lp.single_apply_self _ _ _
  · intro j _ hji
    exact lp.single_apply_ne _ _ _ (b.injective.ne hji.symm)
  · simp

theorem embedSeq_zero (x : ι → ℝ) {n : ℕ} (hn : n ∉ range b) : embedSeq b x n = 0 := by
  rw [embedSeq_apply]
  exact Finset.sum_eq_zero fun i _ => lp.single_apply_ne _ _ _ fun he => hn ⟨i, he.symm⟩

theorem embedSeq_norm_sq (x : ι → ℝ) : ‖embedSeq b x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EnergySeq.norm_sq, ← b.injective.tsum_eq (support_subset_iff'.mpr ?_)]
  · simp only [embedSeq_at, tsum_fintype]
  · intro n hn
    rw [embedSeq_zero b x hn]
    norm_num

/-- One state, expressed in the full sine coordinates of the string. -/
def embed (z : Modal.State ι) : X :=
  (embedSeq b z.1, embedSeq b z.2)

variable (z w : Modal.State ι)

@[simp] theorem embed_fst (i : ι) : (embed b z).1 (b i) = z.1 i := embedSeq_at b z.1 i

@[simp] theorem embed_snd (i : ι) : (embed b z).2 (b i) = z.2 i := embedSeq_at b z.2 i

theorem embed_fst_zero {n : ℕ} (hn : n ∉ range b) : (embed b z).1 n = 0 :=
  embedSeq_zero b z.1 hn

theorem embed_snd_zero {n : ℕ} (hn : n ∉ range b) : (embed b z).2 n = 0 :=
  embedSeq_zero b z.2 hn

theorem embed_fst_norm_sq : ‖(embed b z).1‖ ^ 2 = ∑ i, z.1 i ^ 2 :=
  embedSeq_norm_sq b z.1

theorem embed_snd_norm_sq : ‖(embed b z).2‖ ^ 2 = ∑ i, z.2 i ^ 2 :=
  embedSeq_norm_sq b z.2

theorem embed_sub : embed b (z - w) = embed b z - embed b w :=
  Prod.ext (map_sub (embedSeq b) _ _) (map_sub (embedSeq b) _ _)

theorem energy_embed : energy (embed b z) = Modal.energy 1 z := by
  rw [energy, embed_fst_norm_sq, embed_snd_norm_sq, Modal.energy, one_mul]

theorem continuous_embed : Continuous (embed b) :=
  ((embedSeq b).continuous.comp continuous_fst).prodMk
    ((embedSeq b).continuous.comp continuous_snd)

theorem contDiff_embed : ContDiff ℝ ∞ (embed b) :=
  ((embedSeq b).contDiff.comp contDiff_fst).prodMk ((embedSeq b).contDiff.comp contDiff_snd)

theorem embed_support :
    ∃ N : ℕ, ∀ y : Modal.State ι, ∀ n ≥ N, (embed b y).1 n = 0 ∧ (embed b y).2 n = 0 := by
  refine ⟨Finset.univ.sup b + 1, ?_⟩
  intro y n hn
  have ho : n ∉ range b := by
    rintro ⟨i, rfl⟩
    exact Nat.not_lt_of_le (Finset.le_sup (f := b) (Finset.mem_univ i)) hn
  exact ⟨embed_fst_zero b y ho, embed_snd_zero b y ho⟩

theorem finiteData_embed : FiniteData (embed b z) := by
  obtain ⟨N, hN⟩ := embed_support b
  exact ⟨N, hN z⟩

variable {u : ℝ → Modal.State ι}

/-- On the injected indices the infinite equations are precisely the
given finite equations. All other components satisfy the zero equation. -/
theorem equation_embed {s : Set ℝ}
    (hu : ∀ t ∈ s, HasDerivAt u (Modal.field 1 (freq ∘ b) (u t)) t) :
    Equation s (embed b ∘ u) := by
  intro t ht n
  obtain ⟨hx, hv⟩ := Modal.hasDerivAt_field_iff.mp (hu t ht)
  by_cases hn : n ∈ range b
  · obtain ⟨i, rfl⟩ := hn
    simpa only [Function.comp_apply, embed_fst, embed_snd, embed_fst_norm_sq, Modal.coeff]
      using And.intro ((hx i).hasDerivWithinAt (s := s)) ((hv i).hasDerivWithinAt (s := s))
  · simp only [Function.comp_apply, embed_fst_zero b _ hn, embed_snd_zero b _ hn, mul_zero]
    exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩

/-- An exact global finite-dimensional trajectory gives an unforced
trajectory of the string with the same doubled energy. -/
theorem global_embed
    (hu : ∀ t, HasDerivAt u (Modal.field 1 (freq ∘ b) (u t)) t) :
    Global (embed b ∘ u) := by
  obtain ⟨N, hN⟩ := embed_support b
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  refine ⟨⟨N, fun t => hN (u t)⟩, (continuous_embed b).comp hc,
    equation_embed b (fun t _ => hu t), ?_⟩
  intro t
  rw [comp_apply, comp_apply, energy_embed, energy_embed]
  exact Modal.energy_eqOn_open isOpen_univ isPreconnected_univ
    (fun t _ => hu t) (mem_univ t) (mem_univ 0)

theorem global_flow :
    Global (embed b ∘ Modal.flow 1 (freq ∘ b) z) :=
  global_embed b (Modal.hasDerivAt_flow _ _ _)

theorem smooth_embed
    (hu : ∀ t, HasDerivAt u (Modal.field 1 (freq ∘ b) (u t)) t) :
    ContDiff ℝ ∞ (embed b ∘ u) := by
  rw [Modal.flow_unique (z := u 0) rfl hu]
  exact (contDiff_embed b).comp (Modal.contDiff_flow _ _ _)

end Kirchhoff.Second
