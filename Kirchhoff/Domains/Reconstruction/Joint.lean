module

public import Kirchhoff.Domains.Reconstruction.Bounds
public import Kirchhoff.Domains.Jets.Series
public import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section

/-!
# Mixed space and time derivatives on a closed cylinder
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Set Filter RealModes
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {B : DirichletBasis Ω}
  {f : B.ι → Space d → ℝ} {e : ℕ ↪ B.ι}

section Cylinder

variable {T τ : ℝ} {a : ℝ → ℕ → ℝ}

/-- Apply Leibniz's rule on the product. For each distribution of the
derivatives, charge the spatial polynomial loss to the corresponding
moment of the time derivative. -/
private theorem joint_bound
    (h : B.Regular f) (hΩ : SmoothBounded Ω) (o : Orbit (B.ν ∘ e))
    (ha : ∀ j, TimeJet.Jet T j a) (hτ : τ ∈ Ioo 0 T) (k : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ z ∈ Icc 0 τ ×ˢ closure Ω,
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × Space d => a p.1 n * f (e n) p.2)
        (Icc 0 τ ×ˢ closure Ω) z‖ ≤ M n := by
  let S := Icc 0 τ ×ˢ closure Ω
  have ht := uniqueDiffOn_Icc hτ.1
  have hx := hΩ.uniqueDiffOn_closure
  have hu : UniqueDiffOn ℝ S := ht.prod hx
  let P := ContinuousLinearMap.fst ℝ ℝ (Space d)
  let Q := ContinuousLinearMap.snd ℝ ℝ (Space d)
  have hp : UniqueDiffOn ℝ (P ⁻¹' Icc 0 τ) := by
    rw [show P ⁻¹' Icc 0 τ = Icc 0 τ ×ˢ univ by ext z; simp [P]]
    exact ht.prod uniqueDiffOn_univ
  have hq : UniqueDiffOn ℝ (Q ⁻¹' closure Ω) := by
    rw [show Q ⁻¹' closure Ω = univ ×ˢ closure Ω by ext z; simp [Q]]
    exact uniqueDiffOn_univ.prod hx
  have ht' (n : ℕ) : ContDiffOn ℝ ∞ (fun r => a r n) (Icc 0 τ) :=
    (TimeJet.contDiffOn_component ha n).mono fun _ hr => ⟨hr.1, hr.2.trans_lt hτ.2⟩
  choose C hC l hspace using fun i : ℕ => h.poly o (k - i)
  choose M hM htime using fun i : ℕ => TimeJet.norm_iteratedFDerivWithin_le hτ ha i (l i)
  let A (i n : ℕ) : ℝ := (k.choose i : ℝ) * C i * M i n
  refine ⟨fun n => ∑ i ∈ Finset.range (k + 1), A i n,
    summable_sum (f := A) (fun i _ => (hM i).mul_left _), ?_⟩
  intro n z hz
  have h₁ : ContDiffOn ℝ ∞ (fun p : ℝ × Space d => a p.1 n) S :=
    (ht' n).comp contDiffOn_fst fun _ h => h.1
  have h₂ : ContDiffOn ℝ ∞ (fun p : ℝ × Space d => f (e n) p.2) S :=
    (h.smooth _).comp contDiffOn_snd fun _ h => h.2
  refine (norm_iteratedFDerivWithin_mul_le h₁ h₂ hu hz (by simp : (k : ℕ∞ω) ≤ ∞)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have h₃ := pullback_bound P (ContinuousLinearMap.norm_fst_le ..) (ht' n) ht hu hp
    (fun _ h => h.1) i hz
  have h₄ := (pullback_bound Q (ContinuousLinearMap.norm_snd_le ..) (h.smooth (e n))
    hx hu hq (fun _ h => h.2) (k - i) hz).trans (hspace i n z.2 hz.2)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)) h₄
    (norm_nonneg _) (by positivity)).trans ?_
  unfold A
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (htime i z.1 hz.1 n)
    (mul_nonneg (Nat.cast_nonneg _) (hC i)))
  change (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun r => a r n) (Icc 0 τ) z.1‖ *
    (C i * freq n ^ l i) = _
  ring

/-- Uniform summability of every mixed derivative holds on each closed
cylinder. This includes both the initial face and the whole spatial boundary. -/
theorem Regular.smooth_closed (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (o : Orbit (B.ν ∘ e)) (ha : ∀ j, TimeJet.Jet T j a) (hτ : τ ∈ Ioo 0 T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space d => B.series e f (a z.1) z.2)
      (Icc 0 τ ×ˢ closure Ω) := by
  unfold series
  have hc : ShortChords (Icc 0 τ ×ˢ closure Ω) :=
    (ShortChords.of_convex (convex_Icc (0 : ℝ) τ)).prod hΩ.shortChords_closure
  refine hc.contDiffOn_tsum (F := ℝ)
    (f := fun (n : ℕ) (z : ℝ × Space d) => a z.1 n * f (e n) z.2)
    ((uniqueDiffOn_Icc hτ.1).prod hΩ.uniqueDiffOn_closure) ?_ (joint_bound h hΩ o ha hτ)
  intro n
  have h₁ : ContDiffOn ℝ ∞ (fun p : ℝ × Space d => a p.1 n) (Icc 0 τ ×ˢ closure Ω) :=
    (TimeJet.contDiffOn_component ha n).comp contDiffOn_fst
      fun _ h => ⟨h.1.1, h.1.2.trans_lt hτ.2⟩
  have h₂ : ContDiffOn ℝ ∞ (fun p : ℝ × Space d => f (e n) p.2) (Icc 0 τ ×ˢ closure Ω) :=
    (h.smooth (e n)).comp contDiffOn_snd (fun _ h => h.2)
  exact h₁.mul h₂

theorem Regular.smooth_series (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (o : Orbit (B.ν ∘ e)) (ha : ∀ j, TimeJet.Jet T j a) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space d => B.series e f (a z.1) z.2)
      (Ico 0 T ×ˢ closure Ω) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨τ, hl, hτ⟩ := exists_between ht.2
  have hs := h.smooth_closed hΩ o ha (τ := τ) ⟨ht.1.trans_lt hl, hτ⟩
  refine (hs (t, x) ⟨⟨ht.1, hl.le⟩, hx⟩).mono_of_mem_nhdsWithin ?_
  have hn : Icc 0 τ ∈ 𝓝[Ico 0 T] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hl)]
      with y hy hyt using ⟨hy.1, le_of_lt hyt⟩
  rw [nhdsWithin_prod_eq]
  exact Filter.prod_mem_prod hn self_mem_nhdsWithin

end Cylinder

theorem Regular.smooth_wave (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e)) :
    ContDiffOn ℝ ∞ (Function.uncurry (B.wave e f o)) (Ico 0 o.T ×ˢ closure Ω) :=
  h.smooth_series hΩ o o.jetU

theorem Regular.smooth_speed (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e)) :
    ContDiffOn ℝ ∞ (Function.uncurry (B.speed e f o)) (Ico 0 o.T ×ˢ closure Ω) :=
  h.smooth_series hΩ o o.jetV

end Kirchhoff.Domains.DirichletBasis
