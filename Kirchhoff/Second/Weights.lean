module

public import Kirchhoff.Second.TruncateDefs

@[expose] public section

/-! # Convergence of scaled Fourier projections in every integer order

On a retained mode the squared error is multiplied by the square of the
change of scale. On every other mode the error is the whole original
contribution. Rewriting the total as a finite correction to a summable
series handles arbitrary real scaling factors, including the initial terms
of an energy normalization.
-/

noncomputable section
namespace Kirchhoff.Second

open Filter
open scoped Topology

/-- Exact sum of squared errors at one spectral order. -/
theorem weight_scaled_trunc {k : ℕ} {z : X} (hz : Summable (weight k z)) (j : ℕ) (a : ℝ) :
    Summable (weight k (a • trunc j z - z)) ∧
      ∑' n, weight k (a • trunc j z - z) n =
        (∑' n, weight k z n) + ((a - 1)^2 - 1) * ∑ n ∈ Finset.range j, weight k z n := by
  let f : ℕ → ℝ := fun n => if n < j then ((a - 1)^2 - 1) * weight k z n else 0
  have hf (n : ℕ) (hn : n ∉ Finset.range j) : f n = 0 := by
    exact ite_eq_right (mt Finset.mem_range.mpr hn)
  have hs : Summable f := summable_of_ne_finset_zero hf
  have he : weight k (a • trunc j z - z) = fun n => weight k z n + f n := by
    funext n
    by_cases hn : n < j <;>
      simp only [f, weight, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        trunc_fst, trunc_snd, hn, ↓reduceIte] <;> ring
  rw [he]
  refine ⟨hz.add hs, ?_⟩
  rw [hz.tsum_add hs, tsum_eq_sum hf, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl (fun n hn => ite_eq_left (Finset.mem_range.mp hn)))


/-- A sequence of scales tending to one preserves convergence at every
integer power of the Dirichlet Laplacian. -/
theorem scaled_allOrders {z : X} (hz : ∀ k, Summable (weight k z))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
    AllOrders (fun j => a j • trunc j z) z := by
  intro k
  refine ⟨fun j => (weight_scaled_trunc (hz k) j (a j)).1, ?_⟩
  have h := ((((ha.sub_const 1).pow 2).sub_const 1).mul
    (hz k).hasSum.tendsto_sum_nat).const_add (∑' n, weight k z n)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_sub, neg_one_mul, add_neg_cancel] at h
  exact h.congr' (Eventually.of_forall fun j => (weight_scaled_trunc (hz k) j (a j)).2.symm)

theorem trunc_allOrders {z : X} (hz : ∀ k, Summable (weight k z)) :
    AllOrders (fun j => trunc j z) z := by
  simpa only [one_smul] using scaled_allOrders hz (a := fun _ => 1) tendsto_const_nhds

/-- The modal weight equals the physical pair of squared spectral
coefficients. The first energy coordinate already contains one frequency. -/
theorem weight_eq_modes {z : X} {f g : ℝ → ℝ}
    (hx : ∀ n, z.1 n = freq n * coeff f n) (hy : ∀ n, z.2 n = coeff g n)
    (k n : ℕ) :
    weight k z n = mode (k : ℝ) f n ^ 2 + mode (k : ℝ) g n ^ 2 := by
  have hn : 0 < freq n := by unfold freq; positivity
  rw [weight, hx n, hy n, mul_div_cancel_left₀ _ hn.ne', mode, mode,
    show (2 : ℝ) * k = ((2*k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]

theorem weights_of_domains {z : X} {f g : ℝ → ℝ}
    (hx : ∀ n, z.1 n = freq n * coeff f n) (hy : ∀ n, z.2 n = coeff g n)
    (h : ∀ k : ℕ, InDomain (k : ℝ) f ∧ InDomain (k : ℝ) g) :
    ∀ k, Summable (weight k z) := by
  intro k
  exact ((h k).1.2.add (h k).2.2).congr fun n => (weight_eq_modes hx hy k n).symm


/-- The sum appearing in convergence of energy coordinates is precisely
the sum of the two squared norms of the Dirichlet powers. -/
theorem weight_tsum_eq_normSq {z : X} {f g : ℝ → ℝ} {k : ℕ}
    (hx : ∀ n, z.1 n = freq n * coeff f n) (hy : ∀ n, z.2 n = coeff g n)
    (hf : InDomain (k : ℝ) f) (hg : InDomain (k : ℝ) g) :
    (∑' n, weight k z n) = normSq (k : ℝ) f + normSq (k : ℝ) g := by
  rw [normSq, normSq, ← hf.2.tsum_add hg.2]
  exact tsum_congr (weight_eq_modes hx hy k)

/-- Apply the integer domain bounds of a trajectory at any time before
its terminal time, including the initial time. -/
theorem weights_energyPath {u : ℝ → ℝ → ℝ} {T t : ℝ}
    (h : ∀ s ∈ Set.Ico 0 T, InDomain (1 / 2) (u s) ∧ InDomain 0 (velocity u s))
    (ht : t ∈ Set.Ico 0 T)
    (hd : ∀ k : ℕ, InDomain (k : ℝ) (u t) ∧ InDomain (k : ℝ) (velocity u t)) :
    ∀ k, Summable (weight k (energyPath u T h t)) :=
  weights_of_domains (energyPath_fst h ht) (energyPath_snd h ht) hd

end Kirchhoff.Second
