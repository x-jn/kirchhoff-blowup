module

public import Kirchhoff.Second.Basic

@[expose] public section

/-! # Fourier projections and convergence in all integer spectral orders -/

noncomputable section
namespace Kirchhoff.Second

open Filter
open scoped Topology

@[simp] theorem truncSeq_apply (j : ℕ) (x : EnergySeq) (n : ℕ) :
    truncSeq j x n = if n < j then x n else 0 := by
  simp [truncSeq, lp.single_apply, Pi.single_apply]

@[simp] theorem trunc_fst (j : ℕ) (z : X) (n : ℕ) :
    (trunc j z).1 n = if n < j then z.1 n else 0 :=
  truncSeq_apply j z.1 n

@[simp] theorem trunc_snd (j : ℕ) (z : X) (n : ℕ) :
    (trunc j z).2 n = if n < j then z.2 n else 0 :=
  truncSeq_apply j z.2 n

end Kirchhoff.Second
