import Mathlib.Algebra.Algebra.Operations

/-!
# Nilpotence from a bounded root-string filtration

This file isolates the concrete linear-algebra step used in the root-`sl₂`
passage of Proposition `prop:lie-recovery`, §3.2 of
`Vasiu_integral_models_streamlined.tex`: an operator that strictly raises an
exhaustive filtration ending in zero has a bounded zero power.

No Lie algebra, field, finite-dimensionality, or nilpotence hypothesis is
assumed.  Constructing this filtration from an integral Chevalley/root-`sl₂`
representation remains a separate representation-theoretic step.
-/

namespace VasiuICM

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- **Bounded root strings in Proposition `prop:lie-recovery`, §3.2.**
`RootStringFiltrationData` is the concrete filtration consequence still to be
constructed from the source's integral root-`sl₂` decomposition.  Its operator
moves the `i`th filtration term into the `(i+1)`st, while `F 0` is exhaustive
and `F p` is zero.  In particular, `X ^ p = 0` is deliberately not a field. -/
structure RootStringFiltrationData where
  p : ℕ
  X : Module.End R M
  F : ℕ → Submodule R M
  exhaustive : F 0 = ⊤
  terminal : F p = ⊥
  raises : ∀ i, i < p → Set.MapsTo X (F i) (F (i + 1))

namespace RootStringFiltrationData

/-- **Iteration along the bounded root strings in Proposition
`prop:lie-recovery`, §3.2.**  After `n ≤ p` applications, a vector initially
in the exhaustive term belongs to filtration term `n`. -/
theorem pow_apply_mem_filtration (D : RootStringFiltrationData R M)
    {n : ℕ} (hn : n ≤ D.p) {m : M} (hm : m ∈ D.F 0) :
    (D.X ^ n) m ∈ D.F n := by
  induction n with
  | zero => exact hm
  | succ k ih =>
    have hk_lt : k < D.p := Nat.lt_of_succ_le hn
    have h : (D.X ^ (k + 1)) m = D.X ((D.X ^ k) m) := by simp [pow_succ']
    rw [h]
    exact D.raises k hk_lt (ih (Nat.le_of_succ_le hn))

/-- **Root-vector `p`-nilpotence in Proposition `prop:lie-recovery`, §3.2.**
A strict filtration of length `p`, beginning at all of `M` and ending at zero,
forces the raising operator to satisfy `X ^ p = 0`.  This includes `p = 0`
honestly: then the endpoint equations force `⊤ = ⊥`, hence the identity
endomorphism is zero. -/
theorem pow_eq_zero_of_strictly_raises_filtration
    (D : RootStringFiltrationData R M) : D.X ^ D.p = 0 := by
  ext m
  have hm0 : m ∈ D.F 0 := by rw [D.exhaustive]; exact Submodule.mem_top
  have hm := pow_apply_mem_filtration R M D (le_refl D.p) hm0
  rw [D.terminal] at hm
  exact hm

end RootStringFiltrationData
end VasiuICM
