import RequestProject.Verified.ArithmeticalIdealLattice
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fin.VecNotation

/-!
# A Noetherian *domain* over which `n`-fold patching fails: `ℤ[X]`

The existing counterexample to `n`-fold closed-cover patching
(`RequestProject/Concrete/FamilyPatchingObstruction.lean`) lives on the
square-zero extension `ℚ ⊕ ℚ²`, a ring that is neither reduced nor a domain, so
it leaves open the impression that the distributivity law of `n`-fold Milnor
patching might be automatic on the bases one actually meets.  It is not.

This file exhibits the failure over the polynomial ring `ℤ[X]` — a Noetherian
UFD of dimension two — with the three chart ideals

```
I₀ = (X),   I₁ = (2),   I₂ = (X + 2).
```

* `zxTwoMemSup` — `2 ∈ (I₀ ⊔ I₂) ⊓ (I₁ ⊔ I₂)`, since `2 = (X + 2) - X`;
* `zxInfDvd` — every element of `I₀ ⊓ I₁` is divisible by `2X`, hence its value
  at `X = -2` is divisible by `4`;
* `zxTwoNotMemInfSup` — therefore `2 ∉ (I₀ ⊓ I₁) ⊔ I₂`, because evaluation at
  `X = -2` kills `I₂` and lands `I₀ ⊓ I₁` in `4ℤ`, while `2 ∉ 4ℤ`;
* `zxNotSupInfLe` — so the ideal lattice of `ℤ[X]` is not distributive;
* `zxChartNotDistributive` — and the three-chart family above violates the
  distributivity law of `n`-fold patching *explicitly*;
* `zxNotPreValuationRingLocalization` — via the characterization
  `Ideal.sup_inf_le_iff_preValuationRing_localization`, `ℤ[X]` is not
  arithmetical: some localization at a prime has incomparable ideals.

So the Dedekind and arithmetical criteria of the patching law are not idle
hypotheses: already the simplest polynomial extension of a Dedekind base
violates the law.
-/

namespace VasiuICM

namespace PolynomialChartPatchingObstruction

open Polynomial

/-- The first chart ideal `(X) ⊆ ℤ[X]`. -/
noncomputable def I₀ : Ideal ℤ[X] := Ideal.span {(X : ℤ[X])}

/-- The second chart ideal `(2) ⊆ ℤ[X]`. -/
noncomputable def I₁ : Ideal ℤ[X] := Ideal.span {(2 : ℤ[X])}

/-- The third chart ideal `(X + 2) ⊆ ℤ[X]`. -/
noncomputable def I₂ : Ideal ℤ[X] := Ideal.span {(X + 2 : ℤ[X])}

/-- The three chart ideals of the counterexample. -/
noncomputable def chartIdeal : Fin 3 → Ideal ℤ[X] := ![I₀, I₁, I₂]

/-- Every element of `(X) ⊓ (2)` is a multiple of `2X`, so its value at
`X = -2` is divisible by `4`. -/
theorem zxInfDvd (p : ℤ[X]) (hp : p ∈ I₀ ⊓ I₁) : (4 : ℤ) ∣ p.eval (-2) := by
  obtain ⟨hX, h2⟩ := Submodule.mem_inf.mp hp
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2
  have hc : p.coeff 0 = 0 := Polynomial.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hX)
  have hk0 : k.coeff 0 = 0 := by
    have h2k : (2 : ℤ) * k.coeff 0 = 0 := by
      have := congrArg (fun q => AddMonoidAlgebra.coeff q 0) hk
      simpa [hc] using! this.symm
    omega
  obtain ⟨m, hm⟩ := Polynomial.X_dvd_iff.mpr hk0
  refine ⟨-(m.eval (-2)), ?_⟩
  rw [hk, hm]; simp; ring

/-- `2 = (X + 2) - X` lies in both `(X) ⊔ (X + 2)` and `(2) ⊔ (X + 2)`. -/
theorem zxTwoMemSup : (2 : ℤ[X]) ∈ (I₀ ⊔ I₂) ⊓ (I₁ ⊔ I₂) := by
  refine Submodule.mem_inf.mpr
    ⟨Submodule.mem_sup.mpr ⟨-X, Submodule.neg_mem _ (Ideal.subset_span rfl), X + 2,
      Ideal.subset_span rfl, by ring⟩,
     Submodule.mem_sup_left (Ideal.subset_span rfl)⟩

/-- `2` is **not** in `((X) ⊓ (2)) ⊔ (X + 2)`: evaluation at `X = -2` sends that
ideal into `4ℤ`. -/
theorem zxTwoNotMemInfSup : (2 : ℤ[X]) ∉ (I₀ ⊓ I₁) ⊔ I₂ := by
  intro hmem
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨c, hc⟩ := zxInfDvd u hu
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hv
  have hval : (2 : ℤ) = u.eval (-2) + v.eval (-2) := by
    have := congrArg (fun p => Polynomial.eval (-2 : ℤ) p) huv
    simpa using! this.symm
  rw [hq] at hval
  simp [hc] at hval
  omega

/-- **The ideal lattice of `ℤ[X]` is not distributive.** -/
theorem zxNotSupInfLe :
    ¬ ∀ J K L : Ideal ℤ[X], (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L := fun h =>
  zxTwoNotMemInfSup (h I₀ I₁ I₂ zxTwoMemSup)

/-- **The explicit three-chart family over `ℤ[X]` that violates the
distributivity law of `n`-fold patching.** -/
theorem zxChartNotDistributive :
    (⨅ i ∈ ({0, 1} : Finset (Fin 3)), chartIdeal i) ⊔ chartIdeal 2
      ≠ ⨅ i ∈ ({0, 1} : Finset (Fin 3)), (chartIdeal i ⊔ chartIdeal 2) := by
  intro hEq
  refine zxTwoNotMemInfSup ?_
  have hins : ({0, 1} : Finset (Fin 3)) = insert 0 {1} := rfl
  rw [hins, Finset.iInf_insert, Finset.iInf_singleton, Finset.iInf_insert,
    Finset.iInf_singleton] at hEq
  simp only [chartIdeal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hEq
  rw [hEq]
  exact zxTwoMemSup

/-- **`ℤ[X]` is not arithmetical**: some localization at a prime has
incomparable ideals.  This is read off from the characterization of distributive
ideal lattices, no localization has to be computed by hand. -/
theorem zxNotPreValuationRingLocalization :
    ¬ ∀ (P : Ideal ℤ[X]) [P.IsPrime], PreValuationRing (Localization.AtPrime P) := fun h =>
  zxNotSupInfLe (Ideal.sup_inf_le_iff_preValuationRing_localization.mpr h)

/-- A Noetherian domain therefore need not satisfy the patching law: the base
here is an integral domain (and Noetherian), unlike the square-zero
counterexample of `FamilyPatchingObstruction`. -/
theorem zxIsDomain : IsDomain ℤ[X] := inferInstance

/-- …and it is Noetherian. -/
theorem zxIsNoetherian : IsNoetherianRing ℤ[X] := inferInstance

end PolynomialChartPatchingObstruction

end VasiuICM
