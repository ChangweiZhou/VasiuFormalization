import RequestProject.Verified.AffineEtaleLocus
import RequestProject.Verified.VerticalHeightOne
import RequestProject.Conditional.EtaleAwayBaseChange
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The finite raw local cover at a base prime

This file formalizes the raw semilocal algebra needed at a vertical base prime.
It is the base-prime localization `Aₚ ⊗[A] B`, never a selected branch `B_q`.
-/

open scoped TensorProduct

namespace VasiuICM.Verified

noncomputable section

/-- **Raw local cover at a base prime.**  This is the finite semilocal algebra
`Aₚ ⊗[A] B` corresponding to localization of the whole cover by `A \ p` in the
source's terminal raw-stage argument. -/
abbrev RawLocalCoverAtPrime
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] :=
  TensorProduct A (Localization.AtPrime p) B

/-- **Canonical map from `Aₚ` to localization of `B` by `A \ p`.** -/
noncomputable def rawLocalLocalizationMap
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] :
    Localization.AtPrime p →+*
      Localization (p.primeCompl.map (algebraMap A B)) :=
  @IsLocalization.lift A _ p.primeCompl (Localization.AtPrime p) _ _
    (Localization (p.primeCompl.map (algebraMap A B))) _ _
    ((algebraMap B _).comp (algebraMap A B)) (fun y =>
      IsLocalization.map_units _
        (⟨algebraMap A B y.1, Submonoid.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩ :
          p.primeCompl.map (algebraMap A B)))

/-- **Standard tensor/localization comparison used by the raw local cover.**
This narrow package records only the universal-property equivalence between
base change to `Aₚ` and localization of `B` by the image of `A \ p`. -/
structure TensorLocalizationComparisonPackage where
  comparison :
    ∀ {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
      (p : Ideal A) [p.IsPrime],
      let M := p.primeCompl.map (algebraMap A B)
      letI : Algebra (Localization.AtPrime p) (Localization M) :=
        (rawLocalLocalizationMap p).toAlgebra
      { e : RawLocalCoverAtPrime A B p ≃ₐ[Localization.AtPrime p] Localization M //
        ∀ (x : Localization.AtPrime p) (b : B),
          e (x ⊗ₜ[A] b) = algebraMap (Localization.AtPrime p) (Localization M) x *
            algebraMap B (Localization M) b }

/-- **Raw local cover equals localization of the entire cover.**  This is the
comparison `Aₚ ⊗[A] B ≃ B[(A \ p)⁻¹]`; no prime of `B` is selected. -/
noncomputable def rawLocalCover_equiv_localization
    (P : TensorLocalizationComparisonPackage)
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] :
    let M := p.primeCompl.map (algebraMap A B)
    letI : Algebra (Localization.AtPrime p) (Localization M) :=
      (rawLocalLocalizationMap p).toAlgebra
    RawLocalCoverAtPrime A B p ≃ₐ[Localization.AtPrime p] Localization M :=
  (P.comparison p).1

/-- **Pure-tensor formula for the raw-localization comparison.** -/
theorem rawLocalCover_equiv_localization_tmul
    (P : TensorLocalizationComparisonPackage)
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (x : Localization.AtPrime p) (b : B) :
    letI : Algebra (Localization.AtPrime p)
        (Localization (p.primeCompl.map (algebraMap A B))) :=
      (rawLocalLocalizationMap p).toAlgebra
    (rawLocalCover_equiv_localization P p) (x ⊗ₜ[A] b) =
      algebraMap (Localization.AtPrime p)
        (Localization (p.primeCompl.map (algebraMap A B))) x *
      algebraMap B (Localization (p.primeCompl.map (algebraMap A B))) b := by
  exact (P.comparison p).2 x b

/-- **Algebra-map formula for the raw-localization comparison.** -/
theorem rawLocalCover_equiv_localization_algebraMap
    (P : TensorLocalizationComparisonPackage)
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (x : Localization.AtPrime p) :
    letI : Algebra (Localization.AtPrime p)
        (Localization (p.primeCompl.map (algebraMap A B))) :=
      (rawLocalLocalizationMap p).toAlgebra
    (rawLocalCover_equiv_localization P p)
        (algebraMap (Localization.AtPrime p) (RawLocalCoverAtPrime A B p) x) =
      algebraMap (Localization.AtPrime p)
        (Localization (p.primeCompl.map (algebraMap A B))) x := by
  letI : Algebra (Localization.AtPrime p)
      (Localization (p.primeCompl.map (algebraMap A B))) :=
    (rawLocalLocalizationMap p).toAlgebra
  exact (rawLocalCover_equiv_localization P p).commutes x

/-- **Finiteness of the raw local cover.**  Module-finiteness of `A → B`
persists under the base change `A → Aₚ`. -/
theorem rawLocalCover_moduleFinite
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] [Module.Finite A B] :
    Module.Finite (Localization.AtPrime p) (RawLocalCoverAtPrime A B p) := by
  infer_instance

/-- **Finite presentation of the raw local cover.**  Finite presentation
persists under base change.  Notice that module-finiteness alone over an
arbitrary non-noetherian base does not imply finite presentation, so the honest
hypothesis is finite presentation of the global cover. -/
theorem rawLocalCover_finitePresentation
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] [Algebra.FinitePresentation A B] :
    Algebra.FinitePresentation (Localization.AtPrime p)
      (RawLocalCoverAtPrime A B p) := by
  infer_instance

/-- **Pointwise generic étaleness gives étaleness after inversion.**  The target
uniformizer is written through `A → B`, as required by `Localization.awayMap`;
the scalar-tower law identifies it with the direct image through `V → B`. -/
theorem etaleAway_of_genericallyEtale
    {V A B : Type*}
    [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B]
    [Algebra.FinitePresentation A B]
    (π : V)
    (hGen : GenericallyEtaleAwayUniformizer V A B π) :
    let aπ := algebraMap V A π
    letI : Algebra (Localization.Away aπ)
      (Localization.Away (algebraMap A B aπ)) :=
        (Localization.awayMap (algebraMap A B) aπ).toAlgebra
    Algebra.Etale (Localization.Away aπ)
      (Localization.Away (algebraMap A B aπ)) := by
  let aπ := algebraMap V A π
  let bπ := algebraMap A B aπ
  letI : Algebra (Localization.Away aπ) (Localization.Away bπ) :=
    (Localization.awayMap (algebraMap A B) aπ).toAlgebra
  have hsub : (PrimeSpectrum.basicOpen bπ : Set (PrimeSpectrum B)) ⊆ Algebra.etaleLocus A B := by
    intro q hq
    apply hGen q.asIdeal
    rw [IsScalarTower.algebraMap_apply V A B π]
    simpa [PrimeSpectrum.mem_basicOpen] using! hq
  have hf : Algebra.FormallyEtale A (Localization.Away bπ) :=
    Algebra.basicOpen_subset_etaleLocus_iff.mp hsub
  letI : Algebra.FormallyEtale A (Localization.Away bπ) := hf
  letI : IsScalarTower A (Localization.Away aπ) (Localization.Away bπ) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap B (Localization.Away bπ) (algebraMap A B x) = _
      change _ = (IsLocalization.Away.map _ _ (algebraMap A B) aπ) (algebraMap A (Localization.Away aπ) x)
      rw [IsLocalization.Away.map, IsLocalization.map_eq]
  have hf' : Algebra.FormallyEtale (Localization.Away aπ) (Localization.Away bπ) :=
    Algebra.FormallyEtale.localization_base (Submonoid.powers aπ)
  haveI : Algebra.FinitePresentation A (Localization.Away bπ) :=
    haveI : Algebra.FinitePresentation B (Localization.Away bπ) :=
      IsLocalization.Away.finitePresentation bπ
    Algebra.FinitePresentation.trans A B _
  haveI : Algebra.FiniteType A (Localization.Away aπ) :=
    haveI : Algebra.FinitePresentation A (Localization.Away aπ) :=
      IsLocalization.Away.finitePresentation aπ
    inferInstance
  have hfp : Algebra.FinitePresentation (Localization.Away aπ) (Localization.Away bπ) :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation A _ _
  exact ⟨hf', hfp⟩

/-- **Global generic étaleness gives generic étaleness of the raw local cover.**
This is the global-to-local chain for the finite semilocal object `Aₚ ⊗[A] B`.
The global generic étaleness is first converted to actual étaleness after
inversion by `etaleAway_of_genericallyEtale`, then base-changed along the
base-prime localization `A → Aₚ` by the generic theorem
`EtaleAwayFromUniformizer.baseChange` (away localization commutes with tensor
base change).  The conclusion is phrased through the unified predicate
`EtaleAwayFromUniformizer` for the canonical `Aₚ`-algebra structure on
`RawLocalCoverAtPrime A B p = Aₚ ⊗[A] B`; no explicit localization induction is
needed. -/
theorem rawLocalCover_etaleAway_of_globalGenericEtale
    {V A B : Type*}
    [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B]
    (π : V) (p : Ideal A) [p.IsPrime]
    [Algebra.FinitePresentation A B]
    (hGen : GenericallyEtaleAwayUniformizer V A B π) :
    VasiuICM.Conditional.EtaleAwayFromUniformizer (Localization.AtPrime p)
      (RawLocalCoverAtPrime A B p)
      (algebraMap V (Localization.AtPrime p) π) := by
  have hGlobal : VasiuICM.Conditional.EtaleAwayFromUniformizer A B (algebraMap V A π) :=
    etaleAway_of_genericallyEtale π hGen
  have hbc := VasiuICM.Conditional.EtaleAwayFromUniformizer.baseChange
    (A := A) (A' := Localization.AtPrime p) (B := B) (algebraMap V A π) hGlobal
  rw [IsScalarTower.algebraMap_apply V A (Localization.AtPrime p) π]
  exact hbc

end

end VasiuICM.Verified
