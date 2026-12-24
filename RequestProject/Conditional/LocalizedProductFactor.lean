import RequestProject.Conditional.GenuineEtaleProductFactor
import RequestProject.Conditional.RelativeAdjacentBridge

/-!
# Localization of raw product decompositions and selected-factor étaleness

This file formalizes the product-localization step in the completed local
argument.  It uses the actual decomposition of each raw semilocal stage and the
actual index selected by its section.
-/

namespace VasiuICM.Conditional

noncomputable section

universe u v w uB uC

/-- **Finite-product localization, atomic standard input.**  This package states
only that localization at a diagonal element commutes with one finite product.
It contains no tower stage, selected factor, or étaleness conclusion. -/
structure FiniteProductLocalizationPackage
    (R : Type u) (ι : Type v) (F : ι → Type w)
    [CommRing R] [Fintype ι] [∀ j, CommRing (F j)]
    [∀ j, Algebra R (F j)] (π : R) where
  /-- The canonical finite-product localization equivalence. -/
  localizationEquiv :
    letI : Algebra (Localization.Away π)
        (Localization.Away (algebraMap R (∀ j, F j) π)) :=
      (Localization.awayMap (algebraMap R (∀ j, F j)) π).toAlgebra
    letI : ∀ j, Algebra (Localization.Away π)
        (Localization.Away (algebraMap R (F j) π)) := fun j =>
      (Localization.awayMap (algebraMap R (F j)) π).toAlgebra
    Localization.Away (algebraMap R (∀ j, F j) π) ≃ₐ[Localization.Away π]
      (∀ j, Localization.Away (algebraMap R (F j) π))
  /-- On an original product element, the equivalence is coordinatewise. -/
  localizationEquiv_algebraMap :
    letI : Algebra (Localization.Away π)
        (Localization.Away (algebraMap R (∀ j, F j) π)) :=
      (Localization.awayMap (algebraMap R (∀ j, F j)) π).toAlgebra
    letI : ∀ j, Algebra (Localization.Away π)
        (Localization.Away (algebraMap R (F j) π)) := fun j =>
      (Localization.awayMap (algebraMap R (F j)) π).toAlgebra
    ∀ (x : ∀ j, F j) (j : ι),
      localizationEquiv
          (algebraMap (∀ j, F j)
            (Localization.Away (algebraMap R (∀ j, F j) π)) x) j =
        algebraMap (F j) (Localization.Away (algebraMap R (F j) π)) (x j)

/-
The algebra structure induced by `Localization.awayMap` is compatible with
the original base algebra map.
-/
theorem awayMap_algebraMap_compat
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
    (π : R) (r : R) :
    letI : Algebra (Localization.Away π)
        (Localization.Away (algebraMap R B π)) :=
      (Localization.awayMap (algebraMap R B) π).toAlgebra
    algebraMap R (Localization.Away (algebraMap R B π)) r =
      algebraMap (Localization.Away π)
        (Localization.Away (algebraMap R B π))
        (algebraMap R (Localization.Away π) r) := by
  erw [ IsLocalization.lift_eq ];
  rfl

/-
**Localization transported through an algebra equivalence.**  This is the
canonical map induced by `e`; its inverse is the canonical map induced by
`e.symm`.
-/
noncomputable def localization_pi_equiv_of_algEquiv
    {R : Type u} {B : Type uB} {C : Type uC} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (e : B ≃ₐ[R] C) (π : R) :
    letI : Algebra (Localization.Away π)
        (Localization.Away (algebraMap R B π)) :=
      (Localization.awayMap (algebraMap R B) π).toAlgebra
    letI : Algebra (Localization.Away π)
        (Localization.Away (algebraMap R C π)) :=
      (Localization.awayMap (algebraMap R C) π).toAlgebra
    Localization.Away (algebraMap R B π) ≃ₐ[Localization.Away π]
      Localization.Away (algebraMap R C π) := by
  letI : Algebra (Localization.Away π)
      (Localization.Away (algebraMap R B π)) :=
    (Localization.awayMap (algebraMap R B) π).toAlgebra
  letI : Algebra (Localization.Away π)
      (Localization.Away (algebraMap R C π)) :=
    (Localization.awayMap (algebraMap R C) π).toAlgebra
  have he : e (algebraMap R B π) = algebraMap R C π := e.commutes π
  let fR : Localization.Away (algebraMap R B π) ≃ₐ[R]
      Localization.Away (algebraMap R C π) :=
    IsLocalization.algEquivOfAlgEquiv _ _ e (by rw [Submonoid.map_powers, he])
  refine (AlgEquiv.ofCommutes (fR) (?_))
  intro x
  have hh : fR.toRingHom.comp (algebraMap (Localization.Away π)
      (Localization.Away (algebraMap R B π))) =
      algebraMap (Localization.Away π)
        (Localization.Away (algebraMap R C π)) := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers π)
    ext r
    change fR (algebraMap (Localization.Away π) _ (algebraMap R _ r)) = _
    rw [← awayMap_algebraMap_compat π r, fR.commutes,
      awayMap_algebraMap_compat π r]
    rfl
  exact DFunLike.congr_fun hh x

/-
Formula for `localization_pi_equiv_of_algEquiv` on localization fractions.
-/
theorem localization_pi_equiv_of_algEquiv_mk
    {R : Type u} {B : Type uB} {C : Type uC} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (e : B ≃ₐ[R] C) (π : R)
    (x : B) (y : Submonoid.powers (algebraMap R B π)) :
    localization_pi_equiv_of_algEquiv e π
        (IsLocalization.mk' (Localization.Away (algebraMap R B π)) x y) =
      IsLocalization.mk' (Localization.Away (algebraMap R C π)) (e x)
        (⟨e y, by
          change ∃ n : ℕ, (algebraMap R C π) ^ n = e (y : B)
          rcases y.2 with ⟨n, hn⟩
          refine ⟨n, ?_⟩
          rw [← e.commutes, ← map_pow]
          exact congrArg e hn⟩ :
          Submonoid.powers (algebraMap R C π)) := by
  unfold localization_pi_equiv_of_algEquiv;
  simp +zetaDelta at *;
  rw [ IsLocalization.map_mk' ] ; aesop

/-
Formula for `localization_pi_equiv_of_algEquiv` on the original algebra.
-/
theorem localization_pi_equiv_of_algEquiv_algebraMap
    {R : Type u} {B : Type uB} {C : Type uC} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (e : B ≃ₐ[R] C) (π : R) (x : B) :
    localization_pi_equiv_of_algEquiv e π
        (algebraMap B (Localization.Away (algebraMap R B π)) x) =
      algebraMap C (Localization.Away (algebraMap R C π)) (e x) := by
  convert localization_pi_equiv_of_algEquiv_mk e π x ⟨ 1, by simp +decide ⟩ using 1;
  · simp +decide
    exact Eq.symm (IsLocalization.mk'_one _ _)
  · simp +decide
    exact Eq.symm (IsLocalization.mk'_one _ _)

/-- **Localization of a finite product at a diagonal element.**  This exposes
exactly the canonical equivalence supplied by the atomic standard package. -/
noncomputable def localization_pi_equiv_finitePi
    {R : Type u} {ι : Type v} {F : ι → Type w}
    [CommRing R] [Fintype ι] [∀ j, CommRing (F j)]
    [∀ j, Algebra R (F j)] (π : R)
    (L : FiniteProductLocalizationPackage R ι F π) :
    letI : Algebra (Localization.Away π)
        (Localization.Away (algebraMap R (∀ j, F j) π)) :=
      (Localization.awayMap (algebraMap R (∀ j, F j)) π).toAlgebra
    letI : ∀ j, Algebra (Localization.Away π)
        (Localization.Away (algebraMap R (F j) π)) := fun j =>
      (Localization.awayMap (algebraMap R (F j)) π).toAlgebra
    Localization.Away (algebraMap R (∀ j, F j) π) ≃ₐ[Localization.Away π]
      (∀ j, Localization.Away (algebraMap R (F j) π)) :=
  L.localizationEquiv

variable {R V : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing V] [Algebra R V] [IsLocalRing V]

/-
**Localized actual raw-stage decomposition.**  This is the localization of
`T.stageDecomposition i`, followed by localization of its genuine finite
product.
-/
set_option maxHeartbeats 800000 in
noncomputable def localizedStageDecomposition
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) (π : R)
    (L : letI := T.stageCommRing i; letI := T.stageAlgebra i
      let P := T.stageDecomposition i
      letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      FiniteProductLocalizationPackage R P.Index P.Factor π) :
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    letI := P.indexFintype
    letI := fun j => P.factor_commRing j
    letI := fun j => P.factor_algebra j
    letI : Algebra (Localization.Away π)
        (Localization.Away (algebraMap R (T.SemilocalStage i) π)) :=
      (Localization.awayMap (algebraMap R (T.SemilocalStage i)) π).toAlgebra
    letI : ∀ j, Algebra (Localization.Away π)
        (Localization.Away (algebraMap R (P.Factor j) π)) := fun j =>
      (Localization.awayMap (algebraMap R (P.Factor j)) π).toAlgebra
    Localization.Away (algebraMap R (T.SemilocalStage i) π) ≃ₐ[Localization.Away π]
      (∀ j, Localization.Away (algebraMap R (P.Factor j) π)) := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  let P := T.stageDecomposition i
  letI := P.indexFintype
  letI := fun j => P.factor_commRing j
  letI := fun j => P.factor_algebra j
  letI : Algebra (Localization.Away π)
      (Localization.Away (algebraMap R (T.SemilocalStage i) π)) :=
    (Localization.awayMap (algebraMap R (T.SemilocalStage i)) π).toAlgebra
  letI : ∀ j, Algebra (Localization.Away π)
      (Localization.Away (algebraMap R (P.Factor j) π)) := fun j =>
    (Localization.awayMap (algebraMap R (P.Factor j)) π).toAlgebra
  letI : Algebra (Localization.Away π)
      (Localization.Away (algebraMap R (∀ j, P.Factor j) π)) :=
    (Localization.awayMap (algebraMap R (∀ j, P.Factor j)) π).toAlgebra
  exact (localization_pi_equiv_of_algEquiv P.decomposition π).trans
    (localization_pi_equiv_finitePi π L)

/-
The localized decomposition's selected component is the localized image
under the actual selected factor projection.
-/
theorem localizedStageDecomposition_selectedComponent
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) (π : R)
    (L : letI := T.stageCommRing i; letI := T.stageAlgebra i
      let P := T.stageDecomposition i
      letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      FiniteProductLocalizationPackage R P.Index P.Factor π)
    (x : T.SemilocalStage i) :
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.indexFintype
    letI := fun k => P.factor_commRing k
    letI := fun k => P.factor_algebra k
    (localizedStageDecomposition T i π L
      (algebraMap (T.SemilocalStage i)
        (Localization.Away (algebraMap R (T.SemilocalStage i) π)) x)) j =
      algebraMap (P.Factor j) (Localization.Away (algebraMap R (P.Factor j) π))
        (P.factorProjection j x) := by
  unfold localizedStageDecomposition;
  simp +decide [ localization_pi_equiv_of_algEquiv_algebraMap, Localization.Away ];
  convert L.localizationEquiv_algebraMap _ _ using 1
  -- Mathlib v4.31: `convert` leaves definitional goals.
  all_goals try with_unfolding_all rfl

/-- A genuine localized product factor of an étale algebra is étale. -/
theorem etaleAway_factor_of_localizedEquiv
    {C : Type v} [CommRing C] [Algebra R C]
    {ι : Type w} [Finite ι] {F : ι → Type*}
    [∀ j, CommRing (F j)] [∀ j, Algebra R (F j)] (π : R)
    (e : letI := (Localization.awayMap (algebraMap R C) π).toAlgebra
      letI := fun j =>
        (Localization.awayMap (algebraMap R (F j)) π).toAlgebra
      Localization.Away (algebraMap R C π) ≃ₐ[Localization.Away π]
        (∀ j, Localization.Away (algebraMap R (F j) π)))
    (E : letI := fun j =>
        (Localization.awayMap (algebraMap R (F j)) π).toAlgebra
      FiniteProductEtaleFactorPackage (Localization.Away π) ι
        (fun j => Localization.Away (algebraMap R (F j) π)))
    (hC : EtaleAwayFromUniformizer R C π) (j : ι) :
    EtaleAwayFromUniformizer R (F j) π := by
  letI : Algebra (Localization.Away π)
      (Localization.Away (algebraMap R C π)) :=
    (Localization.awayMap (algebraMap R C) π).toAlgebra
  letI : ∀ k, Algebra (Localization.Away π)
      (Localization.Away (algebraMap R (F k) π)) := fun k =>
    (Localization.awayMap (algebraMap R (F k)) π).toAlgebra
  exact Algebra.Etale.factor_of_pi_equiv E e hC j

/-- **Selected-factor étaleness from an actual decomposition.**  Étaleness
away from `π` passes to the genuine component selected by the supplied section.
This theorem is instantiated with `T.stageDecomposition i` and `T.stageSection i`
for raw completed stages. -/
theorem etaleAway_selectedFactor_of_decomposition
    {C : Type v} [CommRing C] [Algebra R C]
    (P : HenselianFiniteAlgebraDecomposition R C) {W : Type*}
    [CommRing W] [IsLocalRing W] [Algebra R W] (sec : C →ₐ[R] W) (π : R)
    (e : letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      letI := (Localization.awayMap (algebraMap R C) π).toAlgebra
      letI := fun j =>
        (Localization.awayMap (algebraMap R (P.Factor j)) π).toAlgebra
      Localization.Away (algebraMap R C π) ≃ₐ[Localization.Away π]
        (∀ j, Localization.Away (algebraMap R (P.Factor j) π)))
    (E : letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      letI := fun j =>
        (Localization.awayMap (algebraMap R (P.Factor j)) π).toAlgebra
      FiniteProductEtaleFactorPackage (Localization.Away π) P.Index
        (fun j => Localization.Away (algebraMap R (P.Factor j) π)))
    (hC : EtaleAwayFromUniformizer R C π) :
    let j := selectedFactorIndex (P := P) sec
    letI := P.factor_commRing j
    letI := P.factor_algebra j
    EtaleAwayFromUniformizer R (P.Factor j) π := by
  letI := P.indexFintype
  letI := fun j => P.factor_commRing j
  letI := fun j => P.factor_algebra j
  exact etaleAway_factor_of_localizedEquiv (F := P.Factor) π e E hC
    (selectedFactorIndex (P := P) sec)

/-- Small use test for the selected-factor theorem. -/
theorem etaleAway_selectedFactor_of_decomposition_test
    {C : Type v} [CommRing C] [Algebra R C]
    (P : HenselianFiniteAlgebraDecomposition R C) {W : Type*}
    [CommRing W] [IsLocalRing W] [Algebra R W] (sec : C →ₐ[R] W) (π : R)
    (e : letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      letI := (Localization.awayMap (algebraMap R C) π).toAlgebra
      letI := fun j =>
        (Localization.awayMap (algebraMap R (P.Factor j)) π).toAlgebra
      Localization.Away (algebraMap R C π) ≃ₐ[Localization.Away π]
        (∀ j, Localization.Away (algebraMap R (P.Factor j) π)))
    (E : letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      letI := fun j =>
        (Localization.awayMap (algebraMap R (P.Factor j)) π).toAlgebra
      FiniteProductEtaleFactorPackage (Localization.Away π) P.Index
        (fun j => Localization.Away (algebraMap R (P.Factor j) π)))
    (hC : EtaleAwayFromUniformizer R C π) :
    let j := selectedFactorIndex (P := P) sec
    letI := P.factor_commRing j
    letI := P.factor_algebra j
    EtaleAwayFromUniformizer R (P.Factor j) π :=
  etaleAway_selectedFactor_of_decomposition P sec π e E hC

end

end VasiuICM.Conditional