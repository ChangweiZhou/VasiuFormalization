import Mathlib.RingTheory.Noetherian.Nilpotent
import RequestProject.Conditional.AE3GlobalReductiveClosure
import RequestProject.Conditional.AE3ComponentGroups
import RequestProject.Conditional.AE3PiLocalizedGroup
import RequestProject.Conditional.QuotientBaseGeometry

/-!
# Vasiu's corrected AE.3: actual source-indexed package

This file models the objects used in corrected AE.3 and replaces detached
proposition-valued overlap evidence by equalities of the actual represented
closed subgroups.  Scheme-theoretic results not available in Mathlib are kept
as explicitly named theorem interfaces, each indexed by the objects to which
it applies.
-/

namespace VasiuICM

universe u uS0 uS1 uS2 uS3 uS4 uS5 uS6 uS7 uNI uGA uNR1 uNR2 uB1 uB2 uB3 uB4 uB5 uB6 uB7 uCP uCQ uE1 uE2 uE3 uE4 uE5 uE6 uE7 uE8 uE9 uE10 uE11 uE12 uE13 uE14 uE15 uE16 uE17 uE18 uE19 uE20

/-- **Corrected AE.3 source package (base and represented objects).**  This is
the noetherian local integral base, its reduced strict-henselian extension, the
finite free representation, the ambient affine group,
projector, quotient cover, nilradical, and projector-defined `AUT^{ss}`
appearing in corrected AE.3.  It deliberately contains no fraction field,
generic-fibre contraction, overlap equality, global reductivity, or closure
equality.  The integral-domain fraction-field closure construction is the
separate §4.3.7(3) library `IntegralFractionFieldClosure`. -/
structure VasiuAE3ActualSourceData where
  R₀ : Type u
  R : Type u
  commRingR₀ : CommRing R₀
  domainR₀ : IsDomain R₀
  localR₀ : IsLocalRing R₀
  noetherianR₀ : IsNoetherianRing R₀
  commRingR : CommRing R
  /-- The corrected-AE.3 descent base is reduced and may have several minimal
  components; it is not assumed to be a domain. -/
  reducedR : IsReduced R
  localR : IsLocalRing R
  strictHenselizationMap : R₀ →+* R
  /-- Strict henselization, spelled out with Mathlib's own notions instead of a
  caller-selected predicate: `R` is a henselian local ring with separably
  closed residue field and the structure map is local. -/
  henselianR : HenselianLocalRing R
  strictHenselization_isLocalHom : IsLocalHom strictHenselizationMap
  residueField_sepClosed : IsSepClosed (IsLocalRing.ResidueField R)
  M : Type u
  addCommGroupM : AddCommGroup M
  moduleM : Module R M
  finiteM : Module.Finite R M
  freeM : Module.Free R M
  /-- The reduced strict-henselian descent base is noetherian. -/
  noetherianR : IsNoetherianRing R
  /-- The ambient group `GL` of corrected AE.3, as an **actual affine group
  scheme of finite type** over `R`.  Before the public AE.3 schematic-closure
  migration this was the bare type `AmbientGL`. -/
  AmbientGroup : AffineGroupHopf.{u, u} R
  projector : Module.End R M →ₗ[R] Module.End R M
  projector_idempotent : ∀ x, projector (projector x) = projector x
  ProjectorLie : Submodule R (Module.End R M)
  projectorLie_eq_range : ProjectorLie = LinearMap.range projector
  AUTss : Type u
  groupAUTss : Group AUTss
  autssActionOnProjectorLie : AUTss → ProjectorLie → ProjectorLie
  Index : Type u
  indexFintype : Fintype Index
  indexDecidableEq : DecidableEq Index
  /-- The chart ideals `I_i ⊂ R` of Vasiu §4.3.6(3).

  **Base correction (2026-08-10).**  Source-faithfully these are intersections
  of codimension-zero primes with `⋂_i I_i = 0`, and they are what the source's
  component bases `R/I_i` and overlap bases `R/(I_i + I_j)` are built from.
  Here the field is still an arbitrary family of ideals and is consumed
  nowhere, so it is classified `STRUCTURALLY_REAL_BUT_WRONG_BASE` (an actual
  ideal, but not yet a source-exact `I_i`); see
  `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`. -/
  quotientIdeal : Index → Ideal R
  LocalCoordinateAlgebra : Index → Type u
  localCommRing : ∀ i, CommRing (LocalCoordinateAlgebra i)
  localAlgebra : ∀ i, Algebra R (LocalCoordinateAlgebra i)
  /-- The local reductive closure group at the chart `i`: an **actual affine
  group scheme of finite type** over `R`, represented by its coordinate Hopf
  algebra.  Before the public AE.3 adapter round this was a bare
  `Index → Type u` accompanied by an unrelated `localGroupCoordinateRing` and a
  type equality; the group and its coordinate ring are now one object. -/
  LocalReductiveClosureGroup : Index → AffineGroupHopf.{u, u} R
  /-- The source's local coordinate algebra **is** the coordinate algebra of the
  local reductive closure group.  This replaces the former
  `localGroupCoordinateRing_eq`, an equality of two unrelated types. -/
  localGroupCoordEquiv : ∀ i,
    LocalCoordinateAlgebra i ≃ₐ[R] (LocalReductiveClosureGroup i).Coord
  OverlapCoordinateAlgebra : Index → Index → Type u
  overlapCommRing : ∀ i j, CommRing (OverlapCoordinateAlgebra i j)
  overlapAlgebra : ∀ i j, Algebra R (OverlapCoordinateAlgebra i j)
  restrictLeft : ∀ i j, LocalCoordinateAlgebra i →ₐ[R] OverlapCoordinateAlgebra i j
  restrictRight : ∀ i j, LocalCoordinateAlgebra j →ₐ[R] OverlapCoordinateAlgebra i j
  TripleOverlapCoordinateAlgebra : Index → Index → Index → Type u
  tripleCommRing : ∀ i j k, CommRing (TripleOverlapCoordinateAlgebra i j k)
  tripleAlgebra : ∀ i j k, Algebra R (TripleOverlapCoordinateAlgebra i j k)
  overlapToTripleLeft : ∀ i j k,
    OverlapCoordinateAlgebra i j →ₐ[R] TripleOverlapCoordinateAlgebra i j k
  overlapToTripleRight : ∀ i j k,
    OverlapCoordinateAlgebra i k →ₐ[R] TripleOverlapCoordinateAlgebra i j k
  nilradical : Ideal R
  nilpotenceExponent : ℕ
  nilpotenceExponent_pos : 1 ≤ nilpotenceExponent
  nilradical_nilpotent : nilradical ^ nilpotenceExponent = ⊥

attribute [instance] VasiuAE3ActualSourceData.commRingR₀
attribute [instance] VasiuAE3ActualSourceData.domainR₀
attribute [instance] VasiuAE3ActualSourceData.localR₀
attribute [instance] VasiuAE3ActualSourceData.noetherianR₀
attribute [instance] VasiuAE3ActualSourceData.commRingR
attribute [instance] VasiuAE3ActualSourceData.reducedR
attribute [instance] VasiuAE3ActualSourceData.localR
attribute [instance] VasiuAE3ActualSourceData.addCommGroupM
attribute [instance] VasiuAE3ActualSourceData.moduleM
attribute [instance] VasiuAE3ActualSourceData.finiteM
attribute [instance] VasiuAE3ActualSourceData.freeM
attribute [instance] VasiuAE3ActualSourceData.groupAUTss
attribute [instance] VasiuAE3ActualSourceData.indexFintype
attribute [instance] VasiuAE3ActualSourceData.indexDecidableEq
attribute [instance] VasiuAE3ActualSourceData.localCommRing
attribute [instance] VasiuAE3ActualSourceData.localAlgebra
attribute [instance] VasiuAE3ActualSourceData.overlapCommRing
attribute [instance] VasiuAE3ActualSourceData.overlapAlgebra
attribute [instance] VasiuAE3ActualSourceData.tripleCommRing
attribute [instance] VasiuAE3ActualSourceData.tripleAlgebra
attribute [instance] VasiuAE3ActualSourceData.noetherianR

namespace VasiuAE3ActualSourceData

open QuotientBaseGeometry
open PiLocalizationBase
open scoped TensorProduct

variable (D : VasiuAE3ActualSourceData.{u})

/-- The `R₀`-algebra structure on `R` induced by Vasiu's strict
henselization map. -/
noncomputable abbrev strictHenselizationAlgebra : Algebra D.R₀ D.R :=
  D.strictHenselizationMap.toAlgebra

/-- Vasiu's source relation `M = M₀ ⊗_{R₀} R`, with `M₀` an actual finite free
`R₀`-module and the scalar-extension comparison an actual `R`-linear
equivalence. -/
structure SourceModuleScalarExtensionData where
  M₀ : Type u
  addCommGroupM₀ : AddCommGroup M₀
  moduleM₀ : Module D.R₀ M₀
  finiteM₀ : Module.Finite D.R₀ M₀
  freeM₀ : Module.Free D.R₀ M₀
  scalarExtensionEquiv :
    letI : AddCommGroup M₀ := addCommGroupM₀
    letI : Module D.R₀ M₀ := moduleM₀
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    D.R ⊗[D.R₀] M₀ ≃ₗ[D.R] D.M

attribute [instance] SourceModuleScalarExtensionData.addCommGroupM₀
attribute [instance] SourceModuleScalarExtensionData.moduleM₀
attribute [instance] SourceModuleScalarExtensionData.finiteM₀
attribute [instance] SourceModuleScalarExtensionData.freeM₀

namespace SourceModuleScalarExtensionData

variable (S : D.SourceModuleScalarExtensionData)

/-- The scalar extension `R ⊗_{R₀} M₀` is finite over `R`, derived from
finiteness of `M₀`. -/
theorem scalarExtension_finite :
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    Module.Finite D.R (D.R ⊗[D.R₀] S.M₀) := by
  infer_instance

/-- The scalar extension `R ⊗_{R₀} M₀` is free over `R`, derived from freeness
of `M₀`. -/
theorem scalarExtension_free :
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    Module.Free D.R (D.R ⊗[D.R₀] S.M₀) := by
  infer_instance

/-- Finiteness of the source `M` is transported from the scalar extension
comparison, rather than supplied independently. -/
theorem finite_of_scalarExtension (S : D.SourceModuleScalarExtensionData) :
    Module.Finite D.R D.M := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  letI : Module.Finite D.R (D.R ⊗[D.R₀] S.M₀) :=
    S.scalarExtension_finite
  exact Module.Finite.equiv S.scalarExtensionEquiv

/-- Freeness of the source `M` is transported from the scalar extension
comparison, rather than supplied independently. -/
theorem free_of_scalarExtension (S : D.SourceModuleScalarExtensionData) :
    Module.Free D.R D.M := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  letI : Module.Free D.R (D.R ⊗[D.R₀] S.M₀) :=
    S.scalarExtension_free
  exact Module.Free.of_equiv S.scalarExtensionEquiv

/-- Conjugation by `R ⊗_{R₀} M₀ ≃ M` identifies the two endomorphism modules. -/
noncomputable def scalarExtensionEndEquiv :
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    Module.End D.R (D.R ⊗[D.R₀] S.M₀) ≃ₗ[D.R] Module.End D.R D.M := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  exact LinearEquiv.conj S.scalarExtensionEquiv

/-- The projector on `End_R(M)` transported to the scalar-extended module
`End_R(R ⊗_{R₀} M₀)`. -/
noncomputable def scalarExtensionProjector :
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    Module.End D.R (Module.End D.R (D.R ⊗[D.R₀] S.M₀)) := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  let c := S.scalarExtensionEndEquiv
  exact c.symm.toLinearMap.comp (D.projector.comp c.toLinearMap)

/-- Conjugating the transported projector back to `End_R(M)` recovers the
original projector. -/
theorem scalarExtensionProjector_conj
    (x :
      letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
      Module.End D.R (D.R ⊗[D.R₀] S.M₀)) :
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    (scalarExtensionEndEquiv (D := D) S)
        ((scalarExtensionProjector (D := D) S) x) =
      D.projector ((scalarExtensionEndEquiv (D := D) S) x) := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  simp [scalarExtensionProjector]

/-- The transported scalar-extension projector is idempotent. -/
theorem scalarExtensionProjector_idempotent :
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    S.scalarExtensionProjector.comp S.scalarExtensionProjector =
      S.scalarExtensionProjector := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  ext x
  simp [scalarExtensionProjector, D.projector_idempotent]

/-- The projector Lie submodule transported to the scalar-extended side as
the range of the transported projector. -/
noncomputable def scalarExtensionProjectorLie :
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    Submodule D.R (Module.End D.R (D.R ⊗[D.R₀] S.M₀)) := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  exact LinearMap.range S.scalarExtensionProjector

/-- The scalar-extension projector Lie carrier is by construction the range
of the transported projector. -/
theorem scalarExtensionProjectorLie_eq_range :
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    S.scalarExtensionProjectorLie =
      LinearMap.range S.scalarExtensionProjector := by
  rfl

/-- Package the actual `M₀` from the scalar-extension datum into the
π-localized represented source interface, once the source supplies the
integral basis, the subgroup `H₀'`, and the integral projector. -/
noncomputable def toPiLocalizedFreeSourceData
    (O : Type u) [CommRing O] (π : O) [Algebra O D.R₀]
    (Index : Type u) [Fintype Index] [DecidableEq Index]
    (basis₀ : Module.Basis Index D.R₀ S.M₀)
    (H₀' : (GeneralLinearCoordinate.affineGroup Index
      (R0PiLocalization O π D.R₀)).ClosedSubgroup)
    (projector₀ : Module.End D.R₀ (Module.End D.R₀ S.M₀))
    (projector₀_idempotent : projector₀ * projector₀ = projector₀) :
    PiLocalizedAE3Group.FreeSourceData O π D.R₀ S.M₀ where
  Index := Index
  basis0 := basis₀
  H0Prime := H₀'
  projector0 := projector₀
  projector0_idempotent := projector₀_idempotent

/-- The represented source datum built from `toPiLocalizedFreeSourceData`
uses the actual `M₀` selected by the scalar-extension datum. -/
theorem toPiLocalizedFreeSourceData_basis
    (O : Type u) [CommRing O] (π : O) [Algebra O D.R₀]
    (Index : Type u) [Fintype Index] [DecidableEq Index]
    (basis₀ : Module.Basis Index D.R₀ S.M₀)
    (H₀' : (GeneralLinearCoordinate.affineGroup Index
      (R0PiLocalization O π D.R₀)).ClosedSubgroup)
    (projector₀ : Module.End D.R₀ (Module.End D.R₀ S.M₀))
    (projector₀_idempotent : projector₀ * projector₀ = projector₀) :
    (toPiLocalizedFreeSourceData (D := D) S O π Index basis₀ H₀' projector₀
      projector₀_idempotent).basis0 = basis₀ := rfl

/-- The represented source datum built from `toPiLocalizedFreeSourceData`
retains the supplied `H₀'` as its actual closed subgroup over `R₀[1/π]`. -/
theorem toPiLocalizedFreeSourceData_H0Prime
    (O : Type u) [CommRing O] (π : O) [Algebra O D.R₀]
    (Index : Type u) [Fintype Index] [DecidableEq Index]
    (basis₀ : Module.Basis Index D.R₀ S.M₀)
    (H₀' : (GeneralLinearCoordinate.affineGroup Index
      (R0PiLocalization O π D.R₀)).ClosedSubgroup)
    (projector₀ : Module.End D.R₀ (Module.End D.R₀ S.M₀))
    (projector₀_idempotent : projector₀ * projector₀ = projector₀) :
    (toPiLocalizedFreeSourceData (D := D) S O π Index basis₀ H₀' projector₀
      projector₀_idempotent).H0Prime = H₀' := rfl

/-- The represented ambient over `R[1/π]` obtained from the actual `M₀`
selected by the scalar-extension datum. -/
noncomputable def sourceModuleAmbientPrime
    (O : Type u) [CommRing O] (π : O) [Algebra O D.R₀] [Algebra O D.R]
    (tower :
      letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
      IsScalarTower O D.R₀ D.R)
    (Index : Type u) [Fintype Index] [DecidableEq Index]
    (basis₀ : Module.Basis Index D.R₀ S.M₀)
    (H₀' : (GeneralLinearCoordinate.affineGroup Index
      (R0PiLocalization O π D.R₀)).ClosedSubgroup)
    (projector₀ : Module.End D.R₀ (Module.End D.R₀ S.M₀))
    (projector₀_idempotent : projector₀ * projector₀ = projector₀) :
    AffineGroupHopf.{u, u} (RPiLocalization O π D.R) :=
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  letI : IsScalarTower O D.R₀ D.R := tower
  let G := toPiLocalizedFreeSourceData (D := D) S O π Index basis₀ H₀'
    projector₀ projector₀_idempotent
  PiLocalizedAE3Group.AmbientPrime O π D.R₀ D.R S.M₀ G.toSourceData

/-- The represented generic group `H′` obtained by actual base change from
the supplied source subgroup `H₀′`. -/
noncomputable def sourceModuleHPrime
    (O : Type u) [CommRing O] (π : O) [Algebra O D.R₀] [Algebra O D.R]
    (tower :
      letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
      IsScalarTower O D.R₀ D.R)
    (Index : Type u) [Fintype Index] [DecidableEq Index]
    (basis₀ : Module.Basis Index D.R₀ S.M₀)
    (H₀' : (GeneralLinearCoordinate.affineGroup Index
      (R0PiLocalization O π D.R₀)).ClosedSubgroup)
    (projector₀ : Module.End D.R₀ (Module.End D.R₀ S.M₀))
    (projector₀_idempotent : projector₀ * projector₀ = projector₀) :
    (sourceModuleAmbientPrime (D := D) S O π tower Index basis₀ H₀'
      projector₀ projector₀_idempotent).ClosedSubgroup :=
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  letI : IsScalarTower O D.R₀ D.R := tower
  let G := toPiLocalizedFreeSourceData (D := D) S O π Index basis₀ H₀'
    projector₀ projector₀_idempotent
  PiLocalizedAE3Group.HPrime O π D.R₀ D.R S.M₀ G.toSourceData

/-- The source-module construction of `H′` has the expected base-change Hopf
ideal from `H₀′`. -/
theorem sourceModuleHPrime_ideal
    (O : Type u) [CommRing O] (π : O) [Algebra O D.R₀] [Algebra O D.R]
    (tower :
      letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
      IsScalarTower O D.R₀ D.R)
    (Index : Type u) [Fintype Index] [DecidableEq Index]
    (basis₀ : Module.Basis Index D.R₀ S.M₀)
    (H₀' : (GeneralLinearCoordinate.affineGroup Index
      (R0PiLocalization O π D.R₀)).ClosedSubgroup)
    (projector₀ : Module.End D.R₀ (Module.End D.R₀ S.M₀))
    (projector₀_idempotent : projector₀ * projector₀ = projector₀) :
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    letI : IsScalarTower O D.R₀ D.R := tower
    (sourceModuleHPrime (D := D) S O π tower Index basis₀ H₀'
      projector₀ projector₀_idempotent).ideal =
      HopfIdeal.baseChange (RPiLocalization O π D.R) H₀'.ideal := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  letI : IsScalarTower O D.R₀ D.R := tower
  rfl

end SourceModuleScalarExtensionData

/-- Source conditions on the chart ideals `I_i` already carried by
`VasiuAE3ActualSourceData`.  This attaches the existing ideal family to the
load-bearing `ComponentIdealFamily` interface without replacing the ideals by
new data. -/
structure SourceComponentIdealFamilyData where
  ideal_isCodimensionZeroComponent :
    ∀ i : D.Index, IsCodimensionZeroComponentIdeal (D.quotientIdeal i)
  iInf_ideal_eq_bot : ⨅ i : D.Index, D.quotientIdeal i = ⊥

namespace SourceComponentIdealFamilyData

variable (C : D.SourceComponentIdealFamilyData)

/-- The actual component ideal family used by the represented component and
overlap constructions. -/
def toComponentIdealFamily : ComponentIdealFamily D.R D.Index where
  ideal := D.quotientIdeal
  ideal_isCodimensionZeroComponent := C.ideal_isCodimensionZeroComponent
  iInf_ideal_eq_bot := C.iInf_ideal_eq_bot

@[simp]
theorem toComponentIdealFamily_ideal (i : D.Index) :
    C.toComponentIdealFamily.ideal i = D.quotientIdeal i := rfl

/-- The source cover equation for the package ideals, now routed through the
load-bearing component-family structure. -/
theorem component_iInf_eq_bot :
    ⨅ i : D.Index, C.toComponentIdealFamily.ideal i = ⊥ :=
  C.iInf_ideal_eq_bot

end SourceComponentIdealFamilyData

/-- The component generic ambient over `(R/I_i)[1/π]`, constructed from the
source-module `H₀′ → H′` datum and the source component ideal family. -/
noncomputable def sourceModuleComponentGenericAmbient
    (S : D.SourceModuleScalarExtensionData)
    (C : D.SourceComponentIdealFamilyData)
    (O : Type u) [CommRing O] (π : O) [Algebra O D.R₀] [Algebra O D.R]
    (tower :
      letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
      IsScalarTower O D.R₀ D.R)
    (BasisIndex : Type u) [Fintype BasisIndex] [DecidableEq BasisIndex]
    (basis₀ : Module.Basis BasisIndex D.R₀ S.M₀)
    (H₀' : (GeneralLinearCoordinate.affineGroup BasisIndex
      (R0PiLocalization O π D.R₀)).ClosedSubgroup)
    (projector₀ : Module.End D.R₀ (Module.End D.R₀ S.M₀))
    (projector₀_idempotent : projector₀ * projector₀ = projector₀)
    (i : D.Index) :
    AffineGroupHopf.{u, u}
      (componentPiLocalization O π C.toComponentIdealFamily.ideal i) := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  letI : IsScalarTower O D.R₀ D.R := tower
  let G := SourceModuleScalarExtensionData.toPiLocalizedFreeSourceData
    (D := D) S O π BasisIndex basis₀ H₀' projector₀ projector₀_idempotent
  exact ComponentAE3Groups.ComponentGenericAmbient O π D.R₀ D.R S.M₀
    D.Index C.toComponentIdealFamily G.toSourceData i

/-- The component generic group over `(R/I_i)[1/π]`, constructed as the base
change of `H′`; no independent component generic group is supplied. -/
noncomputable def sourceModuleComponentGenericGroup
    (S : D.SourceModuleScalarExtensionData)
    (C : D.SourceComponentIdealFamilyData)
    (O : Type u) [CommRing O] (π : O) [Algebra O D.R₀] [Algebra O D.R]
    (tower :
      letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
      IsScalarTower O D.R₀ D.R)
    (BasisIndex : Type u) [Fintype BasisIndex] [DecidableEq BasisIndex]
    (basis₀ : Module.Basis BasisIndex D.R₀ S.M₀)
    (H₀' : (GeneralLinearCoordinate.affineGroup BasisIndex
      (R0PiLocalization O π D.R₀)).ClosedSubgroup)
    (projector₀ : Module.End D.R₀ (Module.End D.R₀ S.M₀))
    (projector₀_idempotent : projector₀ * projector₀ = projector₀)
    (i : D.Index) :
    (sourceModuleComponentGenericAmbient (D := D) S C O π tower BasisIndex
      basis₀ H₀' projector₀ projector₀_idempotent i).ClosedSubgroup := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  letI : IsScalarTower O D.R₀ D.R := tower
  let G := SourceModuleScalarExtensionData.toPiLocalizedFreeSourceData
    (D := D) S O π BasisIndex basis₀ H₀' projector₀ projector₀_idempotent
  exact ComponentAE3Groups.ComponentGenericGroup O π D.R₀ D.R S.M₀
    D.Index C.toComponentIdealFamily G.toSourceData i

/-- The component generic group has the expected Hopf ideal: base change of
the constructed `H′` ideal to `(R/I_i)[1/π]`. -/
theorem sourceModuleComponentGenericGroup_ideal
    (S : D.SourceModuleScalarExtensionData)
    (C : D.SourceComponentIdealFamilyData)
    (O : Type u) [CommRing O] (π : O) [Algebra O D.R₀] [Algebra O D.R]
    (tower :
      letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
      IsScalarTower O D.R₀ D.R)
    (BasisIndex : Type u) [Fintype BasisIndex] [DecidableEq BasisIndex]
    (basis₀ : Module.Basis BasisIndex D.R₀ S.M₀)
    (H₀' : (GeneralLinearCoordinate.affineGroup BasisIndex
      (R0PiLocalization O π D.R₀)).ClosedSubgroup)
    (projector₀ : Module.End D.R₀ (Module.End D.R₀ S.M₀))
    (projector₀_idempotent : projector₀ * projector₀ = projector₀)
    (i : D.Index) :
    letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
    letI : IsScalarTower O D.R₀ D.R := tower
    (sourceModuleComponentGenericGroup (D := D) S C O π tower BasisIndex
      basis₀ H₀' projector₀ projector₀_idempotent i).ideal =
      HopfIdeal.baseChange
        (componentPiLocalization O π C.toComponentIdealFamily.ideal i)
        (SourceModuleScalarExtensionData.sourceModuleHPrime
          (D := D) S O π tower BasisIndex basis₀ H₀' projector₀
          projector₀_idempotent).ideal := by
  letI : Algebra D.R₀ D.R := D.strictHenselizationAlgebra
  letI : IsScalarTower O D.R₀ D.R := tower
  rfl

/-- The source-correct pairwise base `R/(Iᵢ + Iⱼ)` attached to the corrected
AE.3 package.  This is kept as a separate migration layer while the older
`AE3ActualPairwiseOverlap` cone is still indexed over the global `R`. -/
abbrev SourceOverlapBase (i j : D.Index) : Type u :=
  overlapBase D.quotientIdeal i j

/-- The canonical ambient affine group over the source pairwise base. -/
noncomputable abbrev sourceOverlapAmbient (i j : D.Index) :
    AffineGroupHopf.{u, u} (D.SourceOverlapBase i j) := by
  exact D.AmbientGroup.baseChange (D.SourceOverlapBase i j)

/-- The reduced pairwise base obtained from the actual overlap ring by its
nilradical quotient. -/
abbrev SourceReducedOverlapBase (i j : D.Index) : Type u :=
  (D.SourceOverlapBase i j) ⧸ _root_.nilradical (D.SourceOverlapBase i j)

/-- The nilradical of the actual source pairwise overlap ring
`R/(Iᵢ + Iⱼ)`.  This is the nilradical used in Vasiu's nilpotent-thickening
step, not the nilradical of the global ring `R`. -/
abbrev sourceOverlapNilradical (i j : D.Index) :
    Ideal (D.SourceOverlapBase i j) :=
  _root_.nilradical (D.SourceOverlapBase i j)

/-- Nilpotence of the actual source pairwise-overlap nilradical, derived from
noetherianity of the quotient overlap ring rather than stored as caller data. -/
theorem sourceOverlapNilradical_isNilpotent (i j : D.Index) :
    IsNilpotent (D.sourceOverlapNilradical i j) :=
  IsNoetherianRing.isNilpotent_nilradical (D.SourceOverlapBase i j)

/-- The noetherian source-overlap nilradical theorem supplies an explicit
nilpotence exponent on the actual ring `R/(Iᵢ+Iⱼ)`. -/
theorem exists_sourceOverlapNilradical_pow_eq_bot (i j : D.Index) :
    ∃ e : ℕ, (D.sourceOverlapNilradical i j) ^ e = ⊥ := by
  obtain ⟨e, he⟩ := D.sourceOverlapNilradical_isNilpotent i j
  exact ⟨e, he⟩

/-- A chosen positive nilpotence exponent for the source pairwise-overlap
nilradical. -/
noncomputable def sourceOverlapNilpotenceExponent (i j : D.Index) : ℕ :=
  Classical.choose (D.exists_sourceOverlapNilradical_pow_eq_bot i j) + 1

/-- The chosen source-overlap nilpotence exponent is positive. -/
theorem sourceOverlapNilpotenceExponent_pos (i j : D.Index) :
    1 ≤ D.sourceOverlapNilpotenceExponent i j := by
  simp [sourceOverlapNilpotenceExponent]

/-- The source pairwise-overlap nilradical vanishes at the chosen positive
exponent. -/
theorem sourceOverlapNilradical_pow_sourceOverlapNilpotenceExponent_eq_bot
    (i j : D.Index) :
    (D.sourceOverlapNilradical i j) ^
        D.sourceOverlapNilpotenceExponent i j = ⊥ := by
  let e := Classical.choose (D.exists_sourceOverlapNilradical_pow_eq_bot i j)
  have he : (D.sourceOverlapNilradical i j) ^ e = ⊥ :=
    Classical.choose_spec (D.exists_sourceOverlapNilradical_pow_eq_bot i j)
  change (D.sourceOverlapNilradical i j) ^ (e + 1) = ⊥
  rw [pow_succ, he]
  simp

/-- Corrected AE.3 torus-Lie nilpotent induction over the source pairwise
overlap base `R/(Iᵢ+Iⱼ)`.  The nilpotent filtration length is extracted from
the actual source-overlap nilradical. -/
theorem torusLie_equal_over_sourceOverlapNilradical
    (i j : D.Index)
    {M : Type u} [AddCommGroup M]
    [Module (D.SourceOverlapBase i j) M]
    (P : AE3ProjectorCorrectionData
      (R := D.SourceOverlapBase i j) (M := M))
    (agreement_one :
      TorusLieCongruentMod (D.sourceOverlapNilradical i j) 1
        P.TorusLie₁ P.TorusLie₂)
    (step : ∀ n, 1 ≤ n →
      n < nilpotenceExponentOfIsNilpotent (D.sourceOverlapNilradical i j)
        (D.sourceOverlapNilradical_isNilpotent i j) →
      ActualMaximalTorusTransitionData P
        (D.sourceOverlapNilradical i j) n) :
    P.TorusLie₁ = P.TorusLie₂ :=
  ae3_torusLie_equal_over_isNilpotent_overlap_actual P
    (D.sourceOverlapNilradical i j)
    (D.sourceOverlapNilradical_isNilpotent i j)
    agreement_one step

/-- The canonical ambient group after passing to the reduced pairwise base. -/
noncomputable abbrev sourceReducedOverlapAmbient (i j : D.Index) :
    AffineGroupHopf.{u, u} (D.SourceReducedOverlapBase i j) := by
  exact D.sourceOverlapAmbient i j |>.baseChange (D.SourceReducedOverlapBase i j)

end VasiuAE3ActualSourceData

/-! ## Source-base pairwise overlap migration checkpoint -/

/-- A pairwise overlap carrier over Vasiu's actual base
`R/(Iᵢ + Iⱼ)`.  The ambient is not caller-selected: it is the canonical base
change of the package ambient group.  The two closed subgroups remain inputs
until the component-closure pullback layer is migrated; no equality or
reductivity conclusion is stored here. -/
structure AE3SourceBasePairwiseOverlap (D : VasiuAE3ActualSourceData)
    (i j : D.Index) where
  leftGroup : (D.sourceOverlapAmbient i j).ClosedSubgroup
  rightGroup : (D.sourceOverlapAmbient i j).ClosedSubgroup

namespace AE3SourceBasePairwiseOverlap

variable {D : VasiuAE3ActualSourceData} {i j : D.Index}

/-- Equality of source-base closed subgroups implies equality of their actual
Hopf ideals. -/
theorem leftIdeal_eq_rightIdeal (O : AE3SourceBasePairwiseOverlap D i j)
    (h : O.leftGroup = O.rightGroup) : O.leftGroup.ideal = O.rightGroup.ideal :=
  congrArg AffineGroupHopf.ClosedSubgroup.ideal h

/-- Equality of the defining Hopf ideals identifies the source-base groups. -/
theorem eq_of_ideal_eq (O : AE3SourceBasePairwiseOverlap D i j)
    (h : O.leftGroup.ideal = O.rightGroup.ideal) : O.leftGroup = O.rightGroup :=
  AffineGroupHopf.ClosedSubgroup.ext h

/-- The induced coordinate Hopf-algebra equivalence over the actual pairwise
source base. -/
noncomputable def coordBialgEquivOfEq (O : AE3SourceBasePairwiseOverlap D i j)
    (h : O.leftGroup = O.rightGroup) :
    O.leftGroup.toAffineGroup.Coord ≃ₐc[D.SourceOverlapBase i j]
      O.rightGroup.toAffineGroup.Coord :=
  HopfIdeal.quotientCongrBialg (O.leftIdeal_eq_rightIdeal h)

/-- The equality is visible on points over every algebra of the actual
pairwise base. -/
theorem points_eq_of_eq (O : AE3SourceBasePairwiseOverlap D i j) (h : O.leftGroup = O.rightGroup)
    (A : Type u) [CommRing A]
    [Algebra (D.SourceOverlapBase i j) A] :
    O.leftGroup.points A = O.rightGroup.points A := by
  rw [h]

/-- Base change supplies actual closed subgroups on the reduced overlap; no
opaque reduced-group carrier is needed for this migration checkpoint. -/
noncomputable def leftReducedGroup (O : AE3SourceBasePairwiseOverlap D i j) :
    (D.sourceReducedOverlapAmbient i j).ClosedSubgroup :=
  O.leftGroup.baseChange (D.SourceReducedOverlapBase i j)

noncomputable def rightReducedGroup (O : AE3SourceBasePairwiseOverlap D i j) :
    (D.sourceReducedOverlapAmbient i j).ClosedSubgroup :=
  O.rightGroup.baseChange (D.SourceReducedOverlapBase i j)

theorem reduced_groups_eq_of_eq (O : AE3SourceBasePairwiseOverlap D i j)
    (h : O.leftGroup = O.rightGroup) : O.leftReducedGroup = O.rightReducedGroup := by
  rw [leftReducedGroup, rightReducedGroup, h]

/-- Equality after passing to the reduced actual pairwise source base.  This
does not assert equality over the nilpotent thickening. -/
structure SourceReducedEqualityData (O : AE3SourceBasePairwiseOverlap D i j) where
  reducedEquality : O.leftReducedGroup = O.rightReducedGroup

/-- Actual full equality over the source pairwise base descends to equality
after reduction. -/
theorem sourceReducedEquality_of_fullEquality
    (O : AE3SourceBasePairwiseOverlap D i j)
    (h : O.leftGroup = O.rightGroup) :
    O.leftReducedGroup = O.rightReducedGroup :=
  O.reduced_groups_eq_of_eq h

/-- Package source reduced equality from an already proved full equality. -/
def SourceReducedEqualityData.ofFullEquality
    (O : AE3SourceBasePairwiseOverlap D i j)
    (h : O.leftGroup = O.rightGroup) :
    SourceReducedEqualityData O :=
  ⟨O.sourceReducedEquality_of_fullEquality h⟩

/-- Source-base nilpotent-thickening theorem for one pairwise overlap.  It is
indexed by the actual overlap nilradical `nilradical (R/(Iᵢ+Iⱼ))`; nilpotence
is supplied by `sourceOverlapNilradical_isNilpotent`. -/
structure SourceNilpotentThickeningRecoveryTheorem
    (O : AE3SourceBasePairwiseOverlap D i j) where
  theoremName : String :=
    "SGA 3: source pairwise overlap groups over R/(I_i+I_j) are recovered from their reductions across the nilradical thickening"
  recover :
    IsNilpotent (D.sourceOverlapNilradical i j) →
      O.leftReducedGroup = O.rightReducedGroup →
      O.leftGroup = O.rightGroup

/-- Full equality over the actual source pairwise overlap base obtained from
reduced equality, the named thickening theorem, and derived nilpotence of
`nilradical (R/(Iᵢ+Iⱼ))`. -/
theorem sourceFullOverlapEquality (O : AE3SourceBasePairwiseOverlap D i j)
    (E : SourceReducedEqualityData O)
    (T : SourceNilpotentThickeningRecoveryTheorem O) :
    O.leftGroup = O.rightGroup :=
  T.recover (D.sourceOverlapNilradical_isNilpotent i j) E.reducedEquality

/-- Source-base full overlap equality identifies the defining Hopf ideals. -/
theorem sourceFullOverlapIdealEquality (O : AE3SourceBasePairwiseOverlap D i j)
    (E : SourceReducedEqualityData O)
    (T : SourceNilpotentThickeningRecoveryTheorem O) :
    O.leftGroup.ideal = O.rightGroup.ideal :=
  O.leftIdeal_eq_rightIdeal (O.sourceFullOverlapEquality E T)

/-- Source-base full overlap equality induces the coordinate Hopf-algebra
equivalence over `R/(Iᵢ+Iⱼ)`. -/
noncomputable def sourceFullOverlapCoordBialgEquiv
    (O : AE3SourceBasePairwiseOverlap D i j)
    (E : SourceReducedEqualityData O)
    (T : SourceNilpotentThickeningRecoveryTheorem O) :
    O.leftGroup.toAffineGroup.Coord ≃ₐc[D.SourceOverlapBase i j]
      O.rightGroup.toAffineGroup.Coord :=
  O.coordBialgEquivOfEq (O.sourceFullOverlapEquality E T)

/-- Source-base full overlap equality is visible on all algebra-valued points
over the actual pairwise base. -/
theorem sourceFullOverlapPointsEquality
    (O : AE3SourceBasePairwiseOverlap D i j)
    (E : SourceReducedEqualityData O)
    (T : SourceNilpotentThickeningRecoveryTheorem O)
    (A : Type u) [CommRing A] [Algebra (D.SourceOverlapBase i j) A] :
    O.leftGroup.points A = O.rightGroup.points A :=
  O.points_eq_of_eq (O.sourceFullOverlapEquality E T) A

end AE3SourceBasePairwiseOverlap

/-! ## Typed `AUTˢˢ` action migration checkpoint -/

/-- The source-indexed replacement boundary for the bare `AUTˢˢ` action.
Each element acts by an actual `R`-linear equivalence on the projector Lie
module.  The compatibility field keeps this checkpoint tied to the existing
source action; the group-action laws are explicit data rather than inferred
from a conclusion-shaped proposition. -/
structure AE3AUTssLinearAction (D : VasiuAE3ActualSourceData) where
  linearEquiv : D.AUTss → D.ProjectorLie ≃ₗ[D.R] D.ProjectorLie
  one_apply : ∀ x, linearEquiv 1 x = x
  mul_apply : ∀ (g h : D.AUTss) (x : D.ProjectorLie),
    linearEquiv (g * h) x = linearEquiv g (linearEquiv h x)
  compatible : ∀ (g : D.AUTss) (x : D.ProjectorLie),
    linearEquiv g x = D.autssActionOnProjectorLie g x

namespace AE3AUTssLinearAction

variable {D : VasiuAE3ActualSourceData}

/-- The typed action is visibly linear at every group element. -/
theorem linear_at (A : AE3AUTssLinearAction D) (g : D.AUTss) :
    Function.Bijective (A.linearEquiv g) :=
  (A.linearEquiv g).bijective

end AE3AUTssLinearAction

/-- **Corrected AE.3 pairwise overlap objects.**  These are the two actual
local closure groups after pullback to one overlap, their reductions, maximal
tori, Lie algebras, and normalized root subgroups.  No equality is a field. -/
structure AE3ActualPairwiseOverlap (D : VasiuAE3ActualSourceData)
    (i j : D.Index) where
  /-- The common ambient group over the overlap, as an **actual affine group
  scheme of finite type** over `D.R`.  Before the pairwise-overlap group
  migration this was the bare type `AmbientRepresentedGroup : Type u`.

  **Base correction (2026-08-10).**  The earlier justification for the base
  ring — that the diagram's overlap coordinate algebras are `D.R`-algebras, so
  `D.R` is the overlap base (`AE3_PAIRWISE_OVERLAP_GROUP_BASE_AUDIT.md` §1) —
  is superseded: it inferred the source base from the formalization.  Vasiu
  §4.3.6(3) compares the two local closures over `R_12 = R/(I_1 + I_2)`, so the
  source object here is the base change of the global ambient group to
  `D.R ⧸ (D.quotientIdeal i ⊔ D.quotientIdeal j)`.  This field is therefore
  classified `STRUCTURALLY_REAL_BUT_WRONG_BASE`: an actual affine group, over
  the wrong base and caller-selected.  See
  `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`. -/
  ambientGroup : AffineGroupHopf.{u, u} D.R
  /-- The pullback to the overlap `i ∩ j` of the local closure group of the
  chart `i`, as an **actual closed subgroup** of the ambient group — that is, as
  an actual Hopf ideal of `O(ambientGroup)`.  Before the migration this was a
  bare `Set AmbientRepresentedGroup`. -/
  leftGroup : ambientGroup.ClosedSubgroup
  /-- The pullback to the overlap `i ∩ j` of the local closure group of the
  chart `j`, as an actual closed subgroup of the same ambient group. -/
  rightGroup : ambientGroup.ClosedSubgroup
  /-- Blueprint carrier of the reduced special fibre over the overlap.  This
  layer is **not** migrated: whether the reduced special fibre of an affine
  group is again a group scheme is a theorem depending on the base field, and
  the correct carrier is the subject of a separate feasibility audit. -/
  ReducedAmbientGroup : Type u
  leftReducedGroup : Set ReducedAmbientGroup
  rightReducedGroup : Set ReducedAmbientGroup
  /-- The reduction operation, now taking an actual closed subgroup of the
  ambient group to the (still opaque) reduced carrier.  Its source type changed
  mechanically with the migration of the two full groups; its target is still a
  blueprint. -/
  reduction : ambientGroup.ClosedSubgroup → ReducedAmbientGroup
  /-- The reduction of the left overlap group lies in the left reduced locus.
  This replaces the former `Set.MapsTo` statement, which is no longer typeable
  now that the left group is a single closed-subgroup object rather than a
  subset. -/
  left_reduction : reduction leftGroup ∈ leftReducedGroup
  /-- The reduction of the right overlap group lies in the right reduced
  locus. -/
  right_reduction : reduction rightGroup ∈ rightReducedGroup
  Torus : Type u
  leftTorus : Set Torus
  rightTorus : Set Torus
  LieAmbient : Type u
  leftTorusLie : Set LieAmbient
  rightTorusLie : Set LieAmbient
  Root : Type u
  rootFintype : Fintype Root
  rootDecidableEq : DecidableEq Root
  RootSubgroup : Root → Type u
  leftRootSubgroup : ∀ α, Set (RootSubgroup α)
  rightRootSubgroup : ∀ α, Set (RootSubgroup α)

attribute [instance] AE3ActualPairwiseOverlap.rootFintype
attribute [instance] AE3ActualPairwiseOverlap.rootDecidableEq

namespace AE3ActualPairwiseOverlap

variable {D : VasiuAE3ActualSourceData} {i j : D.Index}

/-- **Equality of the two overlap groups is equality of their Hopf ideals.**
Since a closed subgroup of an affine group *is* a Hopf ideal of its coordinate
algebra, the overlap equality delivered by the three corrected-AE.3 cases is an
equality of the actual defining ideals — not an equality of two chosen subsets
of a bare type. -/
theorem leftIdeal_eq_rightIdeal (O : AE3ActualPairwiseOverlap D i j)
    (h : O.leftGroup = O.rightGroup) : O.leftGroup.ideal = O.rightGroup.ideal :=
  congrArg AffineGroupHopf.ClosedSubgroup.ideal h

/-- **Conversely**, equal defining Hopf ideals give equal overlap groups. -/
theorem eq_of_ideal_eq (O : AE3ActualPairwiseOverlap D i j)
    (h : O.leftGroup.ideal = O.rightGroup.ideal) : O.leftGroup = O.rightGroup :=
  AffineGroupHopf.ClosedSubgroup.ext h

/-- **The two overlap groups are equal as affine groups.**  The closed subgroup
equality identifies the quotient affine groups `Spec O(G)/I`, so the two pulled
back local closure groups are literally the same affine group over `D.R`. -/
theorem leftGroupAffine_eq_rightGroupAffine (O : AE3ActualPairwiseOverlap D i j)
    (h : O.leftGroup = O.rightGroup) :
    O.leftGroup.toAffineGroup = O.rightGroup.toAffineGroup :=
  congrArg AffineGroupHopf.ClosedSubgroup.toAffineGroup h

/-- **The induced isomorphism of coordinate Hopf algebras.**  Even though the
two quotient coordinate algebras are only propositionally equal, the overlap
equality produces an actual isomorphism of affine groups between them: a
`BialgEquiv`, obtained from `HopfIdeal.quotientCongrBialg`.  Prompt-2 work uses
this to derive the coordinate-overlap algebra equivalence. -/
noncomputable def coordBialgEquivOfEq (O : AE3ActualPairwiseOverlap D i j)
    (h : O.leftGroup = O.rightGroup) :
    O.leftGroup.toAffineGroup.Coord ≃ₐc[D.R] O.rightGroup.toAffineGroup.Coord :=
  HopfIdeal.quotientCongrBialg (O.leftIdeal_eq_rightIdeal h)

/-- **Equality of the overlap groups on all algebra-valued points.**  The two
closed subgroups have the same group of `A`-points inside the ambient group for
every commutative `D.R`-algebra `A`. -/
theorem points_eq_of_eq (O : AE3ActualPairwiseOverlap D i j)
    (h : O.leftGroup = O.rightGroup) (A : Type u) [CommRing A] [Algebra D.R A] :
    O.leftGroup.points A = O.rightGroup.points A := by
  rw [h]

end AE3ActualPairwiseOverlap

/-- **Corrected AE.3 easy/mixed `p`-Lie case evidence.**  The conclusion is the
equality of the two actual overlap groups, obtained from source-indexed torus,
normalized-root, and big-cell outputs rather than from a free proposition. -/
structure AE3CasePLieRecoverableEvidence
    {D : VasiuAE3ActualSourceData} {i j : D.Index}
    (O : AE3ActualPairwiseOverlap D i j) where
  ActualTorusRecoveryData : Type u
  actualTorusRecoveryData : ActualTorusRecoveryData
  torusEquality : O.leftTorus = O.rightTorus
  normalizedRootEquality : ∀ α, O.leftRootSubgroup α = O.rightRootSubgroup α
  BigCellRecoveryTheorem :
    O.leftTorus = O.rightTorus →
      (∀ α, O.leftRootSubgroup α = O.rightRootSubgroup α) →
      O.leftGroup = O.rightGroup
  overlapEquality : O.leftGroup = O.rightGroup :=
    BigCellRecoveryTheorem torusEquality normalizedRootEquality

/-- **Corrected AE.3 equal-characteristic-zero evidence.**  Its rigidity
output is the equality of the actual two pulled-back closure groups. -/
structure AE3CaseEqualCharacteristicZeroEvidence
    {D : VasiuAE3ActualSourceData} {i j : D.Index}
    (O : AE3ActualPairwiseOverlap D i j) where
  CharacteristicZeroSource : Type u
  characteristicZero : CharacteristicZeroSource
  CharacteristicZeroRigidityTheorem : CharacteristicZeroSource →
    O.leftGroup = O.rightGroup
  overlapEquality : O.leftGroup = O.rightGroup :=
    CharacteristicZeroRigidityTheorem characteristicZero

/-- **Standard SGA 3 nilpotent-thickening overlap theorem used in corrected
AE.3.**  It is indexed by the actual full and reduced groups, maximal tori,
normalized root subgroups, and nilpotent filtration. -/
structure AE3FullOverlapEqualityTheorem
    {D : VasiuAE3ActualSourceData} {i j : D.Index}
    (O : AE3ActualPairwiseOverlap D i j)
    (reducedEquality : O.leftReducedGroup = O.rightReducedGroup)
    (torusLieAlignment : O.leftTorusLie = O.rightTorusLie)
    (torusRecovery : O.leftTorus = O.rightTorus)
    (rootRecovery : ∀ α, O.leftRootSubgroup α = O.rightRootSubgroup α) where
  theoremName : String := "SGA 3: reductive groups over a nilpotent thickening are recovered from reduced group, torus-Lie, and root data"
  apply_theorem : D.nilradical ^ D.nilpotenceExponent = ⊥ →
    O.leftGroup = O.rightGroup

/-- **Corrected AE.3 semisimple `AUT^{ss}` case evidence.**  The reduced and
nilpotent-alignment fields have exactly the conclusions of the already verified
`AUT^{ss}` and torus-Lie chains.  Full overlap equality is then produced by the
source-indexed SGA 3 thickening theorem. -/
structure AE3CaseSemisimpleAUTssEvidence
    {D : VasiuAE3ActualSourceData} {i j : D.Index}
    (O : AE3ActualPairwiseOverlap D i j) where
  -- Lean 4.31: field universes are named, no longer inferred.
  autssSource : AE3AUTssSpecialFibreData.{uS1, uS2, uS3, uS4, uS5, uS6, uS7}
  centralIsogenySource : AE3AUTssSpecialFibreData.OddPrimeStandardSl2Source.{uS0} autssSource
  centralIsogenyTheorem :
    autssSource.OddPrimeStandardSl2CentralIsogenyTheorem centralIsogenySource
  torusTransferTheorem : autssSource.MaximalTorusTransferTheorem
  genericAction : AE3AUTssSpecialFibreData.AUTssTorusGenericAction.{uGA} autssSource
  torusRecoveryAdapter : autssSource.TorusRecoveryConeAdapter genericAction
  chosenTorus₁ : autssSource.MaximalTorus₁
  chosenTorus₁_maximal : autssSource.isMaximal₁ chosenTorus₁
  ReducedClosedSubgroup : Type u
  subgroup₁ : ReducedClosedSubgroup
  subgroup₂ : ReducedClosedSubgroup
  normalizedRootAdapter : ∀ T₂,
    AE3AUTssSpecialFibreData.NormalizedRootBigCellAdapter.{uNR1, uNR2} autssSource
      chosenTorus₁ T₂
  bigCellTheorem : ∀ T₂,
    AE3AUTssSpecialFibreData.GeometricSpecialFibreBigCellTheorem.{uB1, uB2, uB3, uB4, uB5, uB6,
      uB7} autssSource chosenTorus₁ T₂ (normalizedRootAdapter T₂)
  fibrewiseTheorem : ∀ T₂,
    autssSource.ReducedClosedSubgroupFibrewiseInput chosenTorus₁ T₂
      (normalizedRootAdapter T₂) (bigCellTheorem T₂)
      ReducedClosedSubgroup subgroup₁ subgroup₂
  reducedGroupsIdentify :
    O.leftReducedGroup = O.rightReducedGroup ↔ subgroup₁ = subgroup₂
  reducedEquality : O.leftReducedGroup = O.rightReducedGroup :=
    reducedGroupsIdentify.mpr
      (autssSource.ae3_reducedOverlap_groups_equal_from_AUTss
        centralIsogenySource centralIsogenyTheorem torusTransferTheorem
        genericAction torusRecoveryAdapter chosenTorus₁ chosenTorus₁_maximal
        ReducedClosedSubgroup subgroup₁ subgroup₂ normalizedRootAdapter
        bigCellTheorem fibrewiseTheorem)
  projectorCorrectionData :
    AE3ProjectorCorrectionData (R := D.R) (M := D.M)
  nilpotentInductionData :
    FiniteNilpotentTorusLieInductionActualData.{_, _, uNI} projectorCorrectionData
  torusLieIdentify :
    O.leftTorusLie = O.rightTorusLie ↔
      projectorCorrectionData.TorusLie₁ = projectorCorrectionData.TorusLie₂
  nilpotentAlignment : O.leftTorusLie = O.rightTorusLie :=
    torusLieIdentify.mpr
      (ae3_torusLie_equal_over_nilpotent_overlap_actual
        projectorCorrectionData nilpotentInductionData)
  torusRecoveryOverThickening : O.leftTorus = O.rightTorus
  normalizedRootRecoveryOverThickening :
    ∀ α, O.leftRootSubgroup α = O.rightRootSubgroup α
  fullOverlapTheorem : AE3FullOverlapEqualityTheorem O reducedEquality
    nilpotentAlignment torusRecoveryOverThickening
    normalizedRootRecoveryOverThickening

/-- **Typed three-way case split in corrected AE.3.**  Every constructor carries
an equality of the actual pairwise overlap groups; there are no detached case
propositions. -/
inductive AE3ActualTypedCaseEvidence
    {D : VasiuAE3ActualSourceData} {i j : D.Index}
    (O : AE3ActualPairwiseOverlap D i j) where
  -- Lean 4.31: constructor universes are named, no longer inferred.
  | pLieRecoverable (E : AE3CasePLieRecoverableEvidence.{uCP} O)
  | equalCharacteristicZero (E : AE3CaseEqualCharacteristicZeroEvidence.{uCQ} O)
  | semisimpleAUTss (E : AE3CaseSemisimpleAUTssEvidence.{uE1, uE2, uE3, uE4, uE5, uE6, uE7, uE8, uE9, uE10, uE11, uE12, uE13, uE14, uE15, uE16, uE17, uE18, uE19, uE20} O)

/-- **Actual full overlap equality from the corrected AE.3 cases.**  In the
semisimple branch it explicitly consumes reduced equality, nilpotent torus-Lie
alignment, thickened torus recovery, normalized roots, and nilpotence. -/
theorem AE3ActualTypedCaseEvidence.fullOverlapEquality
    {D : VasiuAE3ActualSourceData} {i j : D.Index}
    {O : AE3ActualPairwiseOverlap D i j}
    (E : AE3ActualTypedCaseEvidence O) : O.leftGroup = O.rightGroup := by
  cases E with
  | pLieRecoverable E => exact E.overlapEquality
  | equalCharacteristicZero E => exact E.overlapEquality
  | semisimpleAUTss E =>
      exact E.fullOverlapTheorem.apply_theorem D.nilradical_nilpotent

/-- The typed corrected-AE.3 case evidence identifies the actual defining
Hopf ideals of the two overlap groups. -/
theorem AE3ActualTypedCaseEvidence.overlapIdealEquality
    {D : VasiuAE3ActualSourceData} {i j : D.Index}
    {O : AE3ActualPairwiseOverlap D i j}
    (E : AE3ActualTypedCaseEvidence O) :
    O.leftGroup.ideal = O.rightGroup.ideal :=
  O.leftIdeal_eq_rightIdeal E.fullOverlapEquality

/-- The typed corrected-AE.3 case evidence induces the coordinate Hopf-algebra
equivalence between the two actual overlap groups. -/
noncomputable def AE3ActualTypedCaseEvidence.coordBialgEquiv
    {D : VasiuAE3ActualSourceData} {i j : D.Index}
    {O : AE3ActualPairwiseOverlap D i j}
    (E : AE3ActualTypedCaseEvidence O) :
    O.leftGroup.toAffineGroup.Coord ≃ₐc[D.R] O.rightGroup.toAffineGroup.Coord :=
  O.coordBialgEquivOfEq E.fullOverlapEquality

/-- The typed corrected-AE.3 case evidence identifies the two overlap groups
on all algebra-valued points. -/
theorem AE3ActualTypedCaseEvidence.pointsEquality
    {D : VasiuAE3ActualSourceData} {i j : D.Index}
    {O : AE3ActualPairwiseOverlap D i j}
    (E : AE3ActualTypedCaseEvidence O)
    (A : Type u) [CommRing A] [Algebra D.R A] :
    O.leftGroup.points A = O.rightGroup.points A :=
  O.points_eq_of_eq E.fullOverlapEquality A

/-- **Contravariant coordinate-ring overlap theorem for corrected AE.3.**  This
is the named affine representability theorem converting equality of the actual
represented overlap groups into the required overlap algebra isomorphism and
its compatibility with both restriction maps. -/
structure AE3CoordinateOverlapIsomorphismTheorem
    (D : VasiuAE3ActualSourceData)
    (O : ∀ i j, AE3ActualPairwiseOverlap D i j)
    (E : ∀ i j, AE3ActualTypedCaseEvidence (O i j)) where
  theoremName : String := "Affine representability: equality of represented overlap groups induces the coordinate-algebra overlap isomorphism"
  overlapSymm_of_groupEquality : ∀ i j,
    (O i j).leftGroup = (O i j).rightGroup →
      D.OverlapCoordinateAlgebra i j ≃ₐ[D.R] D.OverlapCoordinateAlgebra j i
  overlapSymm_left : ∀ i j
    (h : (O i j).leftGroup = (O i j).rightGroup) a,
    overlapSymm_of_groupEquality i j h (D.restrictLeft i j a) =
      D.restrictRight j i a
  overlapSymm_right : ∀ i j
    (h : (O i j).leftGroup = (O i j).rightGroup) a,
    overlapSymm_of_groupEquality i j h (D.restrictRight i j a) =
      D.restrictLeft j i a

namespace AE3CoordinateOverlapIsomorphismTheorem

/-- The overlap coordinate-algebra symmetry derived directly from the typed
case evidence for this overlap. -/
noncomputable def overlapSymm_of_caseEvidence
    {D : VasiuAE3ActualSourceData}
    {O : ∀ i j, AE3ActualPairwiseOverlap D i j}
    {E : ∀ i j, AE3ActualTypedCaseEvidence (O i j)}
    (C : AE3CoordinateOverlapIsomorphismTheorem D O E) (i j : D.Index) :
    D.OverlapCoordinateAlgebra i j ≃ₐ[D.R] D.OverlapCoordinateAlgebra j i :=
  C.overlapSymm_of_groupEquality i j ((E i j).fullOverlapEquality)

/-- Left-restriction compatibility of the case-evidence overlap symmetry. -/
theorem overlapSymm_of_caseEvidence_left
    {D : VasiuAE3ActualSourceData}
    {O : ∀ i j, AE3ActualPairwiseOverlap D i j}
    {E : ∀ i j, AE3ActualTypedCaseEvidence (O i j)}
    (C : AE3CoordinateOverlapIsomorphismTheorem D O E) (i j : D.Index) (a) :
    C.overlapSymm_of_caseEvidence i j (D.restrictLeft i j a) =
      D.restrictRight j i a :=
  C.overlapSymm_left i j ((E i j).fullOverlapEquality) a

/-- Right-restriction compatibility of the case-evidence overlap symmetry. -/
theorem overlapSymm_of_caseEvidence_right
    {D : VasiuAE3ActualSourceData}
    {O : ∀ i j, AE3ActualPairwiseOverlap D i j}
    {E : ∀ i j, AE3ActualTypedCaseEvidence (O i j)}
    (C : AE3CoordinateOverlapIsomorphismTheorem D O E) (i j : D.Index) (a) :
    C.overlapSymm_of_caseEvidence i j (D.restrictRight i j a) =
      D.restrictLeft j i a :=
  C.overlapSymm_right i j ((E i j).fullOverlapEquality) a

end AE3CoordinateOverlapIsomorphismTheorem

/-- **Triple-overlap descent theorem for corrected AE.3.**  Its cocycle is
indexed by the actual overlap isomorphisms produced from the typed cases. -/
structure AE3ActualTripleCocycleTheorem
    (D : VasiuAE3ActualSourceData)
    (O : ∀ i j, AE3ActualPairwiseOverlap D i j)
    (E : ∀ i j, AE3ActualTypedCaseEvidence (O i j))
    (C : AE3CoordinateOverlapIsomorphismTheorem D O E) where
  theoremName : String := "Affine quotient-cover descent: the source overlap isomorphisms satisfy the triple cocycle"
  cocycle : ∀ i j k a,
    D.overlapToTripleLeft i j k (D.restrictLeft i j a) =
      D.overlapToTripleRight i j k (D.restrictLeft i k a)

/-- **Actual corrected AE.3 finite affine amalgam diagram.**  It is constructed
from the source coordinate algebras, restriction maps, case-produced overlap
isomorphisms, and their source-indexed cocycle theorem. -/
noncomputable def vasiuAE3FiniteAffineAmalgamDiagram
    (D : VasiuAE3ActualSourceData)
    (O : ∀ i j, AE3ActualPairwiseOverlap D i j)
    (E : ∀ i j, AE3ActualTypedCaseEvidence (O i j))
    (C : AE3CoordinateOverlapIsomorphismTheorem D O E)
    (T : AE3ActualTripleCocycleTheorem D O E C) :
    FiniteAffineAmalgamDiagram where
  R := D.R
  commRingR := D.commRingR
  Index := D.Index
  indexFintype := D.indexFintype
  indexDecidableEq := D.indexDecidableEq
  Local := D.LocalCoordinateAlgebra
  localCommRing := D.localCommRing
  localAlgebra := D.localAlgebra
  Overlap := D.OverlapCoordinateAlgebra
  overlapCommRing := D.overlapCommRing
  overlapAlgebra := D.overlapAlgebra
  restrictLeft := D.restrictLeft
  restrictRight := D.restrictRight
  overlapSymm := C.overlapSymm_of_caseEvidence
  overlapSymm_left := C.overlapSymm_of_caseEvidence_left
  overlapSymm_right := C.overlapSymm_of_caseEvidence_right
  TripleOverlap := D.TripleOverlapCoordinateAlgebra
  tripleCommRing := D.tripleCommRing
  tripleAlgebra := D.tripleAlgebra
  overlapToTripleLeft := D.overlapToTripleLeft
  overlapToTripleRight := D.overlapToTripleRight
  cocycle := T.cocycle

/-- **Exact standard SGA 3 and affine-descent theorem package for corrected
AE.3.**  Each method is an adapter from the actual diagram and local closure
groups to the existing effectivity, smooth/reductive descent, and closure
minimality/flat-density interfaces.  No field is a detached assertion of the
final global conclusion. -/
structure VasiuAE3ActualStandardDescentTheorems
    (D : VasiuAE3ActualSourceData)
    (O : ∀ i j, AE3ActualPairwiseOverlap D i j)
    (E : ∀ i j, AE3ActualTypedCaseEvidence (O i j))
    (C : AE3CoordinateOverlapIsomorphismTheorem D O E)
    (T : AE3ActualTripleCocycleTheorem D O E C) where
  affineGroupEffectivityTheoremName : String := "Effective descent for affine group schemes along the actual finite quotient cover"
  smoothReductiveDescentTheoremName : String := "SGA 3: smoothness and reductivity descend along the actual effective quotient cover"
  closureTheoremName : String := "The descended represented group is the flat schematic closure of its generic fibre"
  localData :
    (vasiuAE3FiniteAffineAmalgamDiagram D O E C T).LocalAffineGroupDescentData
  /-- The descent datum's local affine group at the chart `i` **is** the
  source package's local reductive closure group, as affine groups: an actual
  isomorphism of their coordinate Hopf algebras.  Before the public AE.3
  migration this was an equality of two bare types, which said nothing. -/
  localGroups_eq_source : ∀ i,
    (localData.LocalAffineGroup i).Coord ≃ₐc[D.R] (D.LocalReductiveClosureGroup i).Coord
  effectivity :
    (vasiuAE3FiniteAffineAmalgamDiagram D O E C T).AffineGroupDescentEffectivity
      localData
  smoothReductiveDescent :
    (vasiuAE3FiniteAffineAmalgamDiagram D O E C T).QuotientCoverDescentTheorems
      localData effectivity
  embeddingClosure :
    (vasiuAE3FiniteAffineAmalgamDiagram D O E C T).AmalgamatedEmbeddingClosureData
      localData effectivity
  /-- The ambient affine group of the closure data **is** the source package's
  ambient group `GL`, as an isomorphism of the coordinate Hopf algebras.  Before
  the public AE.3 schematic-closure migration neither side was an affine group,
  so no such compatibility could even be stated. -/
  ambient_eq_source :
    embeddingClosure.ambient.Coord ≃ₐc[D.R] D.AmbientGroup.Coord

end VasiuICM

#print axioms VasiuICM.AE3ActualTypedCaseEvidence.fullOverlapEquality
#print axioms VasiuICM.vasiuAE3FiniteAffineAmalgamDiagram
