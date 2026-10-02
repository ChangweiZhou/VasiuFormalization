import RequestProject.Foundations.ReducedAffineLimit
import RequestProject.Conditional.ProFiniteProEtaleIntegral
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.KrullDimension.Zero

/-!
# Local rings of the actual pro-finite étale fibres are fields

For the local-regularity step in Va3 §6.2.3, the closed fibre of an all-level
projection is an actual inverse limit of finite étale schemes over a field.
Its coordinate ring is reduced by the finite-stage nilpotence argument and
integral over the field by the actual integral-limit theorem. Hence every
prime is maximal, and every localization at a prime is a field.

This proves the closed-fibre part needed for flat local ascent of regularity.
It does not assume or conclude that the total all-level local rings are
Noetherian, a separate prerequisite to that ascent theorem.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.ProEtale
universe u

/-- The actual coordinate ring over a field is reduced: finite stages are
étale over the field and nilpotence is detected at a finite stage. -/
theorem VasiuProEtaleCoverData.isReduced_appTop_over_field
    {X Y : Scheme.{u}} {f : X ⟶ Y} (D : VasiuProEtaleCoverData f)
    [IsAffine Y] (hY : IsField Γ(Y, ⊤))
    (hfinite : ∀ i, IsFinite (D.tower.toBase i)) : _root_.IsReduced Γ(X, ⊤) := by
  letI := hY.toField
  haveI : ∀ i, IsFinite (D.tower.toBase i) := hfinite
  let F := D.tower.overDiagram ⋙ Over.forget Y
  haveI : ∀ i, IsAffine (F.obj i) := fun i =>
    isAffine_of_isAffineHom (D.tower.toBase i.unop)
  haveI : ∀ i, _root_.IsReduced Γ(F.obj i, ⊤) := fun i => by
    change _root_.IsReduced Γ(D.tower.obj i.unop, ⊤)
    haveI : IsAffine (D.tower.obj i.unop) := isAffine_of_isAffineHom (D.tower.toBase i.unop)
    letI := (D.tower.toBase i.unop).appTop.hom.toAlgebra
    haveI : Algebra.Etale Γ(Y, ⊤) Γ(D.tower.obj i.unop, ⊤) :=
      (HasRingHomProperty.iff_of_isAffine (P := @Etale)
        (f := D.tower.toBase i.unop)).mp inferInstance
    exact Algebra.FormallyUnramified.isReduced_of_field Γ(Y, ⊤) Γ(D.tower.obj i.unop, ⊤)
  let e : Over.mk f ≅ D.realization.cone.pt :=
    Over.isoMk D.iso D.iso_hom_structureMorphism
  exact ReducedAffineLimit.isReduced_appTop_of_isLimit F
    ((Over.forget Y).mapCone (D.realization.cone.extend e.hom))
    (isLimitOfPreserves (Over.forget Y) (IsLimit.extendIso e.hom D.realization.isLimit))

/-- Integrality over the field implies dimension zero of the actual
coordinate ring, without a finite-type or Noetherian hypothesis. -/
theorem VasiuProEtaleCoverData.krullDimLE_zero_appTop_over_field
    {X Y : Scheme.{u}} {f : X ⟶ Y} (D : VasiuProEtaleCoverData f)
    [IsAffine Y] (hY : IsField Γ(Y, ⊤))
    (hfinite : ∀ i, IsFinite (D.tower.toBase i)) : Ring.KrullDimLE 0 Γ(X, ⊤) := by
  letI := hY.toField
  haveI := D.integral_of_finiteStages hfinite
  haveI : IsAffine X := isAffine_of_isAffineHom f
  have hint : f.appTop.hom.IsIntegral :=
    ((HasAffineProperty.iff_of_isAffine (P := @IsIntegralHom)).mp
      (inferInstance : IsIntegralHom f)).2
  apply Ring.KrullDimLE.mk₀
  intro p hp
  letI := hp
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f.appTop.hom hint p
    (inferInstanceAs ((p.comap f.appTop.hom).IsMaximal))

/-- Every local ring of the actual affine pro-finite étale scheme over a
field is a field. This is the regular closed fibre in flat local ascent. -/
theorem VasiuProEtaleCoverData.localization_isField_over_field
    {X Y : Scheme.{u}} {f : X ⟶ Y} (D : VasiuProEtaleCoverData f)
    [IsAffine Y] (hY : IsField Γ(Y, ⊤))
    (hfinite : ∀ i, IsFinite (D.tower.toBase i))
    (p : Ideal Γ(X, ⊤)) [p.IsPrime] : IsField (Localization.AtPrime p) := by
  haveI := D.isReduced_appTop_over_field hY hfinite
  haveI := D.krullDimLE_zero_appTop_over_field hY hfinite
  haveI : Ring.KrullDimLE 0 (Localization.AtPrime p) :=
    Ring.KrullDimLE.of_isLocalization p (Ideal.mem_minimalPrimes_of_krullDimLE_zero p) _
  exact Ring.KrullDimLE.isField_of_isReduced

/-- Apply the result to the actual fibre over any base point. The retained
presentation is pulled back to the point's residue-field spectrum. -/
theorem FiniteTransitionProEtaleCoverData.fibre_localization_isField
    {X Y : Scheme.{u}} {f : X ⟶ Y} (D : FiniteTransitionProEtaleCoverData f)
    (hfinite : ∀ i, IsFinite (D.tower.toBase i)) (y : Y)
    (p : Ideal Γ(pullback f (Y.fromSpecResidueField y), ⊤)) [p.IsPrime] :
    IsField (Localization.AtPrime p) := by
  let g := Y.fromSpecResidueField y
  apply (D.baseChange g).toVasiuProEtaleCoverData.localization_isField_over_field
    ((Scheme.ΓSpecIso (Y.residueField y)).commRingCatIsoToRingEquiv.isField
      (Field.toIsField (Y.residueField y)))
  intro i
  haveI := hfinite i
  change IsFinite (pullback.snd (D.tower.toBase i) g)
  infer_instance

/-- The preceding local-field calculation describes the genuine structure
sheaf stalk at every point of the actual fibre, via the affine stalk's
localization universal property. -/
theorem FiniteTransitionProEtaleCoverData.fibre_stalk_isField
    {X Y : Scheme.{u}} {f : X ⟶ Y} (D : FiniteTransitionProEtaleCoverData f)
    (hfinite : ∀ i, IsFinite (D.tower.toBase i)) (y : Y)
    (x : (pullback f (Y.fromSpecResidueField y) : Scheme.{u})) :
    IsField ((pullback f (Y.fromSpecResidueField y)).presheaf.stalk x) := by
  let F : Scheme.{u} := pullback f (Y.fromSpecResidueField y)
  haveI : IsIntegralHom f := D.toVasiuProEtaleCoverData.integral_of_finiteStages hfinite
  haveI : IsAffine F := isAffine_of_isAffineHom (pullback.snd f (Y.fromSpecResidueField y))
  let x' : (⊤ : F.Opens) := ⟨x, trivial⟩
  let p := ((isAffineOpen_top F).primeIdealOf x').asIdeal
  letI := TopCat.Presheaf.algebra_section_stalk F.presheaf x'
  haveI : IsLocalization.AtPrime (F.presheaf.stalk x) p :=
    (isAffineOpen_top F).isLocalization_stalk x'
  exact (IsLocalization.algEquiv p.primeCompl (F.presheaf.stalk x)
    (Localization.AtPrime p)).toRingEquiv.isField
    (D.fibre_localization_isField hfinite y p)

end VasiuICM.ProEtale
#print axioms VasiuICM.ProEtale.VasiuProEtaleCoverData.isReduced_appTop_over_field
#print axioms VasiuICM.ProEtale.VasiuProEtaleCoverData.localization_isField_over_field
#print axioms VasiuICM.ProEtale.FiniteTransitionProEtaleCoverData.fibre_localization_isField

#print axioms VasiuICM.ProEtale.FiniteTransitionProEtaleCoverData.fibre_stalk_isField
