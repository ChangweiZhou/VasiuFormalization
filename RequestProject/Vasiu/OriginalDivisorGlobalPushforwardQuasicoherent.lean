import RequestProject.Vasiu.AffinePushforwardPresentation
import RequestProject.Vasiu.OpenPushforwardRestriction
import RequestProject.Vasiu.OriginalIdentityDivisorPullbackIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Native over-site descent of actual chart
presentations, then original identity-divisor pushforward quasicoherence.
Presentations are not finite; no relative finiteness or arbitrary H0 basechange. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance (X : Scheme.{u}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance (X : Scheme.{u}) (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

namespace VasiuICM
open Scheme.Modules

/-- Convert an actual open-scheme presentation to the literal native over site. -/
def presentationOverOfRestrict {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (pres : (M.restrict U.ι).Presentation) : (M.over U).Presentation := by
  let e := Scheme.Modules.overEquiv U
  let η : e.functor.obj (SheafOfModules.unit (X.ringCatSheaf.over U)) ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
    (Scheme.Modules.overFunctorEquiv U).app (SheafOfModules.unit X.ringCatSheaf) ≪≫
      Scheme.Modules.restrictUnitIso U.ι
  let ηinv : e.inverse.obj (SheafOfModules.unit U.toScheme.ringCatSheaf) ≅
      SheafOfModules.unit (X.ringCatSheaf.over U) :=
    e.inverse.mapIso η.symm ≪≫ e.unitIso.symm.app _
  let J : e.inverse.obj (M.restrict U.ι) ≅ M.over U :=
    e.inverse.mapIso ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
      e.unitIso.symm.app (M.over U)
  exact SheafOfModules.Presentation.of_isIso.{u,u,u} J.hom
    (pres.map e.inverse ηinv.symm)

/-- Concrete affine-open presentations imply native quasicoherence. -/
theorem isQuasicoherent_of_affine_restrict_presentations {X : Scheme.{u}}
    (M : X.Modules) (pres : ∀ U : X.affineOpens, (M.restrict U.1.ι).Presentation) :
    M.IsQuasicoherent := by
  let q : M.QuasicoherentData :=
    { I := X.affineOpens
      X := fun U => U.1
      coversTop := by
        rw [Opens.coversTop_iff]
        exact iSup_affineOpens_eq_top X
      presentation U := presentationOverOfRestrict M U.1 (pres U) }
  exact q.isQuasicoherent

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

/-- A global (not finite) presentation on each actual affine base restriction. -/
def identityDivisor_pushforward_affineRestriction_presentation
    (n : ℕ) (V : S.affineOpens) :
    (((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)).restrict V.1.ι).Presentation :=
  Classical.choice (show Nonempty _ from by
    let g := V.1.ι
    let B := A.baseChange g
    let f := pullback.fst A.hom g
    letI : IsAffine V.1.toScheme := V.2
    letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
      smoothOfRelativeDimension_isStableUnderBaseChange 1
    letI : SmoothOfRelativeDimension 1 B.hom :=
      MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom g inferInstance
    obtain ⟨I,U,η,hcover,hη,haff,hflat⟩ :=
      B.exists_identityDivisor_finite_affine_framed_cover n
    let pres := finite_framed_affine_pushforward_presentation B.hom
      (B.identityDivisorModule n) U hcover η hη haff
    obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso g n
    let E := openPushforwardPullbackIso A.hom B.hom f g
      (IsPullback.of_hasPullback A.hom g).flip (A.identityDivisorModule n) ≪≫
      (Scheme.Modules.pushforward B.hom).mapIso J
    exact ⟨SheafOfModules.Presentation.of_isIso.{u,u,u} E.inv pres⟩)

/-- Original identity-divisor pushforward is quasicoherent on arbitrary bases. -/
theorem identityDivisor_pushforward_isQuasicoherent (n : ℕ) :
    ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)).IsQuasicoherent :=
  isQuasicoherent_of_affine_restrict_presentations _
    (A.identityDivisor_pushforward_affineRestriction_presentation n)

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.presentationOverOfRestrict
#print axioms VasiuICM.isQuasicoherent_of_affine_restrict_presentations
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_pushforward_affineRestriction_presentation
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_pushforward_isQuasicoherent
