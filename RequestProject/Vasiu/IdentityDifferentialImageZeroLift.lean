import RequestProject.Vasiu.IdentityPrincipalPartsImageZeroLift
import RequestProject.Vasiu.AbelianCurveDifferentialDerivedObstruction
import RequestProject.Vasiu.ModuleMayerVietorisCoefficientNaturality

/-! Source-only: cancel the SAME actual global frame only on the abelian
image of the specified original principal-parts boundary. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
    (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
    [SmoothOfRelativeDimension 1 A.hom]

local instance : HasExt.{u}
    (Sheaf (_root_.Opens.grothendieckTopology A.carrier) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt A.carrier.toTopCat

/-- Compose with the mapped inverse of the actual ω frame. This reflects
zero of THIS boundary image without asserting injectivity of Ext-forgetting. -/
theorem identityPrincipalParts_abelianObstruction_eq_zero_of_differentialImage
    (ω : Γ(A.hom.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤))
    (hz : moduleExtToAbelianH A.carrier A.hom.kaehler 1
      (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω n z) = 0) :
    moduleExtToAbelianH A.carrier
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) 1
      (A.identityPrincipalPartsDerivedObstruction n z) = 0 := by
  let F := SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf
  let e := Scheme.Modules.unitIsoOfGlobalFrame ω hω
  rw [A.identityPrincipalPartsDifferentialLinearOfFrame_apply,
    moduleExtToAbelianH_postcomp] at hz
  change (moduleExtToAbelianH A.carrier
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) 1
      (A.identityPrincipalPartsDerivedObstruction n z)).comp
      (Ext.mk₀ (F.map e.hom)) (add_zero 1) = 0 at hz
  have h := congrArg
    (fun β : (F.obj A.hom.kaehler).H' 1 (⊤ : A.carrier.Opens) =>
      β.comp (Ext.mk₀ (F.map e.inv)) (add_zero 1)) hz
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    ← F.map_comp, Iso.hom_inv_id, F.map_id, Ext.zero_comp] at h
  exact (Ext.comp_mk₀_id (moduleExtToAbelianH A.carrier
    (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) 1
    (A.identityPrincipalPartsDerivedObstruction n z))).symm.trans h

/-- Native abelian H¹ detection of the SAMEω differential boundary yields
an actual original positive-divisor global section lifting the given PP. -/
theorem identityPrincipalParts_lift_of_differentialAbelianImage_eq_zero
    (ω : Γ(A.hom.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤))
    (hz : moduleExtToAbelianH A.carrier A.hom.kaehler 1
      (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω n z) = 0) :
    ∃ w : Γ(A.identityDivisorModule n, ⊤),
      Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) ⊤ w = z :=
  A.identityPrincipalParts_lift_of_abelianObstruction_eq_zero n z
    (A.identityPrincipalParts_abelianObstruction_eq_zero_of_differentialImage ω hω n z hz)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_abelianObstruction_eq_zero_of_differentialImage
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_lift_of_differentialAbelianImage_eq_zero
