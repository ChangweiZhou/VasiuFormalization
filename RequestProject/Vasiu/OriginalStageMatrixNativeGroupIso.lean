import RequestProject.Vasiu.OriginalPrescribedStageMatrixFamily
import RequestProject.Vasiu.OriginalPrescribedStageMatrixAlgebra
import RequestProject.Vasiu.OriginalStageNativeIntrinsicSectionComparison
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeGroupProjection
import RequestProject.Vasiu.OriginalMarkedClassifierNativeSectionHom

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original source matrix reindexing aligns with the classifier
native model through its constructed group isomorphism, not model equality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3∣j.val)
local instance originalStageMatrixNativeGroupIso_ground : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance originalStageMatrixNativeGroupIso_level : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
variable (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local notation "M" => originalStageMatrixMarkedFamily R D hthree P
local notation "W" => originalStageNativeCurve R D
local notation "V" => classifierNativeCurve R M
local notation "GW" => projectiveCommGroupScheme W
local notation "GI" => AbelianSchemeCore.toCommGroupSchemeOver (originalStageAbelianScheme R D)
local notation "A" => originalStageNativeSection R D (OriginalPrescribedDrinfeldAlgebra.first D)
local notation "B" => originalStageNativeSection R D (OriginalPrescribedDrinfeldAlgebra.second D)
local notation "AP" => CommGroupSchemeOver.matrixFirstSection GW (𝟙 _) A B (Units.val P)
local notation "BP" => CommGroupSchemeOver.matrixSecondSection GW (𝟙 _) A B (Units.val P)
local notation "S" => originalStageNativeGroupIso R D

def originalStageMatrixNativeGroupIso : Grp.mk (GW).overObj ≅ Grp.mk (projectiveCommGroupScheme V).overObj :=
  (S).symm ≪≫ classifierNativeGroupIso R M

 theorem originalStageIntrinsicSection_native_overHom
    (X : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    schemeHomOverToOverHom (originalStageIntrinsicSection R D X) ≫ (S).hom.hom.hom =
      schemeHomOverToOverHom (originalStageNativeSection R D X) := by
  apply Over.OverMorphism.ext
  exact originalStageIntrinsicSection_native R D X

theorem originalStageMatrixFirst_native_overHom :
    schemeHomOverToOverHom (originalStageMatrixFirst R D P) ≫ (S).hom.hom.hom =
      schemeHomOverToOverHom AP := by
  simp only [originalStageMatrixFirst,CommGroupSchemeOver.matrixFirstSection,
    CommGroupSchemeOver.toAnthropicRelativeGroupLaw_linComb,MonObj.mul_comp,MonObj.pow_comp,
    originalStageIntrinsicFirst,originalStageIntrinsicSecond,originalStageIntrinsicSection_native_overHom]

theorem originalStageMatrixSecond_native_overHom :
    schemeHomOverToOverHom (originalStageMatrixSecond R D P) ≫ (S).hom.hom.hom =
      schemeHomOverToOverHom BP := by
  simp only [originalStageMatrixSecond,CommGroupSchemeOver.matrixSecondSection,
    CommGroupSchemeOver.toAnthropicRelativeGroupLaw_linComb,MonObj.mul_comp,MonObj.pow_comp,
    originalStageIntrinsicFirst,originalStageIntrinsicSecond,originalStageIntrinsicSection_native_overHom]

theorem originalStageMatrixNativeGroupIso_first :
    schemeHomOverToOverHom AP ≫ (originalStageMatrixNativeGroupIso R D hthree P).hom.hom.hom =
      schemeHomOverToOverHom (classifierNativeSection R M (originalStageMatrixFirst R D P)) := by
  rw [classifierNativeSection_overHom]
  -- Lean v4.34: `change` here times out; rewrite with the definition instead.
  rw [show (originalStageMatrixNativeGroupIso R D hthree P).hom.hom.hom =
    (S).inv.hom.hom ≫ (classifierNativeGroupIso R M).hom.hom.hom from rfl]
  rw [← originalStageMatrixFirst_native_overHom R D P]
  let S0 := (Grp.forget _).mapIso (originalStageNativeGroupIso R D)
  rw [show (S).inv.hom.hom = S0.inv from rfl, show (S).hom.hom.hom = S0.hom from rfl]
  rw [Category.assoc,S0.hom_inv_id_assoc]

theorem originalStageMatrixNativeGroupIso_second :
    schemeHomOverToOverHom BP ≫ (originalStageMatrixNativeGroupIso R D hthree P).hom.hom.hom =
      schemeHomOverToOverHom (classifierNativeSection R M (originalStageMatrixSecond R D P)) := by
  rw [classifierNativeSection_overHom]
  -- Lean v4.34: `change` here times out; rewrite with the definition instead.
  rw [show (originalStageMatrixNativeGroupIso R D hthree P).hom.hom.hom =
    (S).inv.hom.hom ≫ (classifierNativeGroupIso R M).hom.hom.hom from rfl]
  rw [← originalStageMatrixSecond_native_overHom R D P]
  let S0 := (Grp.forget _).mapIso (originalStageNativeGroupIso R D)
  rw [show (S).inv.hom.hom = S0.inv from rfl, show (S).hom.hom.hom = S0.hom from rfl]
  rw [Category.assoc,S0.hom_inv_id_assoc]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixNativeGroupIso_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixNativeGroupIso_second
