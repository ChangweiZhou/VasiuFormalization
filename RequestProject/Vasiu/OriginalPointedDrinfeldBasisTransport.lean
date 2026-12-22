import RequestProject.Vasiu.IntrinsicDrinfeldBasisCarrierTransport
import RequestProject.Vasiu.OriginalPointedGroupObjectIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original intrinsic marking transport. Group compatibility is
produced by original-family rigidity, not supplied. The conclusion retains
literal postcomposition of the two given sections and the full ideal-sheaf
Drinfeld predicate. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
  (H : CommGroupSchemeOver (Spec (.of R))) [IsSeparated H.hom]
  (e : A.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = A.hom)
  (hpoint : A.one ≫ e.hom = H.one)

include hpoint in
theorem isDrinfeldBasisOver_pointedIso_iff
    (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (P Q : SchemeHomOver t A.hom) :
    H.IsDrinfeldBasisOver n t
      ⟨P.1 ≫ e.hom,by rw [Category.assoc,he,P.2]⟩
      ⟨Q.1 ≫ e.hom,by rw [Category.assoc,he,Q.2]⟩ ↔
      A.toCommGroupSchemeOver.IsDrinfeldBasisOver n t P Q := by
  let F : A.toCommGroupSchemeOver.overObj ⟶ H.overObj := Over.homMk e.hom he
  letI : IsMonHom F := A.pointedMorphism_isMonHom H e.hom he hpoint
  exact DrinfeldCarrierTransport.isDrinfeldBasisOver_carrierMap_iff
    A.toCommGroupSchemeOver H e he hpoint F rfl n t P Q

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.isDrinfeldBasisOver_pointedIso_iff
