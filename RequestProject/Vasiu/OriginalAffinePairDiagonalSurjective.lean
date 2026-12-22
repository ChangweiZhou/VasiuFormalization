import RequestProject.Vasiu.OriginalAffinePairDiagonalMap
import RequestProject.Vasiu.OriginalAffinePairRelativeProduct
import RequestProject.Vasiu.OriginalAffineDifferentialCoordinate
import RequestProject.Vasiu.TensorLiftSurjectiveOfClosedProductMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original separatedness proves surjectivity of the actual diagonal
R-tensor map. The structural R and both original restrictions remain literal. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

 theorem affineIsoSpec_restriction {X : Scheme.{u}} (U W : X.affineOpens)
    (hWU : W.1 ≤ U.1) :
    W.2.isoSpec.inv ≫ X.homOfLE hWU ≫ U.2.isoSpec.hom =
      Spec.map (X.presheaf.map (homOfLE hWU).op) := by
  apply (cancel_mono U.2.fromSpec).mp
  have hU : U.2.isoSpec.hom ≫ U.2.fromSpec = U.1.ι := by
    simp only [IsAffineOpen.fromSpec,Category.assoc,Iso.hom_inv_id_assoc,Category.comp_id]
  simp only [Category.assoc,hU,Scheme.homOfLE_ι,IsAffineOpen.isoSpec_inv_ι]
  exact (U.2.map_fromSpec W.2 (homOfLE hWU).op).symm

namespace AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

 theorem affineAtlasPairDiagonalMap_surjective (U V W : A.carrier.affineOpens)
    (hW : W.1 = U.1 ⊓ V.1) :
    letI := A.hom.sectionsAlgebra U.1
    letI := A.hom.sectionsAlgebra V.1
    letI := A.hom.sectionsAlgebra W.1
    Function.Surjective (A.affineAtlasPairDiagonalMap U.1 V.1 W.1
      (hW.le.trans inf_le_left) (hW.le.trans inf_le_right)) := by
  letI := A.hom.sectionsAlgebra U.1
  letI := A.hom.sectionsAlgebra V.1
  letI := A.hom.sectionsAlgebra W.1
  let fU := Spec.map (CommRingCat.ofHom (algebraMap R Γ(A.carrier,U.1)))
  let fV := Spec.map (CommRingCat.ofHom (algebraMap R Γ(A.carrier,V.1)))
  have hU : (U.1.ι ≫ A.hom) ≫ 𝟙 (Spec (.of R)) = U.2.isoSpec.hom ≫ fU := by
    dsimp only [fU]
    rw [originalAffine_structural_eq A.hom U.1 U.2]
    simp only [IsAffineOpen.fromSpec,Category.assoc,Iso.hom_inv_id_assoc,Category.comp_id]
  have hV : (V.1.ι ≫ A.hom) ≫ 𝟙 (Spec (.of R)) = V.2.isoSpec.hom ≫ fV := by
    dsimp only [fV]
    rw [originalAffine_structural_eq A.hom V.1 V.2]
    simp only [IsAffineOpen.fromSpec,Category.assoc,Iso.hom_inv_id_assoc,Category.comp_id]
  let q := pullback.map (U.1.ι ≫ A.hom) (V.1.ι ≫ A.hom) fU fV
    U.2.isoSpec.hom V.2.isoSpec.hom (𝟙 _) hU hV
  haveI : IsIso q := by dsimp only [q]; infer_instance
  let k := A.affinePairSpecRelativeProductMap U V W hW ≫ q
  haveI : IsClosedImmersion k := by dsimp only [k]; infer_instance
  apply tensorLift_surjective_of_closed_product_map
    (A.affineAtlasRestriction U.1 W.1 (hW.le.trans inf_le_left))
    (A.affineAtlasRestriction V.1 W.1 (hW.le.trans inf_le_right)) k
  · dsimp only [k,q,fU,fV]
    unfold pullback.map
    rw [Category.assoc,pullback.lift_fst,← Category.assoc,A.affinePairSpecRelativeProductMap_fst]
    simpa only [Category.assoc] using! affineIsoSpec_restriction U W (hW.le.trans inf_le_left)
  · dsimp only [k,q,fU,fV]
    unfold pullback.map
    rw [Category.assoc,pullback.lift_snd,← Category.assoc,A.affinePairSpecRelativeProductMap_snd]
    simpa only [Category.assoc] using! affineIsoSpec_restriction V W (hW.le.trans inf_le_right)

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.affineIsoSpec_restriction
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasPairDiagonalMap_surjective
