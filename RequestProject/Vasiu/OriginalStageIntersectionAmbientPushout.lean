import RequestProject.Vasiu.OriginalAffineRestrictionFunctorData
import RequestProject.Vasiu.OriginalAffineStageModelInstances
import RequestProject.Vasiu.OriginalModelIntersectionPushout
import RequestProject.Vasiu.CoefficientStageRightCancel
import RequestProject.Vasiu.RightCoefficientTensorAlgHom

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

/-! The actual coefficient extension of the SAME stage restriction square
is a pushout. Four canonical right-cancellation maps identify it with the
already proved original-model square, retaining every actual map. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

def rightAmbientIso (_F : A.FiniteAffineRestrictionFunctorData M D) (i : ι) :
    CommRingCat.of ((D ⊗[R0] M.model i) ⊗[D] R) ≅
      CommRingCat.of (R ⊗[R0] M.model i) :=
  (coefficientStageRightCancelEquiv (B := M.model i) D).toCommRingCatIso

theorem rightAmbientIso_square (a : A.AffineFamilyRestrictionIndex U) :
    tensorCoefficientRingMap D R (F.map a) ≫
        (rightAmbientIso F a.1.2).hom =
      (rightAmbientIso F a.1.1).hom ≫
        CommRingCat.ofHom (A.finiteAffineModelRestriction M a).toRingHom := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact coefficientStageRightCancelEquiv_intertwines D (F.map a)
    (A.finiteAffineModelRestriction M a) (F.ambient a) z

/-- Genuine ambient pushout of the canonical extended maps, without an
assumed coefficient comparison or independently chosen stage isomorphism. -/
theorem intersection_ambient_isPushout (i j k l : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1)
    (hlj : (U l).1 ≤ (U j).1) (hlk : (U l).1 ≤ (U k).1)
    (hl : (U l).1 = (U j).1 ⊓ (U k).1) :
    IsPushout
      (tensorCoefficientRingMap D R (F.map ⟨(i,j),hji⟩))
      (tensorCoefficientRingMap D R (F.map ⟨(i,k),hki⟩))
      (tensorCoefficientRingMap D R (F.map ⟨(j,l),hlj⟩))
      (tensorCoefficientRingMap D R (F.map ⟨(k,l),hlk⟩)) := by
  have H := A.finiteAffineModel_intersection_isPushout M i j k l hji hki hlj hlk hl
  exact H.of_iso' (rightAmbientIso F i) (rightAmbientIso F j)
    (rightAmbientIso F k) (rightAmbientIso F l)
    (rightAmbientIso_square F ⟨(i,j),hji⟩).symm
    (rightAmbientIso_square F ⟨(i,k),hki⟩).symm
    (rightAmbientIso_square F ⟨(j,l),hlj⟩).symm
    (rightAmbientIso_square F ⟨(k,l),hlk⟩).symm

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.intersection_ambient_isPushout
