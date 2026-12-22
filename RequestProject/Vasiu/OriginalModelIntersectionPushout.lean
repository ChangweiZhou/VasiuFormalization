import RequestProject.Vasiu.OriginalAffineModelRestrictionFunctoriality
import RequestProject.Vasiu.AffineIntersectionTensorSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual polynomial-model restriction square is a pushout because
its SAME four comparison maps identify it with original affine restrictions.
No independent ambient tensor isomorphism is chosen. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

theorem affineIntersection_restriction_isPushout_of_eq {X : Scheme.{u}}
    (W U V : X.affineOpens) (T : X.Opens)
    (hUW : U.1 ≤ W.1) (hVW : V.1 ≤ W.1)
    (hTU : T ≤ U.1) (hTV : T ≤ V.1) (hT : T = U.1 ⊓ V.1) :
    IsPushout (X.presheaf.map (homOfLE hUW).op)
      (X.presheaf.map (homOfLE hVW).op)
      (X.presheaf.map (homOfLE hTU).op)
      (X.presheaf.map (homOfLE hTV).op) := by
  subst T
  exact affineIntersection_restriction_isPushout W U V hUW hVW

namespace AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} (M : A.FiniteAffineFamilyPolynomialModelData U R0)

/-- Underlying ring iso of the SAME actual model comparison. -/
def finiteAffineModelRingIso (i : ι) :
    CommRingCat.of (R ⊗[R0] M.model i) ≅ Γ(A.carrier,(U i).1) := by
  letI := A.hom.sectionsAlgebra (U i).1
  exact (M.iso i).toRingEquiv.toCommRingCatIso

theorem finiteAffineModelRestriction_square (a : A.AffineFamilyRestrictionIndex U) :
    CommRingCat.ofHom (A.finiteAffineModelRestriction M a).toRingHom ≫
        (A.finiteAffineModelRingIso M a.1.2).hom =
      (A.finiteAffineModelRingIso M a.1.1).hom ≫
        A.carrier.presheaf.map (homOfLE a.2).op := by
  letI := A.hom.sectionsAlgebra (U a.1.1).1
  letI := A.hom.sectionsAlgebra (U a.1.2).1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact A.finiteAffineModelRestriction_readback M a z

/-- A target label which is the literal intersection supplies the modeled
pushout without assuming any tensor comparison of the chosen models. -/
theorem finiteAffineModel_intersection_isPushout (i j k l : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1)
    (hlj : (U l).1 ≤ (U j).1) (hlk : (U l).1 ≤ (U k).1)
    (hl : (U l).1 = (U j).1 ⊓ (U k).1) :
    IsPushout
      (CommRingCat.ofHom (A.finiteAffineModelRestriction M ⟨(i,j),hji⟩).toRingHom)
      (CommRingCat.ofHom (A.finiteAffineModelRestriction M ⟨(i,k),hki⟩).toRingHom)
      (CommRingCat.ofHom (A.finiteAffineModelRestriction M ⟨(j,l),hlj⟩).toRingHom)
      (CommRingCat.ofHom (A.finiteAffineModelRestriction M ⟨(k,l),hlk⟩).toRingHom) := by
  have H := affineIntersection_restriction_isPushout_of_eq (U i) (U j) (U k)
    (U l).1 hji hki hlj hlk hl
  exact H.of_iso' (A.finiteAffineModelRingIso M i) (A.finiteAffineModelRingIso M j)
    (A.finiteAffineModelRingIso M k) (A.finiteAffineModelRingIso M l)
    (A.finiteAffineModelRestriction_square M ⟨(i,j),hji⟩).symm
    (A.finiteAffineModelRestriction_square M ⟨(i,k),hki⟩).symm
    (A.finiteAffineModelRestriction_square M ⟨(j,l),hlj⟩).symm
    (A.finiteAffineModelRestriction_square M ⟨(k,l),hlk⟩).symm

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineModel_intersection_isPushout
