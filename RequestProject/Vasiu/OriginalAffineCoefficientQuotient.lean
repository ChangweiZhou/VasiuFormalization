import RequestProject.Vasiu.AffineCoefficientBaseChangeIso
import RequestProject.Vasiu.IdealPowerGeometricThickening
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Maps

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The coefficient-ideal quotient for an ORIGINAL affine family, with its
literal structural algebra and original pullback projection. No flatness. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable {R : Type u} [CommRing R] {X : Scheme.{u}} [IsAffine X]
  (p : X ⟶ Spec (.of R)) (I : Ideal R)

def originalAffineCoefficientQuotientIso :
    letI := p.sectionsAlgebra ⊤
    pullback p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ≅
      Spec (.of (Γ(X,⊤) ⧸ I.map (algebraMap R Γ(X,⊤)))) := by
  letI := p.sectionsAlgebra ⊤
  let E : (Γ(X,⊤) ⧸ I.map (algebraMap R Γ(X,⊤))) ≃+*
      (R ⧸ I) ⊗[R] Γ(X,⊤) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(X,⊤) I).toRingEquiv.trans
      (Algebra.TensorProduct.comm R Γ(X,⊤) (R ⧸ I)).toRingEquiv
  exact affineCoefficientBaseChangeIso p (R ⧸ I) ≪≫
    Scheme.Spec.mapIso E.toCommRingCatIso.op

@[reassoc] theorem originalAffineCoefficientQuotientIso_inv_fst :
    letI := p.sectionsAlgebra ⊤
    (originalAffineCoefficientQuotientIso p I).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (I.map (algebraMap R Γ(X,⊤))))) ≫ X.isoSpec.inv := by
  letI := p.sectionsAlgebra ⊤
  let E : (Γ(X,⊤) ⧸ I.map (algebraMap R Γ(X,⊤))) ≃+*
      (R ⧸ I) ⊗[R] Γ(X,⊤) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(X,⊤) I).toRingEquiv.trans
      (Algebra.TensorProduct.comm R Γ(X,⊤) (R ⧸ I)).toRingEquiv
  change (Spec.map (CommRingCat.ofHom E.symm.toRingHom) ≫
    (affineCoefficientBaseChangeIso p (R ⧸ I)).inv) ≫
      pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I)))) = _
  rw [Category.assoc,affineCoefficientBaseChangeIso_inv_fst]
  rw [← Category.assoc,← Spec.map_comp]
  congr 1
  apply congrArg (fun f : CommRingCat.of Γ(X,⊤) ⟶
      CommRingCat.of (Γ(X,⊤) ⧸ I.map (algebraMap R Γ(X,⊤))) => Spec.map f)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(X,⊤) I).symm
      ((Algebra.TensorProduct.comm R Γ(X,⊤) (R ⧸ I)).symm
        ((1 : R ⧸ I) ⊗ₜ[R] b)) =
    Ideal.Quotient.mk (I.map (algebraMap R Γ(X,⊤))) b
  rw [Algebra.TensorProduct.comm_symm,Algebra.TensorProduct.comm_tmul]
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(X,⊤) I).symm_apply_apply
    (Ideal.Quotient.mk (I.map (algebraMap R Γ(X,⊤))) b)

def originalAffineCoefficientQuotientSectionsEquiv :
    letI := p.sectionsAlgebra ⊤
    Γ(pullback p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))),⊤) ≃+*
      Γ(X,⊤) ⧸ I.map (algebraMap R Γ(X,⊤)) := by
  letI := p.sectionsAlgebra ⊤
  exact (((Scheme.Γ.mapIso (originalAffineCoefficientQuotientIso p I).op).symm) ≪≫
    Scheme.ΓSpecIso (.of (Γ(X,⊤) ⧸ I.map (algebraMap R Γ(X,⊤))))).commRingCatIsoToRingEquiv

def originalAffineIdealPowerFamilyIso (n : ℕ) :
    letI := p.sectionsAlgebra ⊤
    idealPowerFamily I p n ≅
      Spec (.of (Γ(X,⊤) ⧸ (I ^ (n+1)).map (algebraMap R Γ(X,⊤)))) :=
  originalAffineCoefficientQuotientIso p (I ^ (n+1))

end VasiuICM
#print axioms VasiuICM.originalAffineCoefficientQuotientIso_inv_fst
#print axioms VasiuICM.originalAffineCoefficientQuotientSectionsEquiv
#print axioms VasiuICM.originalAffineIdealPowerFamilyIso
