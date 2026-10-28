import RequestProject.Vasiu.IdealPowerGeometricThickening
import RequestProject.Vasiu.SpecTensorPullbackNaturality
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The ACTUAL affine coefficient thickening is the spectrum of the original
coefficient-ideal quotient. No flatness or H0 base-change theorem is used. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]

def affineCoefficientQuotientPullbackIso (I : Ideal R) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ≅
        Spec (.of (B ⧸ I.map (algebraMap R B))) :=
  pullbackSpecIso R B (R ⧸ I) ≪≫
    Scheme.Spec.mapIso (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem affineCoefficientQuotientPullbackIso_inv_fst (I : Ideal R) :
    (affineCoefficientQuotientPullbackIso R B I).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap R B)))) := by
  simp only [affineCoefficientQuotientPullbackIso,Iso.trans_inv,Category.assoc]
  change Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toRingHom) ≫
    ((pullbackSpecIso R B (R ⧸ I)).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I))))) = _
  rw [pullbackSpecIso_inv_fst,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm
    (b ⊗ₜ[R] (1 : R ⧸ I)) = Ideal.Quotient.mk (I.map (algebraMap R B)) b
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm_apply_apply
    (Ideal.Quotient.mk (I.map (algebraMap R B)) b)

/-- Actual global section RING of the affine pullback, not a supplied tensor
comparison. Its scalar quotient is the original extended coefficient ideal. -/
def affineCoefficientQuotientSectionsEquiv (I : Ideal R) :
    Γ(pullback (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))),⊤) ≃+*
        B ⧸ I.map (algebraMap R B) :=
  (((Scheme.Γ.mapIso (affineCoefficientQuotientPullbackIso R B I).op).symm) ≪≫
    Scheme.ΓSpecIso (.of (B ⧸ I.map (algebraMap R B)))).commRingCatIsoToRingEquiv

/-- Specialization to the literal n-th coefficient thickening. -/
def affineIdealPowerFamilyIso (I : Ideal R) (n : ℕ) :
    idealPowerFamily I (Spec.map (CommRingCat.ofHom (algebraMap R B))) n ≅
      Spec (.of (B ⧸ (I ^ (n+1)).map (algebraMap R B))) :=
  affineCoefficientQuotientPullbackIso R B (I ^ (n+1))

end VasiuICM
#print axioms VasiuICM.affineCoefficientQuotientPullbackIso_inv_fst
#print axioms VasiuICM.affineCoefficientQuotientSectionsEquiv
#print axioms VasiuICM.affineIdealPowerFamilyIso
