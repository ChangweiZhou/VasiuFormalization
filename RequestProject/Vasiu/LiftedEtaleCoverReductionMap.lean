import RequestProject.Vasiu.LiftedEtaleFaithfullyFlatCover
import RequestProject.Vasiu.IdealQuotientBaseChangePushout

/-! The lifted cover carries the actual map from the reduced test algebra.
This is assembled from its finite localization cover, not supplied as a lift premise. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (C : Type u) [CommRing C] (I : Ideal C)
variable (A : Type u) [CommRing A] [Algebra (C ⧸ I) A]
variable (s : Finset A) (Q : s → StandardEtalePair C)

local instance coverReductionBaseAlgebra :
    Algebra (C ⧸ I) ((∀ x : s, (Q x).Ring) ⧸
      I.map (algebraMap C (∀ x : s, (Q x).Ring))) :=
  idealReducedBaseAlgebra C (∀ x : s, (Q x).Ring) I

def liftedCoverReductionMap
    (e : (C ⧸ I) ⊗[C] (∀ x : s, (Q x).Ring) ≃ₐ[C ⧸ I]
      (∀ x : s, Localization.Away (x : A))) :
    A →ₐ[C ⧸ I] ((∀ x : s, (Q x).Ring) ⧸
      I.map (algebraMap C (∀ x : s, (Q x).Ring))) := by
  let S := ∀ x : s, (Q x).Ring
  letI : Algebra.IsPushout C S (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
    idealReducedBase_isPushout C S I
  letI : Algebra.IsPushout C (C ⧸ I) S (S ⧸ I.map (algebraMap C S)) :=
    Algebra.IsPushout.symm inferInstance
  exact (Algebra.IsPushout.equiv C (C ⧸ I) S
    (S ⧸ I.map (algebraMap C S))).toAlgHom.comp
      (e.symm.toAlgHom.comp (AlgHom.pi (R := C ⧸ I) (A := fun x : s => Localization.Away (x : A)) fun x : s =>
        IsScalarTower.toAlgHom (C ⧸ I) A (Localization.Away (x : A))))

@[simp] theorem liftedCoverReductionMap_scalar
    (e : (C ⧸ I) ⊗[C] (∀ x : s, (Q x).Ring) ≃ₐ[C ⧸ I]
      (∀ x : s, Localization.Away (x : A))) (c : C ⧸ I) :
    liftedCoverReductionMap C I A s Q e (algebraMap (C ⧸ I) A c) =
      algebraMap (C ⧸ I) ((∀ x : s, (Q x).Ring) ⧸
        I.map (algebraMap C (∀ x : s, (Q x).Ring))) c :=
  (liftedCoverReductionMap C I A s Q e).commutes c

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.liftedCoverReductionMap
#print axioms VasiuICM.EtaleDeformation.liftedCoverReductionMap_scalar
