import RequestProject.Vasiu.TildeCokernelSections
import RequestProject.Vasiu.FrameCokernelCoordinates

/-! # The actual affine principal sheaf quotient has the expected sections

This is the cokernel in the actual module-sheaf category on Spec C of
the tilde of multiplication by t. Its global sections are C/(t), with the
original sheaf projection identified with the residue-class map.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

variable (C : CommRingCat.{u})

/-- The original linear multiplication map on the affine coordinate ring. -/
def principalMultiplication (t : C) : ModuleCat.of C C ⟶ ModuleCat.of C C :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton C C t)

/-- The principal quotient as an actual module sheaf on Spec C. -/
def affinePrincipalQuotient (t : C) : (Spec C).Modules :=
  cokernel ((tilde.functor C).map (principalMultiplication C t))

/-- Global sections of the actual affine sheaf cokernel are the literal
principal quotient of the original coordinate ring. -/
def affinePrincipalQuotientSectionsEquiv (t : C) :
    (moduleSpecΓFunctor (R := C)).obj (affinePrincipalQuotient C t) ≃ₗ[C]
      C ⧸ Ideal.span {t} :=
  (tildeCokernelSectionsIso (principalMultiplication C t)).toLinearEquiv.trans
    (frameCokernelEquiv (LinearEquiv.refl C C)
      (LinearMap.toSpanSingleton C C t) t (by simp))

end VasiuICM

#print axioms VasiuICM.affinePrincipalQuotient
#print axioms VasiuICM.affinePrincipalQuotientSectionsEquiv
