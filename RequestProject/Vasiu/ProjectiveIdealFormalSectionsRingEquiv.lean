import RequestProject.Vasiu.ProjectiveIdealFormalSectionsLinearEquiv
import RequestProject.Vasiu.ProjectiveIdealCompletedRingSectionsHom

/-! Actual projective degree-zero formal functions as a RING equivalence:
native completion of the original Γ ring at the extended coefficient ideal
is the pointwise ring of compatible sections of the actual thickenings.
This is formal functions, not henselian algebraization or idempotent lifting. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] projectiveIdealOriginalSectionsAlgebra projectiveIdealPowerSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealCompletedRingSectionsHom_bijective (hN : 0 < N) :
    Function.Bijective (projectiveIdealCompletedRingSectionsHom N R I a) := by
  exact (projectiveIdealCompletedSectionsToTower_bijective N R I a hN).comp
    (coefficientCompletionExtendedIdealEquiv R Γ(I.subscheme,⊤) a).symm.bijective

def projectiveIdealFormalSectionsRingEquiv (hN : 0 < N) :
    AdicCompletion (a.map (algebraMap R Γ(I.subscheme,⊤))) Γ(I.subscheme,⊤) ≃+*
      projectiveIdealPowerCompatibleSectionsSubring N R I a :=
  RingEquiv.ofBijective (projectiveIdealCompletedRingSectionsHom N R I a)
    (projectiveIdealCompletedRingSectionsHom_bijective N R I a hN)

@[simp] theorem projectiveIdealFormalSectionsRingEquiv_apply (hN : 0 < N)
    (x : AdicCompletion (a.map (algebraMap R Γ(I.subscheme,⊤))) Γ(I.subscheme,⊤)) :
    projectiveIdealFormalSectionsRingEquiv N R I a hN x =
      projectiveIdealCompletedRingSectionsMap N R I a x := rfl

end VasiuICM
#print axioms VasiuICM.projectiveIdealFormalSectionsRingEquiv
