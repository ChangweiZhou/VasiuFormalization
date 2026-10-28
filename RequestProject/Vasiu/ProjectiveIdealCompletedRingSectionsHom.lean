import RequestProject.Vasiu.ProjectiveIdealCompletedRingSectionsMap
import RequestProject.Vasiu.CompletionRingHomOfCoordinates
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] projectiveIdealOriginalSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

def projectiveIdealPowerCompatibleSectionsRingEvaluation (n : ℕ) :
    projectiveIdealPowerCompatibleSectionsSubring N R I a →+*
      Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤) where
  toFun z := z.val n
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def projectiveIdealCompletedRingSectionsHom :
    AdicCompletion (a.map (algebraMap R Γ(I.subscheme,⊤))) Γ(I.subscheme,⊤) →+*
      projectiveIdealPowerCompatibleSectionsSubring N R I a :=
  completionRingHomOfCoordinates Γ(I.subscheme,⊤)
    (projectiveIdealPowerCompatibleSectionsSubring N R I a)
    (a.map (algebraMap R Γ(I.subscheme,⊤)))
    (projectiveIdealPowerCompatibleSectionsRingEvaluation N R I a)
    (fun x y h => Subtype.ext (funext h))
    (fun n => (pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
      (idealPowerCoefficientStructure a n)).appTop.hom)
    (projectiveIdealCompletedRingSectionsMap N R I a)
    (projectiveIdealCompletedRingSectionsMap_representative N R I a)

end VasiuICM
#print axioms VasiuICM.projectiveIdealCompletedRingSectionsHom
