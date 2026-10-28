import RequestProject.Vasiu.ProjectiveIdealCompletedSectionsToTower
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule projectiveIdealPowerSectionsAlgebra
  projectiveIdealOriginalSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealCompletedSectionsToTower_coordinate
    (x : AdicCompletion a Γ(I.subscheme,⊤)) (n : ℕ) :
    (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n
      ((projectiveIdealCompletedSectionsToTower N R I a x).val n)).val =
      (projectiveIdealOriginalSectionsCocycleLinear N R I).reduceModIdeal (a^(n+1))
        (x.val (n+1)) := by
  let z := projectiveIdealCompletedSectionsToTower N R I a x
  have hz := projectiveIdealPowerSectionsTowerToCompletedKernel_readback N R I a
    ⟨z.val,z.property⟩ n
  have he := (projectiveIdealPowerCompatibleSectionsCompletedKernelLinearEquiv N R I a).apply_symm_apply
    (projectiveIdealCompletedSectionsToKernel N R I a x)
  calc
    _ = (projectiveIdealPowerSectionsTowerToCompletedKernel N R I a ⟨z.val,z.property⟩).val.val (n+1) := hz.symm
    _ = (projectiveIdealCompletedSectionsToKernel N R I a x).val.val (n+1) :=
      congrArg (fun y => y.val.val (n+1)) he
    _ = _ := projectiveIdealCompletedSectionsToKernel_coordinate N R I a x n

end VasiuICM
#print axioms VasiuICM.projectiveIdealCompletedSectionsToTower_coordinate
