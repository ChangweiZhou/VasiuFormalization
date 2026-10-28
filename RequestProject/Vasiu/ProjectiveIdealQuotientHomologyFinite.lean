import RequestProject.Vasiu.ProjectiveIdealProducedFinAugmentation
import RequestProject.Vasiu.ProjectiveIdealInitialShortExact
import RequestProject.Vasiu.CochainZeroKernelFinite

/-! Finiteness for the actual quotient-chart cochain complex of the ORIGINAL
projective ideal sheaf. Its one common homogeneous presentation is produced. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

theorem projectiveIdealQuotientCechHomology_finite (hN : 0 < N) (q : ℕ) :
    Module.Finite R ((projectiveIdealQuotientCechComplex N R I).homology q) := by
  obtain ⟨m,d,F,hF,hgen,himage⟩ :=
    projectiveIdeal_exists_fin_laurent_augmentation_presentations N R I
  let S := projectiveIdealInitialShortComplex N R I m d F hF himage
  letI : Module.Finite R (S.X₁.homology (q+1)) :=
    orderedLaurentImageHomology_finite R N (fun a => (d a : ℤ)) (fun _ : Unit => 0)
      (polynomialFiniteAugmentationMatrix R N m F)
      (polynomialFiniteAugmentationMatrix_homogeneous R N m (fun a => (d a : ℤ)) F
        (fun a => hF a)) 0 hN (q+1)
  letI : Module.Finite R (S.X₂.homology q) :=
    orderedLaurentShiftedCochain_homology_finite R N (fun _ : Unit => 0) 0 hN q
  exact cochainHomology_finite_dimensionShift S
    (projectiveIdealInitialShortComplex_shortExact N R I m d F hF himage) q

theorem projectiveIdealQuotientCechZeroKernel_finite (hN : 0 < N) :
    Module.Finite R (LinearMap.ker ((projectiveIdealQuotientCechComplex N R I).d 0 1).hom) := by
  letI : Module.Finite R ((projectiveIdealQuotientCechComplex N R I).homology 0) :=
    projectiveIdealQuotientCechHomology_finite N R I hN 0
  exact cochainZeroKernel_finite (projectiveIdealQuotientCechComplex N R I)

end VasiuICM
#print axioms VasiuICM.projectiveIdealQuotientCechHomology_finite
#print axioms VasiuICM.projectiveIdealQuotientCechZeroKernel_finite
