import RequestProject.Vasiu.AdicCompletionControlledExactness
import RequestProject.Vasiu.OrderedLaurentImageUniformStrictness
import RequestProject.Vasiu.ProjectiveIdealInitialShortExact
import RequestProject.Vasiu.ProjectiveIdealProducedFinAugmentation

/-! Degreewise exactness of the completion of the ORIGINAL projective
ideal's produced image/free/quotient row. Uniform inverse-image filtration
control is proved from the same polynomial matrix. No Laurent term is
asserted finite over R, and no cohomology/completion comparison is claimed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

theorem projectiveIdeal_exists_completed_exact_initial_row (J : Ideal R) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin N) R)
      (hF : ∀ a, (F a).IsHomogeneous (d a))
      (himage : ∀ (K : Finset (Fin N)) (hK : K.Nonempty)
        (y : partialLaurentWeightComponent N K R 0),
        y ∈ projectiveIdealLaurentOverlap N K R I hK ↔
          y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N K R
            (fun a => (d a : ℤ)) F (fun a => hF a) 0)),
      let S := projectiveIdealInitialShortComplex N R I m d F hF himage
      ∀ q, Function.Injective (AdicCompletion.map J (S.f.f q).hom) ∧
        Function.Exact (AdicCompletion.map J (S.f.f q).hom)
          (AdicCompletion.map J (S.g.f q).hom) ∧
        Function.Surjective (AdicCompletion.map J (S.g.f q).hom) := by
  obtain ⟨m,d,F,hF,hgen,himage⟩ :=
    projectiveIdeal_exists_fin_laurent_augmentation_presentations N R I
  refine ⟨m,d,F,hF,himage,?_⟩
  let S := projectiveIdealInitialShortComplex N R I m d F hF himage
  change ∀ q, Function.Injective (AdicCompletion.map J (S.f.f q).hom) ∧
    Function.Exact (AdicCompletion.map J (S.f.f q).hom)
      (AdicCompletion.map J (S.g.f q).hom) ∧
    Function.Surjective (AdicCompletion.map J (S.g.f q).hom)
  have hS := projectiveIdealInitialShortComplex_shortExact N R I m d F hF himage
  obtain ⟨k,hk⟩ := orderedLaurentImageCochainInclusion_uniform_strict R N J
    (fun a => (d a : ℤ)) (fun _ : Unit => 0)
    (polynomialFiniteAugmentationMatrix R N m F)
    (polynomialFiniteAugmentationMatrix_homogeneous R N m (fun a => (d a : ℤ)) F
      (fun a => hF a))
  intro q
  have hdegree := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS q
  have hstrict : ∀ n x, (S.f.f q).hom x ∈ J ^ (k+n) • (⊤ : Submodule R (S.X₂.X q)) →
      x ∈ J ^ n • (⊤ : Submodule R (S.X₁.X q)) := hk 0 q
  have hex : Function.Exact (S.f.f q).hom (S.g.f q).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hdegree.exact
  have hsurj : Function.Surjective (S.g.f q).hom := hdegree.moduleCat_surjective_g
  exact ⟨adicCompletion_map_injective_of_uniform_strict J (S.f.f q).hom k hstrict,
    adicCompletion_map_exact_of_uniform_strict hex hsurj hstrict,
    AdicCompletion.map_surjective J hsurj⟩

end VasiuICM
#print axioms VasiuICM.projectiveIdeal_exists_completed_exact_initial_row
