import RequestProject.Vasiu.ProjectiveIdealUnitQuotientCochain
import RequestProject.Vasiu.OrderedLaurentImageHomologyFinite

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] quotientCommRing quotientAlgebra quotientModule quotientTermModule
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (m : ℕ) (d : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin N) R)
variable (hF : ∀ a, (F a).IsHomogeneous (d a))
variable (himage : ∀ (J : Finset (Fin N)) (hJ : J.Nonempty) (y : partialLaurentWeightComponent N J R 0),
  y ∈ projectiveIdealLaurentOverlap N J R I hJ ↔
    y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N J R
      (fun a => (d a : ℤ)) F (fun a => hF a) 0))

/-- Actual initial row: the SAME polynomial augmentation image, the
rank-one shifted free complex, and the ORIGINAL quotient-chart complex. -/
def projectiveIdealInitialShortComplex : ShortComplex (CochainComplex (ModuleCat R) ℕ) :=
  ShortComplex.mk
    (orderedLaurentImageCochainInclusion R N (fun a => (d a : ℤ)) (fun _ : Unit => 0)
      (polynomialFiniteAugmentationMatrix R N m F)
      (polynomialFiniteAugmentationMatrix_homogeneous R N m (fun a => (d a : ℤ)) F
        (fun a => hF a)) 0)
    (projectiveIdealUnitQuotientCochainProjection N R I)
    (by
      apply HomologicalComplex.Hom.ext
      funext q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hk := projectiveIdealUnitQuotientTerm_ker_eq_range N R I m d F hF himage q
      have hx : x.val ∈ LinearMap.ker (projectiveIdealUnitQuotientTerm N R I q) := by
        rw [hk]
        exact x.property
      exact hx)

theorem projectiveIdealInitialShortComplex_shortExact :
    (projectiveIdealInitialShortComplex N R I m d F hF himage).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    intro x
    have hk := projectiveIdealUnitQuotientTerm_ker_eq_range N R I m d F hF himage q
    constructor
    · intro hx
      have hx' : x ∈ LinearMap.ker (projectiveIdealUnitQuotientTerm N R I q) := hx
      rw [hk] at hx'
      exact ⟨⟨x,hx'⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      have hy : y.val ∈ LinearMap.ker (projectiveIdealUnitQuotientTerm N R I q) := by
        rw [hk]
        exact y.property
      exact hy
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact Subtype.val_injective
  · apply (ModuleCat.epi_iff_surjective _).mpr
    exact projectiveIdealUnitQuotientTerm_surjective N R I q

end VasiuICM
#print axioms VasiuICM.projectiveIdealInitialShortComplex
#print axioms VasiuICM.projectiveIdealInitialShortComplex_shortExact
