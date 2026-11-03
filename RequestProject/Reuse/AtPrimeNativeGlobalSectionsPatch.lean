import RequestProject.Reuse.AtPrimeNativeKernelCompatibility
import RequestProject.Reuse.AtPrimeNativeKernelActions
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]

/-- Genuine native global sections, with their Spec-base action, are the literal produced patch module. -/
def atPrimeNativeGlobalSectionsPatchEquiv :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := nativeSpecSectionAlgebra A (g ≫ (pairOpen A x y).ι) ⊤
    letI := awayRightAlgebra x y
    letI := awayLeftAlgebra x y
    letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
      (Localization.Away x) (atPrimeLeftChartValue R q x y)
    letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
      (Localization.Away y) (atPrimeRightChartValue R q x y)
    letI := Module.compHom Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)
      (algebraMap (Localization.AtPrime q) (Localization.Away x))
    letI := Module.compHom Γ(D,g ⁻¹ᵁ pairRightAffine A x y)
      (algebraMap (Localization.AtPrime q) (Localization.Away y))
    Γ(D,⊤) ≃ₗ[Localization.AtPrime q]
      twoOpenPatchModule x y Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)
        Γ(D,g ⁻¹ᵁ pairRightAffine A x y) (atPrimeNativeOverlapTransition R q x y g) := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := nativeSpecSectionAlgebra A (g ≫ (pairOpen A x y).ι) ⊤
  letI := awayRightAlgebra x y
  letI := awayLeftAlgebra x y
  letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
    (Localization.Away x) (atPrimeLeftChartValue R q x y)
  letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
    (Localization.Away y) (atPrimeRightChartValue R q x y)
  letI := Module.compHom Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)
    (algebraMap (Localization.AtPrime q) (Localization.Away x))
  letI := Module.compHom Γ(D,g ⁻¹ᵁ pairRightAffine A x y)
    (algebraMap (Localization.AtPrime q) (Localization.Away y))
  exact (nativeSpecGlobalPairEquiv A (g ≫ (pairOpen A x y).ι)
      (g ⁻¹ᵁ pairLeftAffine A x y) (g ⁻¹ᵁ pairRightAffine A x y)
      (pairPreimageCover_sup A x y g)).trans
    (nativePairKernelPatchEquiv (Localization.AtPrime q) x y
      (g ≫ (pairOpen A x y).ι) (g ⁻¹ᵁ pairLeftAffine A x y)
      (g ⁻¹ᵁ pairRightAffine A x y) (atPrimeNativeOverlapTransition R q x y g)
      (atPrimeNativeTransition_compatible_iff R q x y g)
      (atPrimeNativeLeftKernel_action R q x y g)
      (atPrimeNativeRightKernel_action R q x y g))

theorem atPrimeNativeGlobalSectionsPatchEquiv_fst (s : Γ(D,⊤)) :
    (atPrimeNativeGlobalSectionsPatchEquiv R q x y g s).val.1 =
      (D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairLeftAffine (CommRingCat.of (Localization.AtPrime q)) x y ≤ ⊤ from le_top)).op).hom s := rfl

theorem atPrimeNativeGlobalSectionsPatchEquiv_snd (s : Γ(D,⊤)) :
    (atPrimeNativeGlobalSectionsPatchEquiv R q x y g s).val.2 =
      (D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairRightAffine (CommRingCat.of (Localization.AtPrime q)) x y ≤ ⊤ from le_top)).op).hom s := rfl
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGlobalSectionsPatchEquiv
#print axioms VasiuICM.atPrimeNativeGlobalSectionsPatchEquiv_fst
#print axioms VasiuICM.atPrimeNativeGlobalSectionsPatchEquiv_snd
