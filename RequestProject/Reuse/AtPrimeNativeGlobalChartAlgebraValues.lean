import RequestProject.Reuse.AtPrimeNativeGlobalRestrictionLocalization
import RequestProject.Reuse.TwoOpenPatchRecoverX
import RequestProject.Reuse.TwoOpenPatchRecoverY
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]

def atPrimeNativeLeftGlobalChartAlgEquiv :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := ((D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairLeftAffine A x y ≤ ⊤ from le_top)).op).hom).toAlgebra
    Localization.Away (nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι) ⊤ x) ≃ₐ[Γ(D,⊤)] Γ(D,g ⁻¹ᵁ pairLeftAffine A x y) := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := ((D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairLeftAffine A x y ≤ ⊤ from le_top)).op).hom).toAlgebra
  letI := atPrimeNativeLeftGlobalRestriction_isLocalization R q x y g
  exact IsLocalization.algEquiv (Submonoid.powers (nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι) ⊤ x))
    (Localization.Away (nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι) ⊤ x)) Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)

theorem atPrimeNativeLeftGlobalChartAlgEquiv_algebraMap (h : Γ(D,⊤)) :
    atPrimeNativeLeftGlobalChartAlgEquiv R q x y g
      (algebraMap Γ(D,⊤) (Localization.Away
        (nativeSpecSectionMap (CommRingCat.of (Localization.AtPrime q))
          (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) ⊤ x)) h) =
      (D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairLeftAffine (CommRingCat.of (Localization.AtPrime q)) x y ≤ ⊤ from le_top)).op).hom h := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := (D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairLeftAffine A x y ≤ ⊤ from le_top)).op).hom.toAlgebra
  exact (atPrimeNativeLeftGlobalChartAlgEquiv R q x y g).commutes h

def atPrimeNativeRightGlobalChartAlgEquiv :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := ((D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairRightAffine A x y ≤ ⊤ from le_top)).op).hom).toAlgebra
    Localization.Away (nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι) ⊤ y) ≃ₐ[Γ(D,⊤)] Γ(D,g ⁻¹ᵁ pairRightAffine A x y) := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := ((D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairRightAffine A x y ≤ ⊤ from le_top)).op).hom).toAlgebra
  letI := atPrimeNativeRightGlobalRestriction_isLocalization R q x y g
  exact IsLocalization.algEquiv (Submonoid.powers (nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι) ⊤ y))
    (Localization.Away (nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι) ⊤ y)) Γ(D,g ⁻¹ᵁ pairRightAffine A x y)

theorem atPrimeNativeRightGlobalChartAlgEquiv_algebraMap (h : Γ(D,⊤)) :
    atPrimeNativeRightGlobalChartAlgEquiv R q x y g
      (algebraMap Γ(D,⊤) (Localization.Away
        (nativeSpecSectionMap (CommRingCat.of (Localization.AtPrime q))
          (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) ⊤ y)) h) =
      (D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairRightAffine (CommRingCat.of (Localization.AtPrime q)) x y ≤ ⊤ from le_top)).op).hom h := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := (D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairRightAffine A x y ≤ ⊤ from le_top)).op).hom.toAlgebra
  exact (atPrimeNativeRightGlobalChartAlgEquiv R q x y g).commutes h

end VasiuICM
#print axioms VasiuICM.atPrimeNativeLeftGlobalChartAlgEquiv
#print axioms VasiuICM.atPrimeNativeLeftGlobalChartAlgEquiv_algebraMap
#print axioms VasiuICM.atPrimeNativeRightGlobalChartAlgEquiv
#print axioms VasiuICM.atPrimeNativeRightGlobalChartAlgEquiv_algebraMap
