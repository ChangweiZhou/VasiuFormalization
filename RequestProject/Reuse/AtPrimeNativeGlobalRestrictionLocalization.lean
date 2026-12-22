import RequestProject.Reuse.AtPrimeNativeGlobalSectionsPatch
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

theorem atPrimeNativeLeftGlobalRestriction_isLocalization :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := ((D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairLeftAffine A x y ≤ ⊤ from le_top)).op).hom).toAlgebra
    IsLocalization.Away
      (nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι) ⊤ x) Γ(D,g ⁻¹ᵁ pairLeftAffine A x y) := by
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
  letI : Algebra (Localization.AtPrime q) Γ(D,g ⁻¹ᵁ pairLeftAffine A x y) :=
    ((algebraMap (Localization.Away x) Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)).comp
      (algebraMap (Localization.AtPrime q) (Localization.Away x))).toAlgebra
  let rho := (D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairLeftAffine A x y ≤ ⊤ from le_top)).op).hom
  letI := rho.toAlgebra
  letI : IsScalarTower (Localization.AtPrime q) Γ(D,⊤) Γ(D,g ⁻¹ᵁ pairLeftAffine A x y) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      have ha := atPrimeNativeLeftKernel_action R q x y g a (1 : Γ(D,g ⁻¹ᵁ pairLeftAffine A x y))
      simp only [Algebra.smul_def, mul_one] at ha
      have hr := nativeSpecSectionMap_restrict A (g ≫ (pairOpen A x y).ι)
        (show g ⁻¹ᵁ pairLeftAffine A x y ≤ ⊤ from le_top) a
      exact ha.trans hr.symm
  let e := atPrimeNativeGlobalSectionsPatchEquiv R q x y g
  let proj := twoOpenPatchFst x y Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)
    Γ(D,g ⁻¹ᵁ pairRightAffine A x y) (atPrimeNativeOverlapTransition R q x y g)
  letI : IsLocalizedModule (Submonoid.powers x) proj :=
    twoOpenPatchFst_isLocalizedModule x y _ _ _
  have hl : IsLocalizedModule (Submonoid.powers x) (proj.comp e.toLinearMap) := inferInstance
  have heq : (IsScalarTower.toAlgHom (Localization.AtPrime q) Γ(D,⊤) Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)).toLinearMap =
      proj.comp e.toLinearMap := by
    ext s
    rfl
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid Γ(D,⊤) (Submonoid.powers x)) Γ(D,g ⁻¹ᵁ pairLeftAffine A x y) :=
    isLocalizedModule_iff_isLocalization.mp (heq.symm ▸ hl)
  simpa only [Algebra.algebraMapSubmonoid_powers] using! hloc

theorem atPrimeNativeRightGlobalRestriction_isLocalization :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := ((D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairRightAffine A x y ≤ ⊤ from le_top)).op).hom).toAlgebra
    IsLocalization.Away
      (nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι) ⊤ y) Γ(D,g ⁻¹ᵁ pairRightAffine A x y) := by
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
  letI : Algebra (Localization.AtPrime q) Γ(D,g ⁻¹ᵁ pairRightAffine A x y) :=
    ((algebraMap (Localization.Away y) Γ(D,g ⁻¹ᵁ pairRightAffine A x y)).comp
      (algebraMap (Localization.AtPrime q) (Localization.Away y))).toAlgebra
  let rho := (D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairRightAffine A x y ≤ ⊤ from le_top)).op).hom
  letI := rho.toAlgebra
  letI : IsScalarTower (Localization.AtPrime q) Γ(D,⊤) Γ(D,g ⁻¹ᵁ pairRightAffine A x y) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      have ha := atPrimeNativeRightKernel_action R q x y g a (1 : Γ(D,g ⁻¹ᵁ pairRightAffine A x y))
      simp only [Algebra.smul_def, mul_one] at ha
      have hr := nativeSpecSectionMap_restrict A (g ≫ (pairOpen A x y).ι)
        (show g ⁻¹ᵁ pairRightAffine A x y ≤ ⊤ from le_top) a
      exact ha.trans hr.symm
  let e := atPrimeNativeGlobalSectionsPatchEquiv R q x y g
  let proj := twoOpenPatchSnd x y Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)
    Γ(D,g ⁻¹ᵁ pairRightAffine A x y) (atPrimeNativeOverlapTransition R q x y g)
  letI : IsLocalizedModule (Submonoid.powers y) proj :=
    twoOpenPatchSnd_isLocalizedModule x y _ _ _
  have hl : IsLocalizedModule (Submonoid.powers y) (proj.comp e.toLinearMap) := inferInstance
  have heq : (IsScalarTower.toAlgHom (Localization.AtPrime q) Γ(D,⊤) Γ(D,g ⁻¹ᵁ pairRightAffine A x y)).toLinearMap =
      proj.comp e.toLinearMap := by
    ext s
    rfl
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid Γ(D,⊤) (Submonoid.powers y)) Γ(D,g ⁻¹ᵁ pairRightAffine A x y) :=
    isLocalizedModule_iff_isLocalization.mp (heq.symm ▸ hl)
  simpa only [Algebra.algebraMapSubmonoid_powers] using! hloc

end VasiuICM
#print axioms VasiuICM.atPrimeNativeLeftGlobalRestriction_isLocalization
#print axioms VasiuICM.atPrimeNativeRightGlobalRestriction_isLocalization
