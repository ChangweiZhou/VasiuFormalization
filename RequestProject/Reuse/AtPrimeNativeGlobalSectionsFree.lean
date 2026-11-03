import RequestProject.Reuse.AtPrimeNativeGlobalSectionsPatch
import RequestProject.Reuse.NativeAffineChartValueProjective
import RequestProject.Reuse.TwoOpenPatchFree
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]

variable [Flat g] [LocallyOfFinitePresentation g]

theorem atPrimeNativeGlobalSections_finite_free [IsNoetherianRing (Localization.AtPrime q)]
    (hx : IsSMulRegular (Localization.AtPrime q) x)
    (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
    (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span ({x,y} : Set (Localization.AtPrime q))) :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := nativeSpecSectionAlgebra A (g ≫ (pairOpen A x y).ι) ⊤
    Module.Finite (Localization.AtPrime q) Γ(D,⊤) ∧
      Module.Free (Localization.AtPrime q) Γ(D,⊤) := by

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
  have hleft := nativeAffineSections_viaChartValue_finite_projective g
    (pairLeftAffine A x y) (Localization.Away x) (atPrimeLeftChartValue R q x y)
  have hright := nativeAffineSections_viaChartValue_finite_projective g
    (pairRightAffine A x y) (Localization.Away y) (atPrimeRightChartValue R q x y)
  letI : Module.Finite (Localization.Away x) Γ(D,g ⁻¹ᵁ pairLeftAffine A x y) := hleft.1
  letI : Module.Projective (Localization.Away x) Γ(D,g ⁻¹ᵁ pairLeftAffine A x y) := hleft.2.2
  letI : Module.Finite (Localization.Away y) Γ(D,g ⁻¹ᵁ pairRightAffine A x y) := hright.1
  letI : Module.Projective (Localization.Away y) Γ(D,g ⁻¹ᵁ pairRightAffine A x y) := hright.2.2
  let E := twoOpenPatchModule x y Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)
    Γ(D,g ⁻¹ᵁ pairRightAffine A x y) (atPrimeNativeOverlapTransition R q x y g)
  letI : Module.Finite (Localization.AtPrime q) E :=
    twoOpenPatchModule_finite x y _ _ _ hx hy
  letI : Module.Free (Localization.AtPrime q) E :=
    twoOpenPatchModule_free x y _ _ _ hx hy hm
  let e := atPrimeNativeGlobalSectionsPatchEquiv R q x y g
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    Module.Free.of_equiv e.symm⟩
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGlobalSections_finite_free
