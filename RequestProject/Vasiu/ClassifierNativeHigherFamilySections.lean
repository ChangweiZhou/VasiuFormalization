import RequestProject.Vasiu.ClassifierNativeHigherFamilyEquality

/-! Whole higher-quotient families respect literal equality of the original
marked source and heterogeneous equality of its actual input sections.
This symbolic elimination avoids comparing concrete curve-transport proofs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R0 : Type) [CommRing R0] {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]

theorem classifierNativeHigherSections_heq
    (M L : OriginalMarkedFamily R) (hML : M=L)
    (U V : SchemeHomOver (𝟙 (Spec (.of R))) M.family.hom)
    (U' V' : SchemeHomOver (𝟙 (Spec (.of R))) L.family.hom)
    (hU : HEq U U') (hV : HEq V V')
    (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
    (hu hu' : IsUnit ((d*(3*N) : ℕ) : R))
    (hb : (projectiveCommGroupScheme (classifierNativeCurve R0 M)).IsDrinfeldBasisOver
      (d*(3*N)) (𝟙 _) (classifierNativeSection R0 M U) (classifierNativeSection R0 M V))
    (hb' : (projectiveCommGroupScheme (classifierNativeCurve R0 L)).IsDrinfeldBasisOver
      (d*(3*N)) (𝟙 _) (classifierNativeSection R0 L U') (classifierNativeSection R0 L V')) :
    HEq (nativeCyclicHigherMarkedFirst (classifierNativeCurve R0 M) d N hd hu
      (classifierNativeSection R0 M U) (classifierNativeSection R0 M V) hb)
      (nativeCyclicHigherMarkedFirst (classifierNativeCurve R0 L) d N hd hu'
        (classifierNativeSection R0 L U') (classifierNativeSection R0 L V') hb') ∧
    HEq (nativeCyclicHigherMarkedSecond (classifierNativeCurve R0 M) d N hd hu
      (classifierNativeSection R0 M U) (classifierNativeSection R0 M V) hb)
      (nativeCyclicHigherMarkedSecond (classifierNativeCurve R0 L) d N hd hu'
        (classifierNativeSection R0 L U') (classifierNativeSection R0 L V') hb') := by
  cases hML
  cases hU
  cases hV
  exact ⟨HEq.rfl,HEq.rfl⟩

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeHigherSections_heq
