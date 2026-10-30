import RequestProject.Vasiu.NativeCubicCyclicSourceIndexMaps
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicLocalGluingMap_zero :
    nativeCyclicLocalGluingMap W n hu P Q hn hb 0 =
    nativeCyclicSourceZeroMap W n hu P Q hn hb ≫
      nativeCyclicChartQuotientProjection W n hu P Q hn hb 0 ≫
        nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 0 := by
  unfold nativeCyclicLocalGluingMap nativeCyclicLocalQuotientProjection
    nativeCyclicSourceZeroMap
  rw [← Category.assoc]
  apply congrArg (fun k => k ≫ nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 0)
  exact eqToHom_naturality
    (fun c : ZMod n => nativeCyclicChartQuotientProjection W n hu P Q hn hb c)
    (show ((0 : ℕ) : ZMod n) = 0 from Nat.cast_zero)

theorem nativeCyclicLocalGluingMap_one :
    nativeCyclicLocalGluingMap W n hu P Q hn hb 1 =
    nativeCyclicSourceOneMap W n hu P Q hn hb ≫
      nativeCyclicChartQuotientProjection W n hu P Q hn hb 1 ≫
        nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 1 := by
  unfold nativeCyclicLocalGluingMap nativeCyclicLocalQuotientProjection
    nativeCyclicSourceOneMap
  rw [← Category.assoc]
  apply congrArg (fun k => k ≫ nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 1)
  exact eqToHom_naturality
    (fun c : ZMod n => nativeCyclicChartQuotientProjection W n hu P Q hn hb c)
    (show ((1 : ℕ) : ZMod n) = 1 from Nat.cast_one)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicLocalGluingMap_zero
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicLocalGluingMap_one
