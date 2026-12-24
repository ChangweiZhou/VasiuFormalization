import RequestProject.Vasiu.NativeCubicCyclicLocalQuotientGluedReadback

/-! Actual global cyclic quotient invariance, proved on the original stable
source cover from the literal invariant-ring quotient maps. No global action
invariance or graph-isomorphism hypothesis is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

@[reassoc] theorem nativeCyclicLocalQuotientProjection_invariant (b : Fin 2)
    (c : Multiplicative (ZMod n)) :
    (nativeCyclicChartAction W n hu P Q hn hb (b.val : ZMod n) c).asIso.hom.left ≫
      nativeCyclicLocalQuotientProjection W n hu P Q hn hb b =
        nativeCyclicLocalQuotientProjection W n hu P Q hn hb b := by
  unfold nativeCyclicLocalQuotientProjection nativeCyclicChartQuotientProjection
  rw [affineAutInvariantQuotientProjection_invariant_assoc]

@[reassoc] theorem nativeCyclicGluedQuotientProjection_invariant
    (c : Multiplicative (ZMod n)) :
    nativeCyclicAmbientTranslation W n P Q hn hb c ≫
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb =
        nativeCyclicGluedQuotientProjection W n hu P Q hn hb := by
  apply (nativeCyclicSourceOpenCover W n hu P Q hn hb).hom_ext
  intro b
  change Fin 2 at b
  change (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).ι ≫
      (nativeCyclicAmbientTranslation W n P Q hn hb c ≫
        nativeCyclicGluedQuotientProjection W n hu P Q hn hb) =
    (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).ι ≫
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb
  rw [← Category.assoc,← nativeCyclicChartAction_ambient,
    Category.assoc]
  simp only [nativeCyclicLocalQuotientProjection_glued,
    nativeCyclicLocalQuotientProjection_invariant_assoc]


end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientProjection_invariant
