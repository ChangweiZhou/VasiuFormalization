import RequestProject.Vasiu.OriginalMarkedClassifierPointedIso

/-! Equality transport between literal universal marked pullbacks. This is
only equality elimination on coefficient AlgHom, with actual projection and
ordered-marking readbacks, not a chosen geometric comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularIntegralLevelThree
open AbelianSchemeCore StandardModularUniversalProjectiveCurve
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]

def universalMarkedPullbackEqIso (a b : CoordinateRing R0 →ₐ[R0] T) (h : a=b) :
    (universalMarkedPullbackObject R0 a).carrier ≅ (universalMarkedPullbackObject R0 b).carrier :=
  eqToIso (congrArg (fun c => (universalMarkedPullbackObject R0 c).carrier) h)

theorem universalMarkedPullbackEqIso_marked
    (a b : CoordinateRing R0 →ₐ[R0] T) (h : a=b) :
    OriginalMarkedCarrierComparison
      (universalMarkedPullbackObject R0 a) (universalMarkedPullbackObject R0 b)
      (universalMarkedPullbackFirst R0 a) (universalMarkedPullbackSecond R0 a)
      (universalMarkedPullbackFirst R0 b) (universalMarkedPullbackSecond R0 b)
      (universalMarkedPullbackEqIso R0 a b h) := by
  cases h
  simp [universalMarkedPullbackEqIso, OriginalMarkedCarrierComparison]

@[reassoc] theorem universalMarkedPullbackEqIso_projection
    (a b : CoordinateRing R0 →ₐ[R0] T) (h : a=b) :
    (universalMarkedPullbackEqIso R0 a b h).hom ≫
      pullback.fst (universalAbelianScheme R0).hom (Spec.map (CommRingCat.ofHom b.toRingHom)) =
    pullback.fst (universalAbelianScheme R0).hom (Spec.map (CommRingCat.ofHom a.toRingHom)) := by
  cases h
  simp [universalMarkedPullbackEqIso]
end VasiuICM.StandardModularIntegralLevelThree

namespace VasiuICM.AbelianSchemeCore
variable {T : Type} [CommRing T]

theorem originalMarkedCarrierComparison_trans
    (A B C : AbelianSchemeCore (Spec (.of T)))
    (P Q : SchemeHomOver (𝟙 (Spec (.of T))) A.hom)
    (P' Q' : SchemeHomOver (𝟙 (Spec (.of T))) B.hom)
    (P'' Q'' : SchemeHomOver (𝟙 (Spec (.of T))) C.hom)
    (e : A.carrier ≅ B.carrier) (f : B.carrier ≅ C.carrier)
    (he : OriginalMarkedCarrierComparison A B P Q P' Q' e)
    (hf : OriginalMarkedCarrierComparison B C P' Q' P'' Q'' f) :
    OriginalMarkedCarrierComparison A C P Q P'' Q'' (e ≪≫ f) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Iso.trans_hom,Category.assoc,hf.1] using! he.1
  · simpa only [Iso.trans_hom,← Category.assoc,he.2.1] using! hf.2.1
  · simpa only [Iso.trans_hom,← Category.assoc,he.2.2.1] using! hf.2.2.1
  · simpa only [Iso.trans_hom,← Category.assoc,he.2.2.2] using! hf.2.2.2
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullbackEqIso_projection
#print axioms VasiuICM.AbelianSchemeCore.originalMarkedCarrierComparison_trans
