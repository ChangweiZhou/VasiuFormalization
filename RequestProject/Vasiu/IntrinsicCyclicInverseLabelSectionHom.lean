import RequestProject.Vasiu.IntrinsicBasisCyclicTranslationAction
import RequestProject.Vasiu.NativeCyclicQuotientOperationInvariance

/-! Exact inverse-labelled cyclic section homomorphism used by the actual
local quotient graphs. The native translation is identified, not supplied;
there is no target group structure or global quotient premise here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable (n : ℕ) [NeZero n]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (hP : (schemeHomOverToOverHom P)^n=1)
variable (hQ : (schemeHomOverToOverHom Q)^n=1)

def cyclicInverseLabelSectionHom :
    Multiplicative (ZMod n) →* (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ G.overObj) where
  toFun c := G.drinfeldIndexHom (𝟙 _) P Q hP hQ
    (Multiplicative.ofAdd (-c.toAdd,0))
  map_one' := by
    change G.drinfeldIndexHom (𝟙 _) P Q hP hQ
      (Multiplicative.ofAdd (-(0 : ZMod n),0)) = 1
    rw [neg_zero]
    exact map_one _
  map_mul' a b := by
    let F := G.drinfeldIndexHom (𝟙 _) P Q hP hQ
    let x : Multiplicative (ZMod n × ZMod n) := Multiplicative.ofAdd (-a.toAdd,0)
    let y : Multiplicative (ZMod n × ZMod n) := Multiplicative.ofAdd (-b.toAdd,0)
    have hxy : Multiplicative.ofAdd (-(a*b).toAdd,(0 : ZMod n)) = x*y := by
      change (-(a.toAdd+b.toAdd),(0 : ZMod n)) = (-a.toAdd,0)+(-b.toAdd,0)
      exact Prod.ext (neg_add _ _) (zero_add 0).symm
    exact (congrArg F hxy).trans (F.map_mul x y)


@[simp] theorem cyclicInverseLabelSectionHom_apply (c : Multiplicative (ZMod n)) :
    G.cyclicInverseLabelSectionHom n P Q hP hQ c =
      G.drinfeldIndexHom (𝟙 _) P Q hP hQ
        (Multiplicative.ofAdd (-c.toAdd,0)) := rfl

theorem cyclicInverseLabelSectionHom_translation (c : Multiplicative (ZMod n)) :
    G.quotientLabelTranslation (G.cyclicInverseLabelSectionHom n P Q hP hQ) c =
      (G.cyclicBasisTranslation n P Q hP hQ (-c.toAdd)).hom := by
  simp only [quotientLabelTranslation,cyclicInverseLabelSectionHom_apply,
    cyclicBasisTranslation,sectionTranslationIso,
    schemeHomOverToOverHom_overHomToSchemeHomOver] <;> rfl

theorem cyclicInverseLabelSectionHom_action (c : Multiplicative (ZMod n)) :
    G.quotientLabelTranslation (G.cyclicInverseLabelSectionHom n P Q hP hQ) c =
      (G.cyclicBasisTranslationAction n P Q hP hQ c⁻¹).asIso.hom := by
  exact G.cyclicInverseLabelSectionHom_translation n P Q hP hQ c

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicInverseLabelSectionHom
#print axioms VasiuICM.CommGroupSchemeOver.cyclicInverseLabelSectionHom_translation
#print axioms VasiuICM.CommGroupSchemeOver.cyclicInverseLabelSectionHom_action
