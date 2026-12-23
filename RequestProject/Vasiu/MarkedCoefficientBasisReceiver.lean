import RequestProject.Vasiu.MarkedPresentationCoefficientFamilyIso
import RequestProject.Vasiu.StandardModularLevelThreeMarkedGroupIsomorphism
import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldBasis

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
open WeierstrassCubic
variable {A B : Type} [CommRing A] [CommRing B]
local instance (P : MarkedPresentation A) : P.curve.IsElliptic := P.curve_isElliptic
local instance (Q : MarkedPresentation B) : Q.curve.IsElliptic := Q.curve_isElliptic
variable (P : MarkedPresentation A) (f : A →+* B) (Q : MarkedPresentation B) (h : P.map f = Q)

def coefficientCarrierMap : projectiveScheme Q.curve ⟶ projectiveScheme P.curve :=
  (P.coefficientFamilyIsoOfEq f Q h).hom ≫
    pullback.fst (structureMorphism P.curve) (Spec.map (CommRingCat.ofHom f))

@[reassoc] theorem coefficientCarrierMap_over :
    P.coefficientCarrierMap f Q h ≫ structureMorphism P.curve =
      structureMorphism Q.curve ≫ Spec.map (CommRingCat.ofHom f) := by
  subst Q
  simpa [coefficientCarrierMap, coefficientFamilyIsoOfEq, coefficientFamilyIso] using!
    projectiveCoefficientMap_over P.curve f

@[reassoc] theorem coefficientCarrierMap_first :
    Q.firstSection ≫ P.coefficientCarrierMap f Q h =
      Spec.map (CommRingCat.ofHom f) ≫ P.firstSection := by
  subst Q
  simpa [coefficientCarrierMap, coefficientFamilyIsoOfEq, coefficientFamilyIso] using!
    P.firstSection_coefficientFamily f

@[reassoc] theorem coefficientCarrierMap_second :
    Q.secondSection ≫ P.coefficientCarrierMap f Q h =
      Spec.map (CommRingCat.ofHom f) ≫ P.secondSection := by
  subst Q
  simpa [coefficientCarrierMap, coefficientFamilyIsoOfEq, coefficientFamilyIso] using!
    P.secondSection_coefficientFamily f

variable {X : Scheme} (t : X ⟶ Spec (.of B))
def coefficientProjectSection (s : SchemeHomOver t (structureMorphism Q.curve)) :
    SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism P.curve) :=
  ⟨s.val ≫ P.coefficientCarrierMap f Q h, by
    rw [Category.assoc, coefficientCarrierMap_over, ← Category.assoc, s.property]⟩

 theorem coefficientProjectSection_basis_iff (n : ℕ)
    (s u : SchemeHomOver t (structureMorphism Q.curve)) :
    (projectiveCommGroupScheme Q.curve).IsDrinfeldBasisOver n t s u ↔
      (projectiveCommGroupScheme P.curve).IsDrinfeldBasisOver n
        (t ≫ Spec.map (CommRingCat.ofHom f))
        (P.coefficientProjectSection f Q h t s) (P.coefficientProjectSection f Q h t u) := by
  subst Q
  simpa [coefficientProjectSection, coefficientCarrierMap, coefficientFamilyIsoOfEq,
    coefficientFamilyIso, coefficientSectionOver] using!
    isDrinfeldBasisOver_projectiveCoefficient_iff P.curve f t n s u

 theorem coefficientProjectSection_nsmul (n : ℕ)
    (s : SchemeHomOver t (structureMorphism Q.curve)) :
    ((projectiveCommGroupScheme Q.curve).toAnthropicRelativeGroupLaw.nsmul t n s).val ≫
      P.coefficientCarrierMap f Q h =
      ((projectiveCommGroupScheme P.curve).toAnthropicRelativeGroupLaw.nsmul
        (t ≫ Spec.map (CommRingCat.ofHom f)) n
        (P.coefficientProjectSection f Q h t s)).val := by
  subst Q
  simpa [coefficientProjectSection, coefficientCarrierMap, coefficientFamilyIsoOfEq,
    coefficientFamilyIso, coefficientSectionOver] using!
    congrArg Subtype.val (coefficientSectionOver_nsmul P.curve f t n s)
end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.coefficientProjectSection_basis_iff
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.coefficientProjectSection_nsmul
