import RequestProject.Vasiu.MarkedCoefficientBasisReceiver

/-! Actual inverse to coefficient projection on sections over a fixed test.
This uses the proved cartesian projective coefficient square, not freeness. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
open WeierstrassCubic
variable {A B : Type} [CommRing A] [CommRing B]
local instance (P : MarkedPresentation A) : P.curve.IsElliptic := P.curve_isElliptic
local instance (Q : MarkedPresentation B) : Q.curve.IsElliptic := Q.curve_isElliptic
variable (P : MarkedPresentation A) (f : A →+* B) (Q : MarkedPresentation B) (h : P.map f = Q)
variable {X : Scheme} (t : X ⟶ Spec (.of B))

def coefficientLiftSection
    (s : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism P.curve)) :
    SchemeHomOver t (structureMorphism Q.curve) :=
  ⟨pullback.lift s.val t s.property ≫ (P.coefficientFamilyIsoOfEq f Q h).inv, by
    have he := P.coefficientFamilyIsoOfEq_over f Q h
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]⟩

@[simp] theorem coefficientProject_lift
    (s : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism P.curve)) :
    P.coefficientProjectSection f Q h t (P.coefficientLiftSection f Q h t s) = s := by
  apply Subtype.ext
  simp only [coefficientProjectSection, coefficientLiftSection, coefficientCarrierMap,
    Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]

 theorem coefficientProjectSection_injective :
    Function.Injective (P.coefficientProjectSection f Q h t) := by
  intro s u hsu
  apply Subtype.ext
  apply (cancel_mono (P.coefficientFamilyIsoOfEq f Q h).hom).mp
  apply pullback.hom_ext
  · simpa only [coefficientProjectSection, coefficientCarrierMap, Category.assoc] using!
      congrArg Subtype.val hsu
  · rw [Category.assoc, coefficientFamilyIsoOfEq_over, s.property,
      Category.assoc, coefficientFamilyIsoOfEq_over, u.property]

@[simp] theorem coefficientLift_project
    (s : SchemeHomOver t (structureMorphism Q.curve)) :
    P.coefficientLiftSection f Q h t (P.coefficientProjectSection f Q h t s) = s := by
  apply P.coefficientProjectSection_injective f Q h t
  exact P.coefficientProject_lift f Q h t _

 theorem coefficientLiftSection_basis (n : ℕ)
    (s u : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism P.curve))
    (hb : (projectiveCommGroupScheme P.curve).IsDrinfeldBasisOver n
      (t ≫ Spec.map (CommRingCat.ofHom f)) s u) :
    (projectiveCommGroupScheme Q.curve).IsDrinfeldBasisOver n t
      (P.coefficientLiftSection f Q h t s) (P.coefficientLiftSection f Q h t u) := by
  apply (P.coefficientProjectSection_basis_iff f Q h t n _ _).mpr
  simpa only [coefficientProject_lift] using! hb

/-- Exact lower-marking equations lift uniquely as well. -/
theorem coefficientLiftSection_lower (n : ℕ)
    (s : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism P.curve))
    (v : SchemeHomOver t (structureMorphism Q.curve))
    (hs : ((projectiveCommGroupScheme P.curve).toAnthropicRelativeGroupLaw.nsmul
      (t ≫ Spec.map (CommRingCat.ofHom f)) n s).val =
        v.val ≫ P.coefficientCarrierMap f Q h) :
    ((projectiveCommGroupScheme Q.curve).toAnthropicRelativeGroupLaw.nsmul t n
      (P.coefficientLiftSection f Q h t s)).val = v.val := by
  have hp : P.coefficientProjectSection f Q h t
      ((projectiveCommGroupScheme Q.curve).toAnthropicRelativeGroupLaw.nsmul t n
        (P.coefficientLiftSection f Q h t s)) = P.coefficientProjectSection f Q h t v := by
    apply Subtype.ext
    change _ ≫ P.coefficientCarrierMap f Q h = _
    rw [coefficientProjectSection_nsmul, coefficientProject_lift]
    exact hs
  exact congrArg Subtype.val (P.coefficientProjectSection_injective f Q h t hp)
end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.coefficientLiftSection
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.coefficientProjectSection_injective
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.coefficientLiftSection_basis
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.coefficientLiftSection_lower
