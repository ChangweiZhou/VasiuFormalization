import RequestProject.Crystalline.MultiplicationByN

/-! Align an actual pointed carrier comparison across a BASE isomorphism
with the literal basechanged independently specified target group scheme.
No group law is transported to force compatibility. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.CommGroupSchemeOver
variable {S T : Scheme.{u}} (A : CommGroupSchemeOver T) (H : CommGroupSchemeOver S)
  (g : T ⟶ S) [IsIso g] (e : A.carrier ≅ H.carrier)

def carrierIsoToActualBaseChange : A.carrier ≅ (H.baseChange g).carrier :=
  haveI : IsIso (pullback.fst H.hom g) :=
    (IsPullback.of_hasPullback H.hom g).isIso_fst_of_isIso
  e ≪≫ (asIso (pullback.fst H.hom g)).symm

@[reassoc] theorem carrierIsoToActualBaseChange_hom_fst :
    (A.carrierIsoToActualBaseChange H g e).hom ≫ pullback.fst H.hom g = e.hom := by
  simp [carrierIsoToActualBaseChange]

theorem carrierIsoToActualBaseChange_over
    (hover : e.hom ≫ H.hom = A.hom ≫ g) :
    (A.carrierIsoToActualBaseChange H g e).hom ≫ (H.baseChange g).hom = A.hom := by
  apply (cancel_mono g).mp
  change ((A.carrierIsoToActualBaseChange H g e).hom ≫ pullback.snd H.hom g) ≫ g = _
  rw [Category.assoc,← pullback.condition,← Category.assoc,
    carrierIsoToActualBaseChange_hom_fst,hover]

theorem carrierIsoToActualBaseChange_point
    (hover : e.hom ≫ H.hom = A.hom ≫ g)
    (hpoint : A.one ≫ e.hom = g ≫ H.one) :
    A.one ≫ (A.carrierIsoToActualBaseChange H g e).hom = (H.baseChange g).one := by
  apply pullback.hom_ext
  · rw [Category.assoc,carrierIsoToActualBaseChange_hom_fst,hpoint,
      H.baseChange_one_comp_fst]
  · change (A.one ≫ (A.carrierIsoToActualBaseChange H g e).hom) ≫ (H.baseChange g).hom =
      (H.baseChange g).one ≫ (H.baseChange g).hom
    rw [Category.assoc,A.carrierIsoToActualBaseChange_over H g e hover,A.one_hom,
      (H.baseChange g).one_hom]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.carrierIsoToActualBaseChange
#print axioms VasiuICM.CommGroupSchemeOver.carrierIsoToActualBaseChange_hom_fst
#print axioms VasiuICM.CommGroupSchemeOver.carrierIsoToActualBaseChange_over
#print axioms VasiuICM.CommGroupSchemeOver.carrierIsoToActualBaseChange_point
