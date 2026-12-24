import RequestProject.Vasiu.AwayIndependentRationalNormalFormLaws

/-! Full algebraic action on the independently constructed numerical rational
moduli limit. Its maps are the chosen native rational generator words; the
faithful generic comparison is used only in proofs of their group laws.
No topology, continuity, or separate Shimura-identification claim is made. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- Definition uses only the native rational integral and positive generators. -/
def awayIndependentRationalFullMatrixMap
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
    awayIndependentRationalLimitScheme p ⟶ awayIndependentRationalLimitScheme p :=
  awayIndependentRationalNormalFormSchemeCandidate p hp g
    (awayOriginalRationalNormalFormData_chosen p hp g)

include hp5 in
theorem awayIndependentRationalFullMatrixMap_one :
    awayIndependentRationalFullMatrixMap p hp 1 = 𝟙 _ :=
  awayIndependentRationalNormalFormSchemeCandidate_one p hp hp5 _

include hp5 in
theorem awayIndependentRationalFullMatrixMap_mul
    (g h : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
    awayIndependentRationalFullMatrixMap p hp (g*h) =
      awayIndependentRationalFullMatrixMap p hp h ≫ awayIndependentRationalFullMatrixMap p hp g :=
  awayIndependentRationalNormalFormSchemeCandidate_mul p hp hp5 g
    (awayOriginalRationalNormalFormData_chosen p hp g) h
    (awayOriginalRationalNormalFormData_chosen p hp h)
    (awayOriginalRationalNormalFormData_chosen p hp (g*h))

theorem awayIndependentRationalFullMatrixMap_ground
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
    awayIndependentRationalFullMatrixMap p hp g ≫ awayIndependentRationalGenericStructure p hp hp5 =
      awayIndependentRationalGenericStructure p hp hp5 :=
  awayIndependentRationalNormalFormSchemeCandidate_ground p hp hp5 g _

def awayIndependentRationalFullMatrixAction :
    GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp) →*
      Aut (Over.mk (awayIndependentRationalGenericStructure p hp hp5)) :=
  groundActionOfContravariantMaps _ (awayIndependentRationalFullMatrixMap p hp)
    (awayIndependentRationalFullMatrixMap_one p hp hp5)
    (awayIndependentRationalFullMatrixMap_mul p hp hp5)
    (awayIndependentRationalFullMatrixMap_ground p hp hp5)

@[simp] theorem awayIndependentRationalFullMatrixAction_hom
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
    (awayIndependentRationalFullMatrixAction p hp hp5 g).asIso.hom.left =
      awayIndependentRationalFullMatrixMap p hp g := rfl

include hp5 in
theorem awayIndependentRationalFullMatrixMap_of_normalForm
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
    (t : AwayOriginalRationalNormalFormData p hp g) :
    awayIndependentRationalFullMatrixMap p hp g =
      awayIndependentRationalNormalFormSchemeCandidate p hp g t :=
  awayIndependentRationalNormalFormSchemeCandidate_independent p hp hp5 g
    (awayOriginalRationalNormalFormData_chosen p hp g) t

theorem awayIndependentRationalFullMatrixAction_equivariant
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
    ICMGeometry.genericFibreMap (awayOriginalRationalLimitAction p hp hp5 g).asIso.hom.left
      (awayOriginalRationalLimitAction p hp hp5 g).asIso.hom.w ≫
      (awayOriginalFullIndependentGenericIso p hp hp5).hom =
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      (awayIndependentRationalFullMatrixAction p hp hp5 g).asIso.hom.left :=
  awayIndependentRationalNormalFormSchemeCandidate_equivariant p hp hp5 g _

/-- Transport of the GROUP PRESENTATION only, through the already-fixed
represented-points/matrix equivalence. The geometric target is unchanged. -/
def awayIndependentRationalFullRepresentedAction :
    GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp) →*
      Aut (Over.mk (awayIndependentRationalGenericStructure p hp hp5)) :=
  (awayIndependentRationalFullMatrixAction p hp hp5).comp
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).toMonoidHom

/-- Literal full-action equivariance on the fixed original represented group. -/
theorem awayIndependentRationalFullRepresentedAction_equivariant
    (g : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :
    ICMGeometry.genericFibreMap (awayOriginalRepresentedLimitAction p hp hp5 g).asIso.hom.left
      (awayOriginalRepresentedLimitAction p hp hp5 g).asIso.hom.w ≫
      (awayOriginalFullIndependentGenericIso p hp hp5).hom =
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      (awayIndependentRationalFullRepresentedAction p hp hp5 g).asIso.hom.left :=
  awayIndependentRationalFullMatrixAction_equivariant p hp hp5
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g)

/-- The full rational action really extends the directly defined rational
integral action; this is a theorem, not its definition. -/
theorem awayIndependentRationalFullRepresentedAction_integral
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIndependentRationalFullRepresentedAction p hp hp5 g.val =
      awayIndependentRationalIntegralLimitAction p hp hp5 g := by
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply (cancel_epi (awayOriginalFullIndependentGenericIso p hp hp5).hom).mp
  exact (awayIndependentRationalFullRepresentedAction_equivariant p hp hp5 g.val).symm.trans
    (awayIndependentRationalIntegralAction_fullEquivariant p hp hp5 g)

/-- The nonintegral inverse diagonal has exactly the native positive map. -/
theorem awayIndependentRationalFullRepresentedAction_positive
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    awayIndependentRationalFullRepresentedAction p hp hp5 (awayOriginalPositiveDegreePoint p hp d hd) =
      awayIndependentRationalPositiveLimitAut p hp hp5 d hd hdp := by
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply (cancel_epi (awayOriginalFullIndependentGenericIso p hp hp5).hom).mp
  exact (awayIndependentRationalFullRepresentedAction_equivariant p hp hp5
    (awayOriginalPositiveDegreePoint p hp d hd)).symm.trans
    (awayIndependentRationalPositiveAction_fullEquivariant p hp hp5 d hd hdp)
end VasiuICM
#print axioms VasiuICM.awayIndependentRationalFullRepresentedAction
#print axioms VasiuICM.awayIndependentRationalFullRepresentedAction_equivariant
#print axioms VasiuICM.awayIndependentRationalFullRepresentedAction_integral
#print axioms VasiuICM.awayIndependentRationalFullRepresentedAction_positive
