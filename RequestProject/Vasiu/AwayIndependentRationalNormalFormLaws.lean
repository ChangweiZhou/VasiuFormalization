import RequestProject.Vasiu.AwayIndependentRationalNormalFormCandidate
import RequestProject.Vasiu.AwayIndependentRationalPositiveEquivariance

/-! Laws for native rational normal-form words. Definitions remain compositions
of rational stage generators. Only the PROOFS use the faithful actual arithmetic
generic-fibre comparison and the already-proved original full action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- Auxiliary map on the original generic fibre, not a definition of the
rational target action. -/
def awayOriginalMatrixGenericMap
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
    ICMGeometry.genericFibre (awayOriginalLimitArithmeticMap p hp) ⟶
      ICMGeometry.genericFibre (awayOriginalLimitArithmeticMap p hp) :=
  ICMGeometry.genericFibreMap (awayOriginalRationalLimitAction p hp hp5 g).asIso.hom.left
    (awayOriginalRationalLimitAction p hp hp5 g).asIso.hom.w

theorem awayOriginalMatrixGenericMap_one :
    awayOriginalMatrixGenericMap p hp hp5 1 =
      𝟙 (ICMGeometry.genericFibre (awayOriginalLimitArithmeticMap p hp)) := by
  unfold awayOriginalMatrixGenericMap
  simp only [map_one]
  exact ICMGeometry.genericFibreMap_id _

theorem awayOriginalMatrixGenericMap_mul
    (g h : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
    awayOriginalMatrixGenericMap p hp hp5 (g*h) =
      awayOriginalMatrixGenericMap p hp hp5 h ≫ awayOriginalMatrixGenericMap p hp hp5 g := by
  unfold awayOriginalMatrixGenericMap
  rw [← ICMGeometry.genericFibreMap_comp]
  apply ICMGeometry.genericFibreMap_congr
  exact congrArg (fun a : awayOriginalLimitGroundAut p hp => a.asIso.hom.left) (map_mul (awayOriginalRationalLimitAction p hp hp5) g h)

variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
variable (t : AwayOriginalRationalNormalFormData p hp g)

theorem awayIndependentRationalNormalFormSchemeCandidate_ground :
    awayIndependentRationalNormalFormSchemeCandidate p hp g t ≫
      awayIndependentRationalGenericStructure p hp hp5 =
      awayIndependentRationalGenericStructure p hp hp5 := by
  simp only [awayIndependentRationalNormalFormSchemeCandidate, Category.assoc,
    awayIndependentRationalIntegralLimitMap_ground,
    awayIndependentRationalPositiveLimitIso_ground]

theorem awayIndependentRationalNormalFormSchemeCandidate_forget :
    awayIndependentRationalNormalFormSchemeCandidate p hp g t ≫
      awayIndependentRationalToOriginalLimit p hp hp5 =
    awayIndependentRationalToOriginalLimit p hp hp5 ≫
      AwayOriginalRationalNormalFormData.schemeCandidate p hp g hp5 t := by
  simp only [awayIndependentRationalNormalFormSchemeCandidate,
    AwayOriginalRationalNormalFormData.schemeCandidate,
    AwayOriginalRationalNormalFormData.positiveDegree,
    awayPrimePositiveDegree, Category.assoc,
    awayIndependentRationalIntegralLimitMap_forget,
    awayIndependentRationalIntegralLimitMap_forget_assoc,
    awayIndependentRationalPositiveLimitMap_forget,
    awayIndependentRationalPositiveLimitMap_forget_assoc]

/-- Genuine equivariance of EACH native normal-form word. -/
theorem awayIndependentRationalNormalFormSchemeCandidate_equivariant :
    awayOriginalMatrixGenericMap p hp hp5 g ≫
      (awayOriginalFullIndependentGenericIso p hp hp5).hom =
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalNormalFormSchemeCandidate p hp g t := by
  change ICMGeometry.genericFibreMap (awayOriginalRationalLimitAction p hp hp5 g).asIso.hom.left
      (awayOriginalRationalLimitAction p hp hp5 g).asIso.hom.w ≫
      (awayOriginalFullIndependentGenericIso p hp hp5).hom =
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalNormalFormSchemeCandidate p hp g t
  apply awayIndependentRationalMap_equivariant_of_forget p hp hp5
  · exact awayIndependentRationalNormalFormSchemeCandidate_ground p hp hp5 g t
  · rw [awayOriginalRationalLimitAction_hom p hp hp5 g t]
    exact awayIndependentRationalNormalFormSchemeCandidate_forget p hp hp5 g t

include hp5 in
theorem awayIndependentRationalNormalFormSchemeCandidate_independent
    (t' : AwayOriginalRationalNormalFormData p hp g) :
    awayIndependentRationalNormalFormSchemeCandidate p hp g t =
      awayIndependentRationalNormalFormSchemeCandidate p hp g t' := by
  apply (cancel_epi (awayOriginalFullIndependentGenericIso p hp hp5).hom).mp
  exact (awayIndependentRationalNormalFormSchemeCandidate_equivariant p hp hp5 g t).symm.trans
    (awayIndependentRationalNormalFormSchemeCandidate_equivariant p hp hp5 g t')

include hp5 in
theorem awayIndependentRationalNormalFormSchemeCandidate_one
    (t1 : AwayOriginalRationalNormalFormData p hp 1) :
    awayIndependentRationalNormalFormSchemeCandidate p hp 1 t1 = 𝟙 _ := by
  apply (cancel_epi (awayOriginalFullIndependentGenericIso p hp hp5).hom).mp
  rw [← awayIndependentRationalNormalFormSchemeCandidate_equivariant,
    awayOriginalMatrixGenericMap_one, Category.id_comp, Category.comp_id]

include hp5 in
theorem awayIndependentRationalNormalFormSchemeCandidate_mul
    (h : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
    (th : AwayOriginalRationalNormalFormData p hp h)
    (tgh : AwayOriginalRationalNormalFormData p hp (g*h)) :
    awayIndependentRationalNormalFormSchemeCandidate p hp (g*h) tgh =
      awayIndependentRationalNormalFormSchemeCandidate p hp h th ≫
        awayIndependentRationalNormalFormSchemeCandidate p hp g t := by
  apply (cancel_epi (awayOriginalFullIndependentGenericIso p hp hp5).hom).mp
  calc
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
        awayIndependentRationalNormalFormSchemeCandidate p hp (g*h) tgh =
      awayOriginalMatrixGenericMap p hp hp5 (g*h) ≫
        (awayOriginalFullIndependentGenericIso p hp hp5).hom :=
      (awayIndependentRationalNormalFormSchemeCandidate_equivariant p hp hp5 (g*h) tgh).symm
    _ = (awayOriginalMatrixGenericMap p hp hp5 h ≫ awayOriginalMatrixGenericMap p hp hp5 g) ≫
        (awayOriginalFullIndependentGenericIso p hp hp5).hom := by
      rw [awayOriginalMatrixGenericMap_mul]
    _ = awayOriginalMatrixGenericMap p hp hp5 h ≫
        ((awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
          awayIndependentRationalNormalFormSchemeCandidate p hp g t) := by
      rw [Category.assoc, awayIndependentRationalNormalFormSchemeCandidate_equivariant p hp hp5 g t]
    _ = ((awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
        awayIndependentRationalNormalFormSchemeCandidate p hp h th) ≫
          awayIndependentRationalNormalFormSchemeCandidate p hp g t := by
      rw [← Category.assoc, awayIndependentRationalNormalFormSchemeCandidate_equivariant p hp hp5 h th]
    _ = _ := Category.assoc _ _ _

end VasiuICM
#print axioms VasiuICM.awayIndependentRationalNormalFormSchemeCandidate_independent
#print axioms VasiuICM.awayIndependentRationalNormalFormSchemeCandidate_mul
#print axioms VasiuICM.awayIndependentRationalNormalFormSchemeCandidate_equivariant
