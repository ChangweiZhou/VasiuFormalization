import RequestProject.Vasiu.AwayRepresentedRationalDiagonalFactorization
import RequestProject.Vasiu.ModularPrimeUnitDrinfeldIndex
import RequestProject.Vasiu.AwayIntegralLevelOriginalLimitAction
import RequestProject.Vasiu.OriginalPositiveDegreeLimitAction

/-! A represented rational normal form for the INVERSE of
an actual away-adelic matrix, and its original-limit candidate. Existence
and a literal candidate are asserted, NOT independence or a full action. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree

structure AwayOriginalRationalNormalFormData (p : ℕ) (hp : p.Prime)
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp)) where
  a : ℕ
  b : ℕ
  d : ℕ
  a_pos : 0<a
  b_pos : 0<b
  d_pos : 0<d
  a_coprime : Nat.Coprime a p
  b_coprime : Nat.Coprime b p
  d_coprime : Nat.Coprime d p
  L : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)
  U : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)
  factorization :
    (awayIntegralLevelMatrixHom p hp L).val.val * (g⁻¹).val *
      (awayIntegralLevelMatrixHom p hp U).val.val =
    Matrix.diagonal ![algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((a:ℚ)/(b:ℚ)),
      (d:RationalAwayFromPAdeleRing p hp) *
        algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((a:ℚ)/(b:ℚ))]

variable (p : ℕ) (hp : p.Prime)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))

theorem awayOriginalRationalNormalFormData_nonempty :
    Nonempty (AwayOriginalRationalNormalFormData p hp g) := by
  obtain ⟨a,b,d,ha,hb,hd,hap,hbp,hdp,L,U,hfac⟩ :=
    awayAdelicMatrix_represented_rational_factorization p hp g⁻¹
  exact ⟨{
    a := a, b := b, d := d, a_pos := ha, b_pos := hb, d_pos := hd,
    a_coprime := hap, b_coprime := hbp, d_coprime := hdp, L := L, U := U,
    factorization := hfac }⟩

def awayOriginalRationalNormalFormData_chosen : AwayOriginalRationalNormalFormData p hp g :=
  Classical.choice (awayOriginalRationalNormalFormData_nonempty p hp g)

/-- The genuine degree in the original coordinate algebra, including degree one. -/
def AwayOriginalRationalNormalFormData.positiveDegree
    (t : AwayOriginalRationalNormalFormData p hp g) :
    originalInvertiblePositiveDegrees ((basePrime p hp).localRing) :=
  ⟨t.d, t.d_pos, modularCoordinate_natCast_isUnit_of_coprime p hp t.d t.d_coprime⟩

/-- The existing original ground automorphism type; no model replacement. -/
abbrev awayOriginalLimitGroundAut :=
  Aut (Over.mk (originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
      (CoordinateRing ((basePrime p hp).localRing))))))

variable (hp5 : 5≤p)
variable (t : AwayOriginalRationalNormalFormData p hp g)

/-- Direct scheme-map convention: the word reads L inverse, D_d, U inverse. -/
def AwayOriginalRationalNormalFormData.schemeCandidate :
    originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶
      originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) :=
  awayIntegralLevelOriginalLimitMap p hp hp5 t.L ≫
    originalPositiveDegreeLimitMap ((basePrime p hp).localRing) (AwayOriginalRationalNormalFormData.positiveDegree p hp g t) ≫
    awayIntegralLevelOriginalLimitMap p hp hp5 t.U

/-- Native Aut multiplication reverses the underlying displayed scheme word. -/
def AwayOriginalRationalNormalFormData.autCandidate : awayOriginalLimitGroundAut p hp :=
  awayIntegralLevelOriginalLimitAction p hp hp5 t.U *
    originalPositiveDegreeLimitAction ((basePrime p hp).localRing) (AwayOriginalRationalNormalFormData.positiveDegree p hp g t) *
    awayIntegralLevelOriginalLimitAction p hp hp5 t.L

theorem AwayOriginalRationalNormalFormData.autCandidate_hom :
    (AwayOriginalRationalNormalFormData.autCandidate p hp g hp5 t).asIso.hom.left = AwayOriginalRationalNormalFormData.schemeCandidate p hp g hp5 t := by
  change (awayIntegralLevelOriginalLimitAction p hp hp5 t.L).asIso.hom.left ≫
      ((originalPositiveDegreeLimitAction ((basePrime p hp).localRing)
        (AwayOriginalRationalNormalFormData.positiveDegree p hp g t)).asIso.hom.left ≫
        (awayIntegralLevelOriginalLimitAction p hp hp5 t.U).asIso.hom.left) = _
  rw [awayIntegralLevelOriginalLimitAction_hom, originalPositiveDegreeLimitAction_hom,
    awayIntegralLevelOriginalLimitAction_hom]
  rfl

end VasiuICM
#print axioms VasiuICM.awayOriginalRationalNormalFormData_nonempty
#print axioms VasiuICM.AwayOriginalRationalNormalFormData.positiveDegree
#print axioms VasiuICM.AwayOriginalRationalNormalFormData.autCandidate_hom
