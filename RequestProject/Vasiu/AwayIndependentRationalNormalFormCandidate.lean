import RequestProject.Vasiu.AwayIndependentRationalPositiveGenerator
import RequestProject.Vasiu.AwayOriginalRationalNormalFormData

/-! A DIRECT rational-moduli candidate for each actual inverse matrix normal
form. This file does not claim independence or the full group action laws.
The factorization data are arithmetic; no integral geometric map is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
variable (t : AwayOriginalRationalNormalFormData p hp g)

def awayIndependentRationalNormalFormSchemeCandidate :
    awayIndependentRationalLimitScheme p ⟶ awayIndependentRationalLimitScheme p :=
  awayIndependentRationalIntegralLimitMap p hp t.L ≫
    (awayIndependentRationalPositiveLimitIso p t.d t.d_pos t.d_coprime).hom ≫
      awayIndependentRationalIntegralLimitMap p hp t.U

def awayIndependentRationalNormalFormAutCandidate :
    Aut (Over.mk (awayIndependentRationalGenericStructure p hp hp5)) :=
  awayIndependentRationalIntegralLimitAction p hp hp5 t.U *
    awayIndependentRationalPositiveLimitAut p hp hp5 t.d t.d_pos t.d_coprime *
      awayIndependentRationalIntegralLimitAction p hp hp5 t.L

-- No map_mul is postulated here. The candidate is evaluated in the same order
-- as the actual inverse factorization L^-1 D_d U^-1. Independence and product
-- are subsequent theorems, using native generator comparisons, not definitions
-- by conjugation from an integral action.
end VasiuICM
#print axioms VasiuICM.awayIndependentRationalNormalFormSchemeCandidate
#print axioms VasiuICM.awayIndependentRationalNormalFormAutCandidate
