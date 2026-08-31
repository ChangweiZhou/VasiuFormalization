import RequestProject.Vasiu.ModularCurveHeckeCorrespondence
import RequestProject.Vasiu.ModularCurveSpecialPoints

/-!
# Hecke stability of modular special points

The represented rank-two CM criterion is unchanged by level projection and
finite-adelic right translation.  Thus the actual special locus on the full
Shimura tower and at every fixed level is stable under the Hecke operations
constructed in `ModularCurveHeckeCorrespondence`.
-/

namespace VasiuICM
namespace ModularCurveShimura

/-- Level projection preserves and reflects the represented special-point
condition. -/
theorem levelProjection_isSpecial_iff
    {K L : Subgroup FiniteAdelicGL2} (hKL : K ≤ L)
    (x : ComplexShimuraPoints K) :
    IsSpecialPoint L (levelProjection hKL x) ↔ IsSpecialPoint K x := by
  induction x using Quotient.inductionOn with
  | _ x => rfl

/-- Fixed-level right translation preserves and reflects special points. -/
theorem rightTranslateLevel_isSpecial_iff
    (K : Subgroup FiniteAdelicGL2) (r : FiniteAdelicGL2)
    (x : ComplexShimuraPoints K) :
    IsSpecialPoint (rightConjugateLevel K r) (rightTranslateLevel K r x) ↔
      IsSpecialPoint K x := by
  induction x using Quotient.inductionOn with
  | _ x => rfl

/-- The full finite-adelic right action preserves and reflects the actual
special locus on the modular Shimura tower. -/
theorem towerRightTranslate_isSpecial_iff
    (r : FiniteAdelicGL2) (x : ComplexShimuraTowerPoints) :
    IsSpecialTowerPoint (towerRightTranslate r x) ↔ IsSpecialTowerPoint x := by
  induction x using Quotient.inductionOn with
  | _ x => rfl

end ModularCurveShimura
end VasiuICM
