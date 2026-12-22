import RequestProject.Vasiu.ModularAdelicDoubleQuotientComparison

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

namespace VasiuICM
open ModularCurveShimura

 theorem adelic_levelCast_mk
    {H L : FiniteAdelicLevel rationalGroup} (h : H = L)
    (a : ComplexUniformizationPairs) :
    Eq.mp (congrArg (AdelicDoubleQuotient rationalGroup modularRationalHodgeDomain) h)
      (Quotient.mk (adelicSetoid rationalGroup modularRationalHodgeDomain H) a) =
      Quotient.mk (adelicSetoid rationalGroup modularRationalHodgeDomain L) a := by
  cases h
  rfl

 theorem adelic_levelCast_rightTranslate_mk
    (H : FiniteAdelicLevel rationalGroup) (s : rationalGroup.Points RationalFiniteAdeleRing)
    (h : H.conjugate s = H) (a : ComplexUniformizationPairs) :
    Eq.mp (congrArg (AdelicDoubleQuotient rationalGroup modularRationalHodgeDomain) h)
      (adelicDoubleQuotientRightTranslate rationalGroup modularRationalHodgeDomain H s
        (Quotient.mk (adelicSetoid rationalGroup modularRationalHodgeDomain H) a)) =
      Quotient.mk (adelicSetoid rationalGroup modularRationalHodgeDomain H) (a.1,a.2*s) :=
  adelic_levelCast_mk h (a.1,a.2*s)

end VasiuICM
