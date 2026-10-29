import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints

namespace VasiuICM.CanonicalShimuraModel
open ModularCurveShimura

 theorem complexUniformization_levelCast_mk
    {K L : Subgroup FiniteAdelicGL2} (h : K = L) {X : RationalScheme}
    (U : ComplexUniformization L X) (a : ComplexUniformizationPairs) :
    ((Eq.mp (congrArg (fun N => ComplexUniformization N X) h.symm) U).equiv
      (Quotient.mk (complexUniformizationSetoid K) a)).val =
      (U.equiv (Quotient.mk (complexUniformizationSetoid L) a)).val := by
  cases h
  rfl

end VasiuICM.CanonicalShimuraModel
