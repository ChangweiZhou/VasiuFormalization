import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints

noncomputable section
namespace VasiuICM.CanonicalShimuraModel
open ModularCurveShimura
variable {K : Subgroup FiniteAdelicGL2} {X : RationalScheme}

 def ComplexUniformization.reindex (U : ComplexUniformization K X)
    (e : ComplexShimuraPoints K ≃ ComplexShimuraPoints K) : ComplexUniformization K X where
  equiv := e.trans U.equiv

 theorem ComplexUniformization.reindex_apply_val (U : ComplexUniformization K X)
    (e : ComplexShimuraPoints K ≃ ComplexShimuraPoints K) (x : ComplexShimuraPoints K) :
    ((U.reindex e).equiv x).val = (U.equiv (e x)).val := rfl

end VasiuICM.CanonicalShimuraModel
