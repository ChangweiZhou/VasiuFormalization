import RequestProject.Vasiu.CoefficientTensorCompletionComparison
import Mathlib.RingTheory.Flat.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Honest exactness of tensoring by the completed coefficient ring, from
native noetherian completion flatness. No finiteness is imposed on complex
terms. This identifies tensor homology, not completed homology. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R)

theorem coefficientTensorCompletion_map_exact
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.Exact) :
    (S.map (coefficientTensorCompletionFunctor R I)).Exact := by
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
  change Function.Exact (S.f.hom.lTensor (AdicCompletion I R))
    (S.g.hom.lTensor (AdicCompletion I R))
  exact Module.Flat.lTensor_exact (AdicCompletion I R) h

instance coefficientTensorCompletion_preservesHomology :
    (coefficientTensorCompletionFunctor R I).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (coefficientTensorCompletion_map_exact R I)

instance coefficientTensorCompletion_preservesMono :
    (coefficientTensorCompletionFunctor R I).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_map_exact _ (coefficientTensorCompletion_map_exact R I)

instance coefficientTensorCompletion_preservesEpi :
    (coefficientTensorCompletionFunctor R I).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_map_exact _ (coefficientTensorCompletion_map_exact R I)

theorem coefficientTensorCompletion_shortExact
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) :
    (S.map (coefficientTensorCompletionFunctor R I)).ShortExact := by
  letI := hS.mono_f
  letI := hS.epi_g
  have hm : Mono ((coefficientTensorCompletionFunctor R I).map S.f) := inferInstance
  have he : Epi ((coefficientTensorCompletionFunctor R I).map S.g) := inferInstance
  refine { exact := coefficientTensorCompletion_map_exact R I S hS.exact
           mono_f := ?_
           epi_g := ?_ }
  · change Mono ((coefficientTensorCompletionFunctor R I).map S.f)
    infer_instance
  · change Epi ((coefficientTensorCompletionFunctor R I).map S.g)
    infer_instance

def coefficientTensorCompletionHomologyIso
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    (((coefficientTensorCompletionFunctor R I).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj C).homology q ≅
      (coefficientTensorCompletionFunctor R I).obj (C.homology q) :=
  (C.sc q).mapHomologyIso (coefficientTensorCompletionFunctor R I)

theorem coefficientTensorCompletion_cochain_shortExact
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ)) (hS : S.ShortExact) :
    (S.map ((coefficientTensorCompletionFunctor R I).mapHomologicalComplex
      (ComplexShape.up ℕ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  let E := HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) q
  let T : ShortComplex (ModuleCat R) := S.map E
  have hT : T.ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS q
  change (T.map (coefficientTensorCompletionFunctor R I)).ShortExact
  exact coefficientTensorCompletion_shortExact R I T hT

end VasiuICM
#print axioms VasiuICM.coefficientTensorCompletion_map_exact
#print axioms VasiuICM.coefficientTensorCompletionHomologyIso
#print axioms VasiuICM.coefficientTensorCompletion_cochain_shortExact
