import RequestProject.Vasiu.AdicCompletionControlledExactness
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Native coefficient completion as a ModuleCat functor with its honest
completed coefficient ring as target scalars, then its native prolongation
to complexes. No cohomology/completion comparison is asserted. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R)

def coefficientCompletionFunctor : ModuleCat.{u} R ⥤ ModuleCat.{u} (AdicCompletion I R) where
  obj M := ModuleCat.of (AdicCompletion I R) (AdicCompletion I M)
  map g := ModuleCat.ofHom (AdicCompletion.map I g.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    exact AdicCompletion.map_id I M
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact (AdicCompletion.map_comp I f.hom g.hom).symm

instance coefficientCompletionFunctor_preservesZero :
    (coefficientCompletionFunctor R I).PreservesZeroMorphisms where
  map_zero M V := by
    apply ModuleCat.hom_ext
    exact AdicCompletion.map_zero I

def coefficientCompletedCochainComplex (C : CochainComplex (ModuleCat.{u} R) ℕ) :
    CochainComplex (ModuleCat.{u} (AdicCompletion I R)) ℕ :=
  ((coefficientCompletionFunctor R I).mapHomologicalComplex (ComplexShape.up ℕ)).obj C

@[simp] theorem coefficientCompletedCochainComplex_d_val
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (i j n : ℕ)
    (x : (coefficientCompletedCochainComplex R I C).X i) :
    (((coefficientCompletedCochainComplex R I C).d i j x).val n) =
      (C.d i j).hom.reduceModIdeal (I ^ n) (x.val n) := rfl

theorem coefficientCompletion_shortExact_of_degreewise_exact
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ))
    (hdegree : ∀ q, Function.Injective (AdicCompletion.map I (S.f.f q).hom) ∧
      Function.Exact (AdicCompletion.map I (S.f.f q).hom)
        (AdicCompletion.map I (S.g.f q).hom) ∧
      Function.Surjective (AdicCompletion.map I (S.g.f q).hom)) :
    (S.map ((coefficientCompletionFunctor R I).mapHomologicalComplex
      (ComplexShape.up ℕ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  let T : ShortComplex (ModuleCat.{u} (AdicCompletion I R)) :=
    (S.map ((coefficientCompletionFunctor R I).mapHomologicalComplex
      (ComplexShape.up ℕ))).map
      (HomologicalComplex.eval (ModuleCat (AdicCompletion I R)) (ComplexShape.up ℕ) q)
  change T.ShortExact
  refine { mono_f := ?_, exact := ?_, epi_g := ?_ }
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mpr (hdegree q).2.1
  · exact (ModuleCat.mono_iff_injective T.f).mpr (hdegree q).1
  · exact (ModuleCat.epi_iff_surjective T.g).mpr (hdegree q).2.2

end VasiuICM
#print axioms VasiuICM.coefficientCompletionFunctor
#print axioms VasiuICM.coefficientCompletion_shortExact_of_degreewise_exact
