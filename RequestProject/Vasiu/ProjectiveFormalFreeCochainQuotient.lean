import RequestProject.Vasiu.ProjectiveFormalFreeOrderedQuotient
import RequestProject.Vasiu.CoefficientAdicCochainFunctor
import RequestProject.Vasiu.OrderedLaurentWeightCochainComplex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! The actual coefficient-adic quotient of the native ordered Laurent
weight complex is the native complex over the quotient ring, with scalars
restricted to R. No augmentation identification, homology base change or
inverse-limit/completion assertion is made. In particular this remains
valid for N=1 without identifying an augmented top quotient with H0. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ) (n : ℤ) (I : Ideal R) (a : ℕ)

def orderedLaurentWeightReducedCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  ((ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ a))).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (orderedLaurentWeightCochainComplex (R ⧸ I ^ a) N n)

def orderedLaurentWeightCochainQuotientIso :
    coefficientAdicCochainQuotient R I (orderedLaurentWeightCochainComplex R N n) a ≅
      orderedLaurentWeightReducedCochainComplex R N n I a :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (orderedLaurentWeightCoefficientQuotientEquiv R N (q+1) n (I ^ a)).toModuleIso)
    (by
      intro q k hqk
      change q+1=k at hqk
      subst k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine Submodule.Quotient.induction_on _ x ?_
      intro s
      change (orderedLaurentWeightCochainComplex (R ⧸ I ^ a) N n).d q (q+1)
        (orderedLaurentWeightCoefficientQuotientEquiv R N (q+1) n (I ^ a)
          (Submodule.Quotient.mk s)) =
        orderedLaurentWeightCoefficientQuotientEquiv R N (q+1+1) n (I ^ a)
          (Submodule.Quotient.mk ((orderedLaurentWeightCochainComplex R N n).d q (q+1) s))
      rw [orderedLaurentWeightCoefficientQuotientEquiv_mk,
        orderedLaurentWeightCoefficientQuotientEquiv_mk,
        orderedLaurentWeightCochainComplex_d, orderedLaurentWeightCochainComplex_d]
      exact (orderedLaurentWeightCoefficientMap_differential
        (Ideal.Quotient.mk (I ^ a)) (q+1) n s).symm)

@[simp] theorem orderedLaurentWeightCochainQuotientIso_hom_mk
    (q : ℕ) (s : OrderedLaurentWeightTerm R N (q+1) n) :
    (orderedLaurentWeightCochainQuotientIso R N n I a).hom.f q (Submodule.Quotient.mk s) =
      orderedLaurentWeightCoefficientMap (Ideal.Quotient.mk (I ^ a)) (q+1) n s :=
  orderedLaurentWeightCoefficientQuotientEquiv_mk R N (q+1) n (I ^ a) s

end VasiuICM
#print axioms VasiuICM.orderedLaurentWeightCochainQuotientIso
#print axioms VasiuICM.orderedLaurentWeightCochainQuotientIso_hom_mk
