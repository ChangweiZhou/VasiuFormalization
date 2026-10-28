import RequestProject.Vasiu.OrderedLaurentTopBoundarySplit
import RequestProject.Vasiu.OrderedLaurentCompletedMiddleContraction
import RequestProject.Vasiu.AdicCompletionQuotientSectionExact

/-! Canonical completed top quotient comparison from the explicit original
negative-generator section and literal differential. No finiteness of Laurent
terms is used. Native positive top degree requires m>0; m=0 remains augmented. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (m : ℕ) (n : ℤ) (I : Ideal R)

theorem orderedLaurentCompletedTop_differential_exact :
    Function.Exact (AdicCompletion.map I (orderedLaurentWeightDifferential R (m+1) m n))
      (AdicCompletion.map I (orderedLaurentTopBoundary R m n).mkQ) := by
  exact adicCompletion_exact_of_quotient_section I
    (orderedLaurentWeightDifferential R (m+1) m n)
    (orderedLaurentTopQuotientSection R m n)
    (orderedLaurentTopQuotientSection_mkQ R m n)

def orderedLaurentCompletedTopQuotientMap :
    (AdicCompletion I (OrderedLaurentWeightTerm R (m+1) (m+1) n) ⧸
      LinearMap.range (AdicCompletion.map I (orderedLaurentWeightDifferential R (m+1) m n))) →ₗ[AdicCompletion I R]
      AdicCompletion I (OrderedLaurentTopQuotient R m n) :=
  (LinearMap.range (AdicCompletion.map I (orderedLaurentWeightDifferential R (m+1) m n))).liftQ
    (AdicCompletion.map I (orderedLaurentTopBoundary R m n).mkQ) (by
      rintro x ⟨y,rfl⟩
      exact (orderedLaurentCompletedTop_differential_exact R m n I).apply_apply_eq_zero y)

theorem orderedLaurentCompletedTopQuotientMap_bijective :
    Function.Bijective (orderedLaurentCompletedTopQuotientMap R m n I) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro z hz
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (orderedLaurentCompletedTop_differential_exact R m n I z).mp hz
  · intro y
    obtain ⟨x,hx⟩ := AdicCompletion.map_surjective I (orderedLaurentTopBoundary R m n).mkQ_surjective y
    exact ⟨Submodule.Quotient.mk x,hx⟩

def orderedLaurentCompletedTopQuotientEquiv :
    (AdicCompletion I (OrderedLaurentWeightTerm R (m+1) (m+1) n) ⧸
      LinearMap.range (AdicCompletion.map I (orderedLaurentWeightDifferential R (m+1) m n))) ≃ₗ[AdicCompletion I R]
      AdicCompletion I (OrderedLaurentTopQuotient R m n) :=
  LinearEquiv.ofBijective (orderedLaurentCompletedTopQuotientMap R m n I)
    (orderedLaurentCompletedTopQuotientMap_bijective R m n I)

end VasiuICM
#print axioms VasiuICM.orderedLaurentCompletedTop_differential_exact
#print axioms VasiuICM.orderedLaurentCompletedTopQuotientEquiv
