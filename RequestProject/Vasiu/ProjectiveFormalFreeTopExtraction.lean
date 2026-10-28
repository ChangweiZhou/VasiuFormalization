import RequestProject.Vasiu.ProjectiveFormalFreeTopFiniteCoordinates
import RequestProject.Vasiu.ProjectiveFormalFreeCoefficientMap

/-! Canonical coefficient extraction on the actual top quotient, with
literal representative readback. This supplies a naturality interface;
it does not identify inverse limits or completion. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (m : ℕ) (n : ℤ)

def orderedLaurentTopCoefficientOnQuotient
    (e : negativeLaurentWeights (m+1) n) :
    (OrderedLaurentWeightTerm R (m+1) (m+1) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)) →ₗ[R] R := by
  let S := orderedLaurentCanonicalTopIndex (m+1)
  let L : OrderedLaurentWeightTerm R (m+1) (m+1) n →ₗ[R] R :=
    (partialLaurentCoefficientLinear R (orderedLaurentCoordinateSet S) e.val).comp
      ((partialLaurentWeightComponent (m+1) (orderedLaurentCoordinateSet S) R n).subtype.comp
        (LinearMap.proj S))
  refine (LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)).liftQ L ?_
  rintro x ⟨b,rfl⟩
  exact orderedLaurent_top_boundary_allNegative_coefficient_zero R m n b S e.val e.property.1

@[simp] theorem orderedLaurentTopCoefficientOnQuotient_mk
    (e : negativeLaurentWeights (m+1) n)
    (s : OrderedLaurentWeightTerm R (m+1) (m+1) n) :
    orderedLaurentTopCoefficientOnQuotient R m n e (Submodule.Quotient.mk s) =
      partialLaurentCoefficient R
        (orderedLaurentCoordinateSet (orderedLaurentCanonicalTopIndex (m+1))) e.val
        ((s (orderedLaurentCanonicalTopIndex (m+1))).val) := rfl

@[simp] theorem orderedLaurentTopCoefficientOnQuotient_generator
    (e : negativeLaurentWeights (m+1) n)
    (a : negativeLaurentWeightModule R (m+1) n) :
    orderedLaurentTopCoefficientOnQuotient R m n e
      (orderedLaurentTopGeneratorToQuotient R m n a) = a.val e.val := by
  change partialLaurentCoefficient R
    (orderedLaurentCoordinateSet (orderedLaurentCanonicalTopIndex (m+1))) e.val
    ((orderedLaurentTopGenerator R m n a (orderedLaurentCanonicalTopIndex (m+1))).val) = _
  rw [orderedLaurentTopGenerator_coefficient,orderedLaurentCanonicalTopIndex_tuple]
  have hdet : alternatingTupleEval (Pi.basisFun R (Fin (m+1))).det id = 1 := by
    unfold alternatingTupleEval
    exact (Pi.basisFun R (Fin (m+1))).det_self
  rw [hdet,mul_one]

theorem orderedLaurentTopQuotientFiniteCoordinates_apply
    (x : OrderedLaurentWeightTerm R (m+1) (m+1) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n))
    (e : negativeLaurentWeights (m+1) n) :
    orderedLaurentTopQuotientFiniteCoordinates R m n x e =
      orderedLaurentTopCoefficientOnQuotient R m n e x := by
  obtain ⟨a,rfl⟩ := orderedLaurentTopGeneratorToQuotient_surjective R m n x
  rw [orderedLaurentTopCoefficientOnQuotient_generator]
  change negativeLaurentWeightCoordinateEquiv R n (m+1)
    ((orderedLaurentTopQuotientEquiv R m n).symm
      ((orderedLaurentTopQuotientEquiv R m n) a)) e = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end VasiuICM
#print axioms VasiuICM.orderedLaurentTopCoefficientOnQuotient
#print axioms VasiuICM.orderedLaurentTopQuotientFiniteCoordinates_apply
