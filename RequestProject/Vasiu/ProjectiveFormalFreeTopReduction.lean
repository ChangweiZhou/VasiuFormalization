import RequestProject.Vasiu.ProjectiveFormalFreeTopExtraction
import RequestProject.Vasiu.ProjectiveFormalFreeOrderedQuotient

/-! Actual coefficient reduction on top quotient classes and explicit
negative-coordinate naturality, before any inverse-limit assertion. -/
noncomputable section
universe u v
namespace VasiuICM

theorem partialLaurentCoefficient_coefficientMap
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] {N : ℕ}
    (φ : R →+* A) (J : Finset (Fin N)) (e : Fin N → ℤ)
    (p : PartialLaurentRing N J R) :
    partialLaurentCoefficient A J e (partialLaurentCoefficientRingMap φ J p) =
      φ (partialLaurentCoefficient R J e p) := by
  by_cases he : e ∈ partialLaurentExponent N J
  · rw [partialLaurentCoefficient_admissible A J ⟨e,he⟩,
      partialLaurentCoefficient_admissible R J ⟨e,he⟩]
    rfl
  · rw [partialLaurentCoefficient_zero_of_not_mem A J e _ he,
      partialLaurentCoefficient_zero_of_not_mem R J e _ he,map_zero]

variable (R : Type u) [CommRing R] (m : ℕ) (n : ℤ) (I : Ideal R)

def orderedLaurentTopQuotientReduction :
    (OrderedLaurentWeightTerm R (m+1) (m+1) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)) →ₗ[R]
    (OrderedLaurentWeightTerm (R ⧸ I) (m+1) (m+1) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential (R ⧸ I) (m+1) m n)) := by
  let L := (orderedLaurentWeightCoefficientQuotientEquiv R (m+1) (m+1) n I).toLinearMap.comp
    (I • (⊤ : Submodule R (OrderedLaurentWeightTerm R (m+1) (m+1) n))).mkQ
  let P := LinearMap.range (orderedLaurentWeightDifferential (R ⧸ I) (m+1) m n)
  refine (LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)).liftQ
    ((P.mkQ.restrictScalars R).comp L) ?_
  rintro x ⟨b,rfl⟩
  change Submodule.Quotient.mk
    (orderedLaurentWeightCoefficientQuotientEquiv R (m+1) (m+1) n I
      (Submodule.Quotient.mk (orderedLaurentWeightDifferential R (m+1) m n b))) = 0
  rw [orderedLaurentWeightCoefficientQuotientEquiv_mk,
    orderedLaurentWeightCoefficientMap_differential]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩

@[simp] theorem orderedLaurentTopQuotientReduction_mk
    (s : OrderedLaurentWeightTerm R (m+1) (m+1) n) :
    orderedLaurentTopQuotientReduction R m n I (Submodule.Quotient.mk s) =
      Submodule.Quotient.mk (orderedLaurentWeightCoefficientMap (Ideal.Quotient.mk I) (m+1) n s) := by
  change Submodule.Quotient.mk
    (orderedLaurentWeightCoefficientQuotientEquiv R (m+1) (m+1) n I
      (Submodule.Quotient.mk s)) = _
  rw [orderedLaurentWeightCoefficientQuotientEquiv_mk]

theorem orderedLaurentTopQuotientReduction_coordinates
    (x : OrderedLaurentWeightTerm R (m+1) (m+1) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n))
    (e : negativeLaurentWeights (m+1) n) :
    orderedLaurentTopQuotientFiniteCoordinates (R ⧸ I) m n
      (orderedLaurentTopQuotientReduction R m n I x) e =
      Ideal.Quotient.mk I (orderedLaurentTopQuotientFiniteCoordinates R m n x e) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro s
  rw [orderedLaurentTopQuotientReduction_mk,
    orderedLaurentTopQuotientFiniteCoordinates_apply,
    orderedLaurentTopQuotientFiniteCoordinates_apply,
    orderedLaurentTopCoefficientOnQuotient_mk,orderedLaurentTopCoefficientOnQuotient_mk]
  exact partialLaurentCoefficient_coefficientMap (Ideal.Quotient.mk I) _ _ _

end VasiuICM
#print axioms VasiuICM.orderedLaurentTopQuotientReduction
#print axioms VasiuICM.orderedLaurentTopQuotientReduction_coordinates
