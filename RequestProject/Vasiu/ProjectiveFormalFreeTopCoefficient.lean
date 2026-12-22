import RequestProject.Vasiu.OrderedLaurentTopQuotientFinite

/-! The actual negative Laurent generator module is isomorphic to the top
ordered quotient, not merely a finite source surjecting onto it. All-negative
coefficients vanish on boundaries. No completion theorem is asserted. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable (R : Type u) [CommRing R] (m : ℕ) (n : ℤ)

theorem partialLaurent_allNegative_coefficient_zero_below_top
    (S : OrderedLaurentIndex (m+1) m) (e : Fin (m+1) → ℤ)
    (he : ∀ i, e i < 0)
    (s : PartialLaurentRing (m+1) (orderedLaurentCoordinateSet S) R) :
    partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e s = 0 := by
  apply partialLaurentCoefficient_zero_of_not_mem
  intro hadm
  have hsurj : Function.Surjective (orderedLaurentTuple (m+1) m S) := by
    intro i
    apply (mem_tupleCoordinateSet _ i).mp
    by_contra hi
    exact (not_le_of_gt (he i)) (hadm i hi)
  have hc := Fintype.card_le_of_surjective _ hsurj
  simp only [Fintype.card_fin] at hc
  omega

theorem orderedLaurent_top_boundary_allNegative_coefficient_zero
    (b : OrderedLaurentWeightTerm R (m+1) m n)
    (S : OrderedLaurentIndex (m+1) (m+1))
    (e : Fin (m+1) → ℤ) (he : ∀ i, e i < 0) :
    partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e
      ((orderedLaurentWeightDifferential R (m+1) m n b S).val) = 0 := by
  change partialLaurentCoefficientLinear R (orderedLaurentCoordinateSet S) e
    (∑ j : Fin (m+1), (-1 : ℤ)^j.val •
      partialLaurentCoordinateRestriction R (orderedLaurentCoordinateSet_face_subset S j)
        ((b (orderedLaurentFace S j)).val)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [map_zsmul,partialLaurentCoefficientLinear_apply,partialLaurentCoefficient_restriction,
    partialLaurent_allNegative_coefficient_zero_below_top R m _ e he,zsmul_zero]

def orderedLaurentCanonicalTopIndex (N : ℕ) : OrderedLaurentIndex N N :=
  Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin N)).toOrderEmbedding)

@[simp] theorem orderedLaurentCanonicalTopIndex_tuple (N : ℕ) :
    orderedLaurentTuple N N (orderedLaurentCanonicalTopIndex N) = id := by
  unfold orderedLaurentTuple orderedLaurentCanonicalTopIndex
  rw [Equiv.symm_apply_apply]
  rfl

theorem orderedLaurentTopGeneratorToQuotient_injective :
    Function.Injective (orderedLaurentTopGeneratorToQuotient R m n) := by
  -- Mathlib v4.31: the quotient's additive structures no longer unify with the generic
  -- `AddMonoidHomClass` lemmas here, so compare two points directly.
  intro a₁ a₂ h12
  change Submodule.Quotient.mk (orderedLaurentTopGenerator R m n a₁) =
    Submodule.Quotient.mk (orderedLaurentTopGenerator R m n a₂) at h12
  have hr : orderedLaurentTopGenerator R m n (a₁ - a₂) ∈
      LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n) := by
    have hsub : orderedLaurentTopGenerator R m n (a₁ - a₂) =
        orderedLaurentTopGenerator R m n a₁ - orderedLaurentTopGenerator R m n a₂ :=
      (orderedLaurentTopGenerator R m n).map_sub a₁ a₂
    rw [hsub]
    exact (Submodule.Quotient.eq _).mp h12
  rw [← sub_eq_zero]
  generalize a₁ - a₂ = a at hr ⊢
  obtain ⟨b,hb⟩ := hr
  apply Subtype.ext
  apply Finsupp.ext
  intro e
  by_cases he : e ∈ a.val.support
  · have hneg : ∀ i, e i < 0 := (a.property he).1
    have hc := orderedLaurent_top_boundary_allNegative_coefficient_zero R m n b
      (orderedLaurentCanonicalTopIndex (m+1)) e hneg
    rw [hb,orderedLaurentTopGenerator_coefficient,orderedLaurentCanonicalTopIndex_tuple] at hc
    have hdet : alternatingTupleEval (Pi.basisFun R (Fin (m+1))).det id = 1 := by
      unfold alternatingTupleEval
      exact (Pi.basisFun R (Fin (m+1))).det_self
    simpa only [hdet,mul_one,Finsupp.zero_apply] using! hc
  · exact Finsupp.notMem_support_iff.mp he

def orderedLaurentTopQuotientEquiv :
    negativeLaurentWeightModule R (m+1) n ≃ₗ[R]
      (OrderedLaurentWeightTerm R (m+1) (m+1) n ⧸
        LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)) :=
  LinearEquiv.ofBijective (orderedLaurentTopGeneratorToQuotient R m n)
    ⟨orderedLaurentTopGeneratorToQuotient_injective R m n,
      orderedLaurentTopGeneratorToQuotient_surjective R m n⟩

end VasiuICM
#print axioms VasiuICM.orderedLaurent_top_boundary_allNegative_coefficient_zero
#print axioms VasiuICM.orderedLaurentTopGeneratorToQuotient_injective
#print axioms VasiuICM.orderedLaurentTopQuotientEquiv
