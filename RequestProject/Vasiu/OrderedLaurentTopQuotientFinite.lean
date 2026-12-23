import RequestProject.Vasiu.PartialLaurentFullCoordinateMap
import RequestProject.Vasiu.OrderedLaurentTopResidualGenerators

/-! A literal linear map from the finite negative-weight coefficient module
surjects onto the actual top ordered-term quotient by the differential range. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (m : ℕ) (n : ℤ)

def orderedLaurentTopGenerator : negativeLaurentWeightModule R (m+1) n →ₗ[R]
    OrderedLaurentWeightTerm R (m+1) (m+1) n where
  -- Mathlib v4.34: Laurent rings are a structure; build one from the coefficients `a.val`.
  toFun a S := ⟨alternatingTupleEval (Pi.basisFun R (Fin (m+1))).det
      (orderedLaurentTuple (m+1) (m+1) S) •
      partialLaurentFullCoordinateMap R _ (orderedLaurentTopCoordinateSet S) (AddMonoidAlgebra.ofCoeff a.val),
    Submodule.smul_mem _ _ (partialLaurentFullCoordinateMap_weight R _ _ n a.val
      (fun e he => (a.property he).2))⟩
  map_add' a b := by
    funext S
    apply Subtype.ext
    simp [map_add,smul_add]
  map_smul' r a := by
    funext S
    apply Subtype.ext
    change alternatingTupleEval (Pi.basisFun R (Fin (m+1))).det
      (orderedLaurentTuple (m+1) (m+1) S) •
      partialLaurentFullCoordinateMap R _ (orderedLaurentTopCoordinateSet S) (AddMonoidAlgebra.ofCoeff (r • a.val)) =
      r • (alternatingTupleEval (Pi.basisFun R (Fin (m+1))).det
        (orderedLaurentTuple (m+1) (m+1) S) •
        partialLaurentFullCoordinateMap R _ (orderedLaurentTopCoordinateSet S) (AddMonoidAlgebra.ofCoeff a.val))
    rw [show AddMonoidAlgebra.ofCoeff (r • a.val) = r • AddMonoidAlgebra.ofCoeff a.val from rfl,
      map_smul]
    exact smul_comm _ _ _

theorem orderedLaurentTopGenerator_coefficient
    (a : negativeLaurentWeightModule R (m+1) n) (e : Fin (m+1) → ℤ)
    (S : OrderedLaurentIndex (m+1) (m+1)) :
    partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e
      ((orderedLaurentTopGenerator R m n a S).val) =
      a.val e * alternatingTupleEval (Pi.basisFun R (Fin (m+1))).det
        (orderedLaurentTuple (m+1) (m+1) S) := by
  change partialLaurentCoefficientLinear R (orderedLaurentCoordinateSet S) e
    (alternatingTupleEval (Pi.basisFun R (Fin (m+1))).det
      (orderedLaurentTuple (m+1) (m+1) S) •
      partialLaurentFullCoordinateMap R _ (orderedLaurentTopCoordinateSet S) (AddMonoidAlgebra.ofCoeff a.val)) = _
  rw [map_smul,partialLaurentCoefficientLinear_apply,partialLaurentFullCoordinateMap_coefficient]
  exact mul_comm _ _

def orderedLaurentTopGeneratorToQuotient : negativeLaurentWeightModule R (m+1) n →ₗ[R]
    (OrderedLaurentWeightTerm R (m+1) (m+1) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)) :=
  (LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)).mkQ.comp
    (orderedLaurentTopGenerator R m n)

theorem orderedLaurentTopGeneratorToQuotient_surjective :
    Function.Surjective (orderedLaurentTopGeneratorToQuotient R m n) := by
  intro q
  obtain ⟨s,rfl⟩ := (LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)).mkQ_surjective q
  obtain ⟨b,hb,a,ha⟩ := orderedLaurent_top_residual_generators R
    (fun S => (s S).val) n (fun S => (s S).property)
  let bw : OrderedLaurentWeightTerm R (m+1) m n := fun S => ⟨b S,hb S⟩
  have hs : s = orderedLaurentWeightDifferential R (m+1) m n bw +
      orderedLaurentTopGenerator R m n a := by
    funext S
    apply Subtype.ext
    apply partialLaurent_coefficients_ext
    intro e
    have hadd := map_add (partialLaurentCoefficientLinear R (orderedLaurentCoordinateSet S) e)
      ((orderedLaurentWeightDifferential R (m+1) m n bw S).val)
      ((orderedLaurentTopGenerator R m n a S).val)
    change partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e ((s S).val) =
      partialLaurentCoefficientLinear R (orderedLaurentCoordinateSet S) e
        (((orderedLaurentWeightDifferential R (m+1) m n bw S).val) +
          ((orderedLaurentTopGenerator R m n a S).val))
    rw [hadd,partialLaurentCoefficientLinear_apply,partialLaurentCoefficientLinear_apply,
      orderedLaurentTopGenerator_coefficient]
    exact ha e S
  refine ⟨a,?_⟩
  change _ = (LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)).mkQ s
  rw [hs,map_add]
  have hz : (LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)).mkQ
      (orderedLaurentWeightDifferential R (m+1) m n bw) = 0 := by
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨bw,rfl⟩
  rw [hz,zero_add]
  rfl

theorem orderedLaurentTopQuotient_finite :
    Module.Finite R (OrderedLaurentWeightTerm R (m+1) (m+1) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)) := by
  letI := negativeLaurentWeightModule_finite R (m+1) n
  exact Module.Finite.of_surjective (orderedLaurentTopGeneratorToQuotient R m n)
    (orderedLaurentTopGeneratorToQuotient_surjective R m n)

end VasiuICM
#print axioms VasiuICM.orderedLaurentTopGenerator_coefficient
#print axioms VasiuICM.orderedLaurentTopGeneratorToQuotient_surjective
#print axioms VasiuICM.orderedLaurentTopQuotient_finite
