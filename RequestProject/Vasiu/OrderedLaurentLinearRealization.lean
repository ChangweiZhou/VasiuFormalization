import RequestProject.Vasiu.PartialLaurentLinearInsertion
import RequestProject.Vasiu.OrderedLaurentHomogeneousRealization

/-! R-linearity of the actual finite-support ordered-to-alternating tuple
realization. Both finite support and the precise coefficients are produced. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N m : ℕ)

abbrev OrderedLaurentSectionTerm :=
  ∀ S : OrderedLaurentIndex N m, PartialLaurentRing N (orderedLaurentCoordinateSet S) R

def orderedLaurentTupleRealization (s : OrderedLaurentSectionTerm R N m) :
    PartialLaurentTupleTerm (N := N) R m :=
  Classical.choose (exists_orderedLaurent_finiteSupport_realization R N m s)

@[simp] theorem orderedLaurentTupleRealization_coefficient
    (s : OrderedLaurentSectionTerm R N m) (e : Fin N → ℤ) (v : Fin m → Fin N) :
    partialLaurentCoefficient R (tupleCoordinateSet v) e (orderedLaurentTupleRealization R N m s v) =
      alternatingTupleEval (orderedLaurentAlternatingExtension R N m
        (fun S => partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e (s S))) v :=
  (Classical.choose_spec (exists_orderedLaurent_finiteSupport_realization R N m s)).2 e v

@[simp] theorem orderedLaurentTupleRealization_readback
    (s : OrderedLaurentSectionTerm R N m) (S : OrderedLaurentIndex N m) :
    orderedLaurentTupleRealization R N m s (orderedLaurentTuple N m S) = s S :=
  (Classical.choose_spec (exists_orderedLaurent_finiteSupport_realization R N m s)).1 S

lemma orderedLaurentAlternatingExtension_add (s t : OrderedLaurentIndex N m → R) :
    orderedLaurentAlternatingExtension R N m (s+t) =
      orderedLaurentAlternatingExtension R N m s + orderedLaurentAlternatingExtension R N m t := by
  simp [orderedLaurentAlternatingExtension, map_add]

lemma orderedLaurentAlternatingExtension_smul (r : R) (s : OrderedLaurentIndex N m → R) :
    orderedLaurentAlternatingExtension R N m (r • s) = r • orderedLaurentAlternatingExtension R N m s := by
  simp [orderedLaurentAlternatingExtension, map_smul]

def orderedLaurentTupleRealizationLinear :
    OrderedLaurentSectionTerm R N m →ₗ[R] PartialLaurentTupleTerm (N := N) R m where
  toFun := orderedLaurentTupleRealization R N m
  map_add' s t := by
    funext v
    apply partialLaurent_coefficients_ext
    intro e
    have hcoeff : (fun S => partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e ((s+t) S)) =
        (fun S => partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e (s S)) +
        (fun S => partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e (t S)) := by
      funext S
      exact (partialLaurentCoefficientLinear R _ e).map_add _ _
    change _ = (partialLaurentCoefficientLinear R _ e)
      (orderedLaurentTupleRealization R N m s v + orderedLaurentTupleRealization R N m t v)
    rw [map_add]
    simp only [partialLaurentCoefficientLinear_apply, orderedLaurentTupleRealization_coefficient,
      hcoeff, orderedLaurentAlternatingExtension_add]
    rfl
  map_smul' r s := by
    funext v
    apply partialLaurent_coefficients_ext
    intro e
    have hcoeff : (fun S => partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e ((r • s) S)) =
        r • (fun S => partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e (s S)) := by
      funext S
      exact (partialLaurentCoefficientLinear R _ e).map_smul r _
    change _ = (partialLaurentCoefficientLinear R _ e) (r • orderedLaurentTupleRealization R N m s v)
    rw [map_smul]
    simp only [partialLaurentCoefficientLinear_apply, orderedLaurentTupleRealization_coefficient,
      hcoeff, orderedLaurentAlternatingExtension_smul]
    rfl

theorem orderedLaurentTupleRealization_weight
    (s : OrderedLaurentSectionTerm R N m) (n : ℤ)
    (hs : ∀ S, s S ∈ partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n) :
    ∀ v, orderedLaurentTupleRealization R N m s v ∈ partialLaurentWeightComponent N (tupleCoordinateSet v) R n := by
  obtain ⟨t,ht,hw,hc⟩ := exists_orderedLaurent_homogeneous_realization R s n hs
  have heq : orderedLaurentTupleRealization R N m s = t := by
    funext v
    apply partialLaurent_coefficients_ext
    intro e
    rw [orderedLaurentTupleRealization_coefficient, hc]
  rw [heq]
  exact hw

end VasiuICM
#print axioms VasiuICM.orderedLaurentTupleRealizationLinear
#print axioms VasiuICM.orderedLaurentTupleRealization_weight
