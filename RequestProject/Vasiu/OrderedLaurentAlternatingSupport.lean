import RequestProject.Vasiu.OrderedLaurentAlternatingRealization
import RequestProject.Vasiu.PartialLaurentTupleCoefficientSupport

/-! Ordered Laurent coefficient support extends to the exact alternating
realization. Vanishing outside a tuple's inverted coordinates follows from
an ACTUAL zero determinant column, not an assumed support correspondence. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N m : ℕ)

theorem orderedLaurentAlternatingExtension_supported
    (e : Fin N → ℤ) (a : OrderedLaurentIndex N m → R)
    (ha : ∀ S, ¬ LaurentWeightAdmissible e (orderedLaurentTuple N m S) → a S = 0) :
    LaurentWeightSupported e
      (alternatingTupleEval (orderedLaurentAlternatingExtension R N m a)) := by
  classical
  intro v hv
  obtain ⟨k,hk,hkv⟩ : ∃ k, e k < 0 ∧ k ∉ Set.range v := by
    simpa only [LaurentWeightAdmissible,not_forall,Classical.not_imp,exists_prop] using! hv
  change (exteriorPower.alternatingMapLinearEquiv.symm
    (((Pi.basisFun R (Fin N)).exteriorPower m).constr R a))
      (fun i => Pi.basisFun R (Fin N) (v i)) = 0
  rw [exteriorPower.alternatingMapLinearEquiv_symm_apply]
  change (((Pi.basisFun R (Fin N)).exteriorPower m).constr R a)
    (exteriorPower.ιMulti R m (fun i => Pi.basisFun R (Fin N) (v i))) = 0
  rw [Module.Basis.constr_apply]
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hzero : a S = 0
  · simp [hzero]
  have hAdm : LaurentWeightAdmissible e (orderedLaurentTuple N m S) := by
    by_contra hn
    exact hzero (ha S hn)
  obtain ⟨j,hj⟩ := hAdm k hk
  have hd : ((Pi.basisFun R (Fin N)).exteriorPower m).repr
      (exteriorPower.ιMulti R m (fun i => Pi.basisFun R (Fin N) (v i))) S = 0 := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have hi : v i ≠ k := fun h => hkv ⟨i,h⟩
    change (Pi.basisFun R (Fin N)).coord (orderedLaurentTuple N m S j)
      (Pi.basisFun R (Fin N) (v i)) = 0
    rw [hj]
    simp [Module.Basis.coord_apply,hi,Ne.symm hi]
  simp only [hd,zero_smul]

theorem actual_orderedLaurent_coefficients_realized
    (s : ∀ S : OrderedLaurentIndex N m,
      PartialLaurentRing N (tupleCoordinateSet (orderedLaurentTuple N m S)) R)
    (e : Fin N → ℤ) :
    ∃ c : LaurentAlternatingCochain R N m,
      LaurentWeightSupported e (alternatingTupleEval c) ∧
      ∀ S, alternatingTupleEval c (orderedLaurentTuple N m S) =
        partialLaurentCoefficient R (tupleCoordinateSet (orderedLaurentTuple N m S)) e (s S) := by
  let a := fun S => partialLaurentCoefficient R
    (tupleCoordinateSet (orderedLaurentTuple N m S)) e (s S)
  refine ⟨orderedLaurentAlternatingExtension R N m a,?_,?_⟩
  · apply orderedLaurentAlternatingExtension_supported
    intro S hS
    apply partialLaurentCoefficient_zero_of_not_mem
    exact fun he => hS ((partialLaurentExponent_tuple_iff _ e).mp he)
  · exact fun S => orderedLaurentAlternatingExtension_readback R N m a S

end VasiuICM
#print axioms VasiuICM.orderedLaurentAlternatingExtension_supported
#print axioms VasiuICM.actual_orderedLaurent_coefficients_realized
