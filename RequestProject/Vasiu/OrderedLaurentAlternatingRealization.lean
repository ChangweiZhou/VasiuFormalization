import RequestProject.Vasiu.LaurentWeightAlternatingCochains
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Actual ordered-subset scalar data extend canonically to alternating forms
via the native exterior-power basis. This uses no division or factorial units. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N m : ℕ)

abbrev OrderedLaurentIndex := Set.powersetCard (Fin N) m

def orderedLaurentTuple (S : OrderedLaurentIndex N m) : Fin m → Fin N :=
  Set.powersetCard.ofFinEmbEquiv.symm S

def orderedLaurentAlternatingExtension (a : OrderedLaurentIndex N m → R) :
    LaurentAlternatingCochain R N m :=
  exteriorPower.alternatingMapLinearEquiv.symm
    (((Pi.basisFun R (Fin N)).exteriorPower m).constr R a)

theorem orderedLaurentAlternatingExtension_readback
    (a : OrderedLaurentIndex N m → R) (S : OrderedLaurentIndex N m) :
    alternatingTupleEval (orderedLaurentAlternatingExtension R N m a)
      (orderedLaurentTuple N m S) = a S := by
  change (exteriorPower.alternatingMapLinearEquiv.symm
    (((Pi.basisFun R (Fin N)).exteriorPower m).constr R a))
      (fun i => Pi.basisFun R (Fin N) (orderedLaurentTuple N m S i)) = a S
  rw [exteriorPower.alternatingMapLinearEquiv_symm_apply]
  change (((Pi.basisFun R (Fin N)).exteriorPower m).constr R a)
    (exteriorPower.ιMulti_family R m (Pi.basisFun R (Fin N)) S) = a S
  rw [← exteriorPower.basis_apply]
  exact Module.Basis.constr_basis _ _ _ _

theorem orderedLaurentAlternatingExtension_unique
    (c : LaurentAlternatingCochain R N m) :
    orderedLaurentAlternatingExtension R N m
      (fun S => alternatingTupleEval c (orderedLaurentTuple N m S)) = c := by
  apply exteriorPower.alternatingMapLinearEquiv.injective
  unfold orderedLaurentAlternatingExtension
  rw [LinearEquiv.apply_symm_apply]
  apply ((Pi.basisFun R (Fin N)).exteriorPower m).ext
  intro S
  rw [Module.Basis.constr_basis, exteriorPower.basis_apply]
  change c (fun i => Pi.basisFun R (Fin N) (orderedLaurentTuple N m S i)) =
    exteriorPower.alternatingMapLinearEquiv c
      (exteriorPower.ιMulti R m (fun i => Pi.basisFun R (Fin N) (orderedLaurentTuple N m S i)))
  exact (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _).symm

end VasiuICM
#print axioms VasiuICM.orderedLaurentAlternatingExtension_readback
#print axioms VasiuICM.orderedLaurentAlternatingExtension_unique
