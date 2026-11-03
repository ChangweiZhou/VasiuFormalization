import RequestProject.Reuse.AdicCompletionRingMap
import RequestProject.Reuse.PinnedCompletionFGComplete
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
namespace VasiuICM
open Polynomial IsLocalRing
variable (A B : Type*) [CommRing A] [CommRing B]
variable (r : A) (φ : A →+* B) (y : B)

def polynomialParameterIdeal : Ideal A[X] := Ideal.span {C r, X}

theorem polynomialParameterIdeal_fg : (polynomialParameterIdeal A r).FG := by
  exact Submodule.fg_span ((Set.finite_singleton (X : A[X])).insert (C r))

def polynomialParameterEval : A[X] →+* B := Polynomial.eval₂RingHom φ y

@[simp]
theorem polynomialParameterEval_C (a : A) : polynomialParameterEval A B φ y (C a) = φ a :=
  Polynomial.eval₂_C _ _

@[simp]
theorem polynomialParameterEval_X : polynomialParameterEval A B φ y X = y :=
  Polynomial.eval₂_X _ _

variable [IsLocalRing B]
variable (hm : maximalIdeal B = Ideal.span {φ r, y})

include hm in
theorem polynomialParameterIdeal_map :
    (polynomialParameterIdeal A r).map (polynomialParameterEval A B φ y) = maximalIdeal B := by
  rw [hm]
  dsimp only [polynomialParameterIdeal]
  rw [Ideal.map_span, Set.image_pair, polynomialParameterEval_C, polynomialParameterEval_X]

include hm in
theorem polynomialParameterIdeal_le_comap :
    polynomialParameterIdeal A r ≤ (maximalIdeal B).comap (polynomialParameterEval A B φ y) :=
  (Ideal.map_le_iff_le_comap).mp (polynomialParameterIdeal_map A B r φ y hm).le

variable [IsAdicComplete (maximalIdeal B) B]

def completedPolynomialParameterMap : AdicCompletion (polynomialParameterIdeal A r) A[X] →+* B :=
  adicCompletionRingMap (polynomialParameterIdeal A r) (maximalIdeal B)
    (polynomialParameterEval A B φ y) (polynomialParameterIdeal_le_comap A B r φ y hm)

@[simp]
theorem completedPolynomialParameterMap_of (P : A[X]) :
    completedPolynomialParameterMap A B r φ y hm
      (AdicCompletion.of (polynomialParameterIdeal A r) A[X] P) =
      polynomialParameterEval A B φ y P :=
  adicCompletionRingMap_of _ _ _ _ P
end VasiuICM
#print axioms VasiuICM.polynomialParameterIdeal
#print axioms VasiuICM.polynomialParameterIdeal_fg
#print axioms VasiuICM.polynomialParameterEval
#print axioms VasiuICM.polynomialParameterEval_C
#print axioms VasiuICM.polynomialParameterEval_X
#print axioms VasiuICM.polynomialParameterIdeal_map
#print axioms VasiuICM.polynomialParameterIdeal_le_comap
#print axioms VasiuICM.completedPolynomialParameterMap
#print axioms VasiuICM.completedPolynomialParameterMap_of
