import RequestProject.Vasiu.ProjectiveIdealOrderedGlobalRestriction
import Mathlib.Tactic.FinCases

/-! Ordered two-chart combinatorics for the actual projective Cech gluing inverse. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ}

theorem orderedLaurent_one_ext (S T : OrderedLaurentIndex N 1)
    (h : orderedLaurentTuple N 1 S 0 = orderedLaurentTuple N 1 T 0) : S = T := by
  apply Set.powersetCard.ofFinEmbEquiv.symm.injective
  apply DFunLike.ext
  intro k
  fin_cases k
  exact h

def orderedLaurent_pair (S T : OrderedLaurentIndex N 1)
    (h : orderedLaurentTuple N 1 S 0 < orderedLaurentTuple N 1 T 0) :
    OrderedLaurentIndex N 2 :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono
    (fun k : Fin 2 => if k = 0 then orderedLaurentTuple N 1 S 0
      else orderedLaurentTuple N 1 T 0) (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all))

theorem orderedLaurent_pair_face_zero (S T : OrderedLaurentIndex N 1)
    (h : orderedLaurentTuple N 1 S 0 < orderedLaurentTuple N 1 T 0) :
    orderedLaurentFace (orderedLaurent_pair S T h) 0 = T := by
  apply orderedLaurent_one_ext
  rw [orderedLaurentTuple_face]
  simp [orderedLaurentTuple, orderedLaurent_pair, Fin.removeNth_apply]

theorem orderedLaurent_pair_face_one (S T : OrderedLaurentIndex N 1)
    (h : orderedLaurentTuple N 1 S 0 < orderedLaurentTuple N 1 T 0) :
    orderedLaurentFace (orderedLaurent_pair S T h) 1 = S := by
  apply orderedLaurent_one_ext
  rw [orderedLaurentTuple_face]
  simp [orderedLaurentTuple, orderedLaurent_pair, Fin.removeNth_apply]

theorem polynomialProjectiveOrderedOpen_two (R : Type u) [CommRing R]
    (S : OrderedLaurentIndex N 2) :
    polynomialProjectiveOrderedOpen N R S =
      polynomialProjectiveOrderedOpen N R (orderedLaurentFace S 0) ⊓
      polynomialProjectiveOrderedOpen N R (orderedLaurentFace S 1) := by
  have hs : orderedLaurentCoordinateSet S =
      {orderedLaurentTuple N 2 S 0, orderedLaurentTuple N 2 S 1} := by
    ext i
    rw [mem_tupleCoordinateSet]
    constructor
    · rintro ⟨k,rfl⟩
      fin_cases k <;> simp
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have hf (j : Fin 2) : orderedLaurentCoordinateSet (orderedLaurentFace S j) =
      {orderedLaurentTuple N 1 (orderedLaurentFace S j) 0} := by
    ext i
    rw [mem_tupleCoordinateSet]
    constructor
    · rintro ⟨k,rfl⟩
      fin_cases k
      simp
    · simp only [Finset.mem_singleton]
      rintro rfl
      exact ⟨0,rfl⟩
  have hne : orderedLaurentTuple N 2 S 0 ≠ orderedLaurentTuple N 2 S 1 :=
    (Set.powersetCard.ofFinEmbEquiv.symm S).injective.ne (by decide)
  simp only [polynomialProjectiveOrderedOpen,hs,hf,partialLaurentDenominator_eq_prod]
  simp only [Finset.prod_pair hne,Finset.prod_singleton,Proj.basicOpen_mul]
  rw [orderedLaurentTuple_face,orderedLaurentTuple_face]
  simp [Fin.removeNth_apply,inf_comm]

end VasiuICM
#print axioms VasiuICM.orderedLaurent_pair_face_zero
#print axioms VasiuICM.orderedLaurent_pair_face_one
#print axioms VasiuICM.polynomialProjectiveOrderedOpen_two
