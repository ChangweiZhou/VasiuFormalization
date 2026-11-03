import RequestProject.Reuse.CompletedPolynomialParameterMap
import Mathlib.RingTheory.AdicCompletion.Functoriality

noncomputable section
namespace VasiuICM
open Polynomial IsLocalRing
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing B]
variable (r : A) (φ : A →+* B) (y : B)
variable (hm : maximalIdeal B = Ideal.span {φ r, y})
variable [IsAdicComplete (maximalIdeal B) B]

theorem completedPolynomialParameterMap_surjective
    (hs : Function.Surjective ((residue B).comp φ)) :
    Function.Surjective (completedPolynomialParameterMap A B r φ y hm) := by
  let I := polynomialParameterIdeal A r
  let T := AdicCompletion I A[X]
  let e := completedPolynomialParameterMap A B r φ y hm
  let J : Ideal T := I.map (algebraMap A[X] T)
  have he : e.comp (algebraMap A[X] T) = polynomialParameterEval A B φ y := by
    exact RingHom.ext (fun P => completedPolynomialParameterMap_of A B r φ y hm P)
  have hJ : J.map e = maximalIdeal B := by
    dsimp only [J]
    rw [Ideal.map_map, he]
    exact polynomialParameterIdeal_map A B r φ y hm
  letI : IsAdicComplete J T :=
    PinnedCompletion.selfComplete_of_fg I (polynomialParameterIdeal_fg A r)
  letI : IsHausdorff (J.map e) B := by
    rw [hJ]
    infer_instance
  apply surjective_of_mk_map_comp_surjective (I := J) e
  intro z
  let eqv : B ⧸ J.map e ≃+* ResidueField B := Ideal.quotEquivOfEq hJ
  obtain ⟨a, ha⟩ := hs (eqv z)
  refine ⟨AdicCompletion.of I A[X] (C a), eqv.injective ?_⟩
  change eqv (Ideal.Quotient.mk (J.map e) (e _)) = eqv z
  have hread (b : B) : eqv (Ideal.Quotient.mk (J.map e) b) = residue B b := by
    exact Ideal.quotEquivOfEq_mk hJ b
  rw [hread]
  change residue B (completedPolynomialParameterMap A B r φ y hm
    (AdicCompletion.of I A[X] (C a))) = eqv z
  rw [completedPolynomialParameterMap_of, polynomialParameterEval_C]
  exact ha
end VasiuICM
#print axioms VasiuICM.completedPolynomialParameterMap_surjective
