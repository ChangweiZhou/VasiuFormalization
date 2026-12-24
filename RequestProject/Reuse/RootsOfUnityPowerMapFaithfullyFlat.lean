import RequestProject.Reuse.RootsOfUnityPowerRootEquiv
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Faithful flatness and finite flat surjective geometry of the literal roots-of-unity power map. -/
noncomputable section
universe u
open Polynomial CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (R : Type u) [CommRing R] (m n : ℕ)

/-- Positive monic degree supplies faithfulness; the zero base ring is handled separately. -/
theorem rootsUnityPowerRootCover_faithfullyFlat (hm : m ≠ 0) :
    Module.FaithfullyFlat (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) := by
  let B := rootsUnityAlgebra R n
  let C := rootsUnityPowerRootCover R m n
  have hprops := rootsUnityPowerRootCover_finite_free_flat_fp R m n hm
  rcases subsingleton_or_nontrivial B with hB | hB
  · letI := hB
    letI : Module.Flat (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) := hprops.2.2.1
    refine { submodule_ne_top := ?_ }
    intro I hI
    exact (hI.ne_top (Subsingleton.elim I ⊤)).elim
  · letI := hB
    have hmonic : ((X : B[X]) ^ m - Polynomial.C (AdjoinRoot.root ((X : R[X]) ^ n - 1))).Monic :=
      monic_X_pow_sub_C _ hm
    let pb := AdjoinRoot.powerBasis' hmonic
    have hdim : pb.dim = m := by
      change ((X : B[X]) ^ m - Polynomial.C (AdjoinRoot.root ((X : R[X]) ^ n - 1))).natDegree = m
      exact natDegree_X_pow_sub_C _
    letI : Nonempty (Fin pb.dim) := ⟨⟨0, by rw [hdim]; exact Nat.pos_of_ne_zero hm⟩⟩
    exact Module.FaithfullyFlat.of_linearEquiv B (Fin pb.dim →₀ B) pb.basis.repr

/-- Transfer faithfulness through the explicit equivalence with the canonical power-map action. -/
theorem rootsUnityPowerAlgebra_faithfullyFlat (hm : m ≠ 0) :
    letI := rootsUnityPowerAlgebra R m n
    Module.FaithfullyFlat (rootsUnityAlgebra R n) (rootsUnityAlgebra R (m * n)) := by
  letI := rootsUnityPowerAlgebra R m n
  letI := rootsUnityPowerRootCover_faithfullyFlat R m n hm
  exact Module.FaithfullyFlat.of_linearEquiv (rootsUnityAlgebra R n)
    (rootsUnityPowerRootCover R m n) (rootsUnityPowerRootRelativeEquiv R m n).symm.toLinearEquiv

/-- The literal coordinate homomorphism is faithfully flat. -/
theorem rootsUnityPowerAlgHom_faithfullyFlat (hm : m ≠ 0) :
    (rootsUnityPowerAlgHom R m n).toRingHom.FaithfullyFlat :=
  rootsUnityPowerAlgebra_faithfullyFlat R m n hm

/-- The actual scheme power map, contravariant to x↦z^m. -/
def rootsUnityPowerMap :
    Spec (CommRingCat.of (rootsUnityAlgebra R (m * n))) ⟶
      Spec (CommRingCat.of (rootsUnityAlgebra R n)) :=
  Spec.map (CommRingCat.ofHom (rootsUnityPowerAlgHom R m n).toRingHom)

/-- Finite, flat, surjective and locally finitely presented, with no invertibility assumption. -/
theorem rootsUnityPowerMap_finite_flat_surjective_lfp (hm : m ≠ 0) :
    IsFinite (rootsUnityPowerMap R m n) ∧ Flat (rootsUnityPowerMap R m n) ∧
    Surjective (rootsUnityPowerMap R m n) ∧
    LocallyOfFinitePresentation (rootsUnityPowerMap R m n) := by
  let B := rootsUnityAlgebra R n
  let A := rootsUnityAlgebra R (m * n)
  let C := rootsUnityPowerRootCover R m n
  letI := rootsUnityPowerAlgebra R m n
  have hc := rootsUnityPowerRootCover_finite_free_flat_fp R m n hm
  letI : Module.Finite B C := hc.2.1
  letI : Algebra.FinitePresentation B C := hc.2.2.2
  let e : C ≃ₐ[B] A := rootsUnityPowerRootRelativeEquiv R m n
  letI : Module.Finite B A := Module.Finite.of_surjective e.toLinearMap e.surjective
  letI : Algebra.FinitePresentation B A := Algebra.FinitePresentation.equiv e
  have hfinite : IsFinite (rootsUnityPowerMap R m n) := by
    rw [rootsUnityPowerMap, IsFinite.SpecMap_iff]
    change (algebraMap B A).Finite
    exact (RingHom.finite_algebraMap).mpr inferInstance
  have hflatSurj : Flat (rootsUnityPowerMap R m n) ∧ Surjective (rootsUnityPowerMap R m n) :=
    (flat_and_surjective_SpecMap_iff
      (CommRingCat.ofHom (rootsUnityPowerAlgHom R m n).toRingHom)).mpr
        (rootsUnityPowerAlgHom_faithfullyFlat R m n hm)
  have hlfp : LocallyOfFinitePresentation (rootsUnityPowerMap R m n) := by
    rw [rootsUnityPowerMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    change (algebraMap B A).FinitePresentation
    exact (RingHom.finitePresentation_algebraMap).mpr inferInstance
  exact ⟨hfinite, hflatSurj.1, hflatSurj.2, hlfp⟩
end VasiuICM
