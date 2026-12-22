import Mathlib.RingTheory.AdjoinRoot
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! The affine roots-of-unity algebra and its finite flat geometry without an invertibility hypothesis. -/
noncomputable section
universe uR uB
open CategoryTheory AlgebraicGeometry Polynomial
namespace VasiuICM

abbrev rootsUnityAlgebra (R : Type uR) [CommRing R] (n : ℕ) :=
  AdjoinRoot ((X : R[X]) ^ n - 1)

def rootsUnityStructure (R : Type uR) [CommRing R] (n : ℕ) :
    Spec (CommRingCat.of (rootsUnityAlgebra R n)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R n)))

/-- The canonical generator satisfies the actual power relation. -/
theorem rootsUnityAlgebra_root_pow (R : Type uR) [CommRing R] (n : ℕ) :
    AdjoinRoot.root ((X : R[X]) ^ n - 1) ^ n = 1 := by
  have h := AdjoinRoot.aeval_algHom_eq_zero ((X : R[X]) ^ n - 1)
    (AlgHom.id R (rootsUnityAlgebra R n))
  simpa [sub_eq_zero] using! h

/-- Maps from the coordinate algebra are exactly roots of unity in the target algebra. -/
def rootsUnityAlgebraHomEquiv (R : Type uR) [CommRing R]
    (B : Type uB) [CommRing B] [Algebra R B] (n : ℕ) :
    (rootsUnityAlgebra R n →ₐ[R] B) ≃ {x : B // x ^ n = 1} where
  toFun q := ⟨q (AdjoinRoot.root ((X : R[X]) ^ n - 1)), by
    have h := AdjoinRoot.aeval_algHom_eq_zero ((X : R[X]) ^ n - 1) q
    simpa [sub_eq_zero] using! h⟩
  invFun x := AdjoinRoot.liftAlgHom ((X : R[X]) ^ n - 1) (Algebra.ofId R B) x.val
    (by simpa using! (sub_eq_zero.mpr x.property))
  left_inv q := AdjoinRoot.liftAlgHom_eq_algHom _ q
  right_inv x := by
    apply Subtype.ext
    exact AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem rootsUnityAlgebraHomEquiv_apply (R : Type uR) [CommRing R]
    (B : Type uB) [CommRing B] [Algebra R B] (n : ℕ)
    (q : rootsUnityAlgebra R n →ₐ[R] B) :
    (rootsUnityAlgebraHomEquiv R B n q).val =
      q (AdjoinRoot.root ((X : R[X]) ^ n - 1)) := rfl

@[simp] theorem rootsUnityAlgebraHomEquiv_symm_root (R : Type uR) [CommRing R]
    (B : Type uB) [CommRing B] [Algebra R B] (n : ℕ) (x : {x : B // x ^ n = 1}) :
    (rootsUnityAlgebraHomEquiv R B n).symm x (AdjoinRoot.root ((X : R[X]) ^ n - 1)) = x.val :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The actual monic quotient has finite free underlying module and finite flat affine structure map. -/
theorem rootsUnityStructure_finite_flat_lfp (R : Type uR) [CommRing R]
    (n : ℕ) (hn : n ≠ 0) :
    Module.Free R (rootsUnityAlgebra R n) ∧ Module.Finite R (rootsUnityAlgebra R n) ∧
      IsFinite (rootsUnityStructure R n) ∧ Flat (rootsUnityStructure R n) ∧
      LocallyOfFinitePresentation (rootsUnityStructure R n) := by
  have hmonic : ((X : R[X]) ^ n - 1).Monic := by
    simpa using! (Polynomial.monic_X_pow_sub_C (1 : R) hn)
  letI : Module.Free R (rootsUnityAlgebra R n) := hmonic.free_adjoinRoot
  letI : Module.Finite R (rootsUnityAlgebra R n) := hmonic.finite_adjoinRoot
  have hfinite : IsFinite (rootsUnityStructure R n) := by
    change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R n))))
    rw [IsFinite.SpecMap_iff]
    change (algebraMap R (rootsUnityAlgebra R n)).Finite
    simpa only [RingHom.finite_algebraMap] using!
      (inferInstance : Module.Finite R (rootsUnityAlgebra R n))
  have hflat : Flat (rootsUnityStructure R n) := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R n))))
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    change (algebraMap R (rootsUnityAlgebra R n)).Flat
    simpa only [RingHom.flat_algebraMap_iff] using!
      (inferInstance : Module.Flat R (rootsUnityAlgebra R n))
  have hlfp : LocallyOfFinitePresentation (rootsUnityStructure R n) := by
    change LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R n))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    change (algebraMap R (rootsUnityAlgebra R n)).FinitePresentation
    simpa only [RingHom.finitePresentation_algebraMap] using!
      (inferInstance : Algebra.FinitePresentation R (rootsUnityAlgebra R n))
  exact ⟨inferInstance, inferInstance, hfinite, hflat, hlfp⟩
end VasiuICM
