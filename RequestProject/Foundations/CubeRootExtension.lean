import RequestProject.Reuse.AdjoinRootLiftHomCompat
import Mathlib

/-!
# Cube-root extensions `A[u]/(u³ - κ)`

Iteration 2, track B (`docs/ITERATION_02_LOG.md`).  For a commutative ring `A` and `κ ∈ A`,
`CubeRootExtension.Ext κ = A[u]/(u³ - κ)` is free of rank three; when `3` and `κ` are units it
is **étale** (it is the standard étale algebra of the pair `(u³ - κ, 1)`), and the induced map
on prime spectra is **surjective** (faithful flatness).  These are the steps of the explicit
level-nine cover of the integral level-three modular curve.
-/

namespace VasiuICM
namespace CubeRootExtension

open Polynomial

variable {A : Type*} [CommRing A]

/-- The cube-root extension `A[u]/(u³ - κ)`. -/
abbrev Ext (κ : A) : Type _ := AdjoinRoot (X ^ 3 - C κ)

theorem monic (κ : A) : (X ^ 3 - C κ : A[X]).Monic := monic_X_pow_sub_C κ (by norm_num)

instance free (κ : A) : Module.Free A (Ext κ) := (monic κ).free_adjoinRoot
instance finite (κ : A) : Module.Finite A (Ext κ) := (monic κ).finite_adjoinRoot

/-- The adjoined cube root. -/
noncomputable abbrev root (κ : A) : Ext κ := AdjoinRoot.root _

theorem root_pow (κ : A) : root κ ^ 3 = algebraMap A (Ext κ) κ := by
  have h := AdjoinRoot.aeval_eq (f := (X ^ 3 - C κ : A[X])) (X ^ 3 - C κ)
  rw [AdjoinRoot.mk_self, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
  exact h

/-- The standard étale pair `(u³ - κ, 1)`. -/
noncomputable def pair (κ : A) (h3 : IsUnit (3 : A)) (hκ : IsUnit κ) : StandardEtalePair A where
  f := X ^ 3 - C κ
  monic_f := monic κ
  g := 1
  cond := by
    obtain ⟨ki, e1⟩ := hκ.exists_right_inv
    obtain ⟨ti, e2⟩ := h3.exists_right_inv
    refine ⟨C (ki * ti) * X, -C ki, 1, ?_⟩
    have e1' : C κ * C ki = 1 := by rw [← C_mul, e1, C_1]
    have e2' : C (3 : A) * C ti = 1 := by rw [← C_mul, e2, C_1]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, C_mul, pow_one]
    rw [show ((3 : ℕ) : A) = 3 by norm_num, show 3 - 1 = 2 by rfl]
    linear_combination (X ^ 3 * C ki) * e2' + e1'

/-- `Ext κ` is the standard étale algebra of `pair`. -/
noncomputable def equivPair (κ : A) (h3 : IsUnit (3 : A)) (hκ : IsUnit κ) :
    Ext κ ≃ₐ[A] (pair κ h3 hκ).Ring :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftHom _ (pair κ h3 hκ).X (pair κ h3 hκ).hasMap_X.1)
    ((pair κ h3 hκ).lift (root κ)
      ⟨by rw [show (pair κ h3 hκ).f = X ^ 3 - C κ from rfl, AdjoinRoot.aeval_eq,
            AdjoinRoot.mk_self],
       by simp [show (pair κ h3 hκ).g = 1 from rfl]⟩)
    ((pair κ h3 hκ).hom_ext (by simp [StandardEtalePair.lift_X, AdjoinRoot.liftHom_root]))
    (AdjoinRoot.algHom_ext (by simp [StandardEtalePair.lift_X, AdjoinRoot.liftHom_root]))

/-- **A cube-root extension by a unit, with `3` a unit, is étale.** -/
theorem etale (κ : A) (h3 : IsUnit (3 : A)) (hκ : IsUnit κ) : Algebra.Etale A (Ext κ) :=
  Algebra.Etale.of_equiv (equivPair κ h3 hκ).symm

/-- **The map on prime spectra is surjective.** -/
theorem comap_surjective (κ : A) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap A (Ext κ))) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro x; exact (IsEmpty.false x).elim
  · haveI : Nontrivial (Ext κ) := by
      have := (AdjoinRoot.powerBasis' (monic κ)).finrank
      rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C] at this
      exact Module.nontrivial_of_finrank_pos (R := A) (by rw [this]; norm_num)
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

end CubeRootExtension
end VasiuICM

#print axioms VasiuICM.CubeRootExtension.etale
#print axioms VasiuICM.CubeRootExtension.comap_surjective
