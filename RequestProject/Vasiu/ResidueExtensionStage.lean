import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

set_option backward.isDefEq.respectTransparency false

/-! A finite residue-field extension is realized by a localization of a
polynomial ring. No primitive element, separability, or monic lift is used. -/
noncomputable section
universe u v
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsLocalRing R]
variable (L : Type v) [Field L] [Algebra R L]
  [Algebra (IsLocalRing.ResidueField R) L]
  [IsScalarTower R (IsLocalRing.ResidueField R) L]

theorem residueExtension_algebraMap_ker :
    RingHom.ker (algebraMap R L) = IsLocalRing.maximalIdeal R := by
  ext r
  change algebraMap R L r = 0 ↔ r ∈ IsLocalRing.maximalIdeal R
  rw [IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R) L]
  rw [map_eq_zero]
  exact IsLocalRing.residue_eq_zero_iff r

theorem residueExtension_polynomial_presentation
    [Module.Finite (IsLocalRing.ResidueField R) L] :
    ∃ n : ℕ, ∃ f : MvPolynomial (Fin n) R →ₐ[R] L, Function.Surjective f := by
  letI : Algebra.FiniteType R L := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType R (IsLocalRing.ResidueField R))
    (inferInstance : Algebra.FiniteType (IsLocalRing.ResidueField R) L)
  exact Algebra.FiniteType.iff_quotient_mvPolynomial''.mp inferInstance

variable {R L} {n : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] L)

local instance residueExtension_polynomial_kernel_prime :
    (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime f.toRingHom

abbrev residueExtensionStage := Localization.AtPrime (RingHom.ker f.toRingHom)

theorem residueExtensionStage_flat : Module.Flat R (residueExtensionStage f) := by
  exact Module.Flat.trans R (MvPolynomial (Fin n) R) (residueExtensionStage f)

theorem residueExtensionStage_noetherian [IsNoetherianRing R] :
    IsNoetherianRing (residueExtensionStage f) := inferInstance

theorem residueExtensionStage_maximal_comap :
    (IsLocalRing.maximalIdeal (residueExtensionStage f)).comap
      (algebraMap R (residueExtensionStage f)) = IsLocalRing.maximalIdeal R := by
  rw [IsScalarTower.algebraMap_eq R (MvPolynomial (Fin n) R), ← Ideal.comap_comap,
    ← Ideal.under_def (A := MvPolynomial (Fin n) R),
    IsLocalization.AtPrime.under_maximalIdeal (residueExtensionStage f)
      (RingHom.ker f.toRingHom)]
  ext r
  change f (algebraMap R (MvPolynomial (Fin n) R) r) = 0 ↔
    r ∈ IsLocalRing.maximalIdeal R
  rw [f.commutes]
  change r ∈ RingHom.ker (algebraMap R L) ↔ r ∈ IsLocalRing.maximalIdeal R
  rw [residueExtension_algebraMap_ker R L]

theorem residueExtensionStage_isLocalHom :
    IsLocalHom (algebraMap R (residueExtensionStage f)) :=
  ((IsLocalRing.local_hom_TFAE _).out 5 1).mp (residueExtensionStage_maximal_comap f)

theorem residueExtensionStage_faithfullyFlat :
    Module.FaithfullyFlat R (residueExtensionStage f) := by
  letI := residueExtensionStage_flat f
  letI := residueExtensionStage_isLocalHom f
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- The residue field of this actual localized polynomial ring is the given L. -/
def residueExtensionStage_residueEquiv (hf : Function.Surjective f) :
    IsLocalRing.ResidueField (residueExtensionStage f) ≃+* L := by
  letI : (RingHom.ker f.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f.toRingHom hf
  exact (IsLocalization.AtPrime.equivQuotMaximalIdeal
    (RingHom.ker f.toRingHom) (residueExtensionStage f)).toRingEquiv.symm.trans
      (RingHom.quotientKerEquivOfSurjective hf)
end VasiuICM

#print axioms VasiuICM.residueExtension_algebraMap_ker
#print axioms VasiuICM.residueExtension_polynomial_presentation
#print axioms VasiuICM.residueExtensionStage_flat
#print axioms VasiuICM.residueExtensionStage_noetherian
#print axioms VasiuICM.residueExtensionStage_maximal_comap
#print axioms VasiuICM.residueExtensionStage_isLocalHom
#print axioms VasiuICM.residueExtensionStage_faithfullyFlat
#print axioms VasiuICM.residueExtensionStage_residueEquiv
