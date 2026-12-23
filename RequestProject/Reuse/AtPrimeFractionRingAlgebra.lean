import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # The two algebra structures on the fraction field of a prime localization

Since Mathlib v4.31, instance search gives `FractionRing (Localization.AtPrime p)` its
`Localization.AtPrime p`-algebra structure through the instance for fraction rings of
algebras over the base ring, not through the localization's own structure.  The two
structures agree; this file records that, for proofs that compare them.
-/

namespace VasiuICM.AtPrimeFractionRingAlgebra

theorem algebraMap_eq
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime]
    (a : Localization.AtPrime p) :
    algebraMap (Localization.AtPrime p) (FractionRing (Localization.AtPrime p)) a =
      @algebraMap (Localization.AtPrime p) (FractionRing (Localization.AtPrime p)) _ _
        OreLocalization.instAlgebra a := by
  let A := Localization.AtPrime p
  have h := IsLocalization.ringHom_ext (M := p.primeCompl) (S := A)
    (j := algebraMap A (FractionRing A))
    (k := @algebraMap A (FractionRing A) _ _ OreLocalization.instAlgebra) (by
      ext r
      simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq]
      rw [← IsScalarTower.algebraMap_apply])
  exact congrArg (fun f : A →+* FractionRing A => f a) h

theorem algebra_eq
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime] :
    (inferInstance : Algebra (Localization.AtPrime p) (FractionRing (Localization.AtPrime p))) =
      OreLocalization.instAlgebra :=
  Algebra.algebra_ext _ _ (algebraMap_eq p)

end VasiuICM.AtPrimeFractionRingAlgebra
