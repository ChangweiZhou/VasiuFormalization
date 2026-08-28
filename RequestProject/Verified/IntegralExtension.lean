import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Extending a generic lift over an integrally closed domain (Priority A)

This file formalizes the affine-algebraic version of "extending a generic lift
through a finite normalization over a DVR", the passage Vasiu uses in
`Va2_2003.tex` §6.8.1 when a point of the cover over the generic fibre is spread
out to a `V₀`-valued (DVR-valued) point.

## Mathematical content

Let `R` be an integrally closed domain, `K = Frac(R)` its fraction field, and
`B` an `R`-algebra that is integral over `R`.  Every `R`-algebra homomorphism
`φ : B → K` factors *uniquely* through an `R`-algebra homomorphism `ψ : B → R`:

1. every `b ∈ B` is integral over `R` (hypothesis `hB`);
2. hence its image `φ(b) ∈ K` is integral over `R`;
3. since `R` is integrally closed in `K`, `φ(b)` lies in the image of `R`.

Concretely `integralClosure R K = ⊥` (`IsIntegrallyClosed.integralClosure_eq_bot`),
so `φ` corestricts to `⊥ ≅ R` (`Algebra.botEquivOfInjective`).

This is the "generic lift ⇒ DVR-valued lift" layer of the local vertical slice.
-/

open Polynomial

namespace VasiuICM.Verified

/-
**Priority A — an integral `R`-algebra map to `Frac(R)` factors through `R`.**

Let `R` be an integrally closed domain with fraction field `K = FractionRing R`,
and let `B` be an `R`-algebra integral over `R`.  Then every `R`-algebra
homomorphism `φ : B → K` factors uniquely through an `R`-algebra homomorphism
`ψ : B → R`, in the sense that `algebraMap R K (ψ b) = φ b` for all `b`.

This is the affine algebraic form of extending a generic lift through a finite
normalization over a DVR (Vasiu `Va2_2003.tex` §6.8.1): the image of every
element of `B` under `φ` is integral over `R`, hence lies in `R` because `R` is
integrally closed in `K`.
-/
theorem integral_algHom_to_fractionRing_factors
    {R B : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [Algebra R B] (hB : Algebra.IsIntegral R B)
    (φ : B →ₐ[R] FractionRing R) :
    ∃! ψ : B →ₐ[R] R,
      ∀ b, algebraMap R (FractionRing R) (ψ b) = φ b := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : B →ₐ[R] R, ∀ b, algebraMap R (FractionRing R) (ψ b) = φ b := by
    have h_floor : ∀ b : B, φ b ∈ (⊥ : Subalgebra R (FractionRing R)) := by
      intro b;
      exact IsIntegrallyClosed.isIntegral_iff.mp ( hB.isIntegral b |> IsIntegral.map φ );
    choose f hf using h_floor;
    refine' ⟨ { toFun := f, map_one' := _, map_mul' := _, map_zero' := _, map_add' := _, commutes' := _ }, hf ⟩ <;> simp_all +decide [ Algebra.ofId ];
    · exact ( IsFractionRing.injective R ( FractionRing R ) ) ( by simp +decide [ hf ] );
    · exact fun x y => ( IsFractionRing.injective R ( FractionRing R ) ) ( by simp +decide [ hf, map_mul ] );
    · exact ( IsFractionRing.injective R ( FractionRing R ) ) ( by simp +decide [ hf ] );
    · intro x y;
      exact ( IsFractionRing.injective R ( FractionRing R ) ) ( by simp +decide [ hf, map_add ] );
    · intro r; exact ( IsFractionRing.injective R ( FractionRing R ) ) ( by aesop ) ;
  refine' ⟨ ψ, hψ, fun ψ' hψ' => _ ⟩;
  exact AlgHom.ext fun x => IsFractionRing.injective R ( FractionRing R ) <| by aesop;

end VasiuICM.Verified