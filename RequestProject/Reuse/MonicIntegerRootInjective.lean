import RequestProject.Reuse.MonicIntegerRootMap
import RequestProject.Reuse.FiniteFieldPrimitiveIntegerLift
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.GaussLemma

noncomputable section
namespace VasiuICM
open Polynomial

theorem monicInteger_irreducible_of_residue_minpoly (p : ℕ) [Fact p.Prime]
    (k : Type*) [Field k] [CharP k p] [Finite k] (F : ℤ[X]) (hF : F.Monic) :
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    ∀ α : k, F.map (Int.castRingHom (ZMod p)) = minpoly (ZMod p) α → Irreducible F := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  intro α hred
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) F hF
  rw [hred]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral α)

theorem monicIntegerRootMap_injective (R : Type*) [CommRing R] [CharZero R]
    (F : ℤ[X]) (hF : F.Monic) (hirr : Irreducible F) (a : R)
    (ha : (F.map (Int.castRingHom R)).IsRoot a) :
    Function.Injective (monicIntegerRootMap R F a ha) := by
  letI : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hirr.prime
  letI := hF.finite_adjoinRoot
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply Ideal.eq_bot_of_comap_eq_bot (R := ℤ)
  -- Mathlib v4.34: the goal is stated with `Ideal.under`.
  show Ideal.comap (algebraMap ℤ (AdjoinRoot F)) (RingHom.ker _) = ⊥
  rw [RingHom.comap_ker]
  change RingHom.ker ((monicIntegerRootMap R F a ha).comp (AdjoinRoot.of F)) = ⊥
  rw [monicIntegerRootMap_scalar]
  exact (RingHom.injective_iff_ker_eq_bot _).mp Int.cast_injective
end VasiuICM
#print axioms VasiuICM.monicInteger_irreducible_of_residue_minpoly
#print axioms VasiuICM.monicIntegerRootMap_injective
