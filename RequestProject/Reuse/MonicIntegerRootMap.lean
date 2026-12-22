import Mathlib.RingTheory.AdjoinRoot

noncomputable section
namespace VasiuICM
open Polynomial
variable (R : Type*) [CommRing R]

def monicIntegerRootMap (F : ℤ[X]) (a : R)
    (ha : (F.map (Int.castRingHom R)).IsRoot a) : AdjoinRoot F →+* R :=
  AdjoinRoot.lift (Int.castRingHom R) a (by simpa only [Polynomial.IsRoot, Polynomial.eval_map] using! ha)

theorem monicIntegerRootMap_root (F : ℤ[X]) (a : R)
    (ha : (F.map (Int.castRingHom R)).IsRoot a) :
    monicIntegerRootMap R F a ha (AdjoinRoot.root F) = a := by
  exact AdjoinRoot.lift_root _

theorem monicIntegerRootMap_scalar (F : ℤ[X]) (a : R)
    (ha : (F.map (Int.castRingHom R)).IsRoot a) :
    (monicIntegerRootMap R F a ha).comp (AdjoinRoot.of F) = Int.castRingHom R := by
  exact AdjoinRoot.lift_comp_of _

theorem monicIntegerRootMap_finite_free (F : ℤ[X]) (hF : F.Monic) :
    Module.Finite ℤ (AdjoinRoot F) ∧ Module.Free ℤ (AdjoinRoot F) :=
  ⟨hF.finite_adjoinRoot, hF.free_adjoinRoot⟩
end VasiuICM
#print axioms VasiuICM.monicIntegerRootMap
#print axioms VasiuICM.monicIntegerRootMap_root
#print axioms VasiuICM.monicIntegerRootMap_scalar
#print axioms VasiuICM.monicIntegerRootMap_finite_free
