import RequestProject.Reuse.MonicIntegerRootMap
import Mathlib.RingTheory.Etale.StandardEtale

noncomputable section
namespace VasiuICM
open Polynomial

def monicIntegerEtalePair (F : ℤ[X]) (hF : F.Monic) : StandardEtalePair ℤ where
  f := F
  monic_f := hF
  g := F.derivative
  cond := ⟨1, 0, 1, by simp⟩

theorem monicIntegerEtalePair_etale (F : ℤ[X]) (hF : F.Monic) :
    Algebra.Etale ℤ (monicIntegerEtalePair F hF).Ring := inferInstance

variable (R : Type*) [CommRing R]

def monicIntegerEtaleRootMap (F : ℤ[X]) (hF : F.Monic) (a : R)
    (ha : (F.map (Int.castRingHom R)).IsRoot a)
    (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a)) :
    (monicIntegerEtalePair F hF).Ring →ₐ[ℤ] R :=
  (monicIntegerEtalePair F hF).lift a ⟨by
    simpa only [monicIntegerEtalePair, Polynomial.IsRoot, Polynomial.eval_map,
      Polynomial.aeval_def] using! ha, by
    simpa only [monicIntegerEtalePair, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.aeval_def] using! hu⟩

theorem monicIntegerEtaleRootMap_root (F : ℤ[X]) (hF : F.Monic) (a : R)
    (ha : (F.map (Int.castRingHom R)).IsRoot a)
    (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a)) :
    monicIntegerEtaleRootMap R F hF a ha hu (monicIntegerEtalePair F hF).X = a :=
  StandardEtalePair.lift_X _ _ _

theorem monicIntegerEtaleRootMap_scalar (F : ℤ[X]) (hF : F.Monic) (a : R)
    (ha : (F.map (Int.castRingHom R)).IsRoot a)
    (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a)) (n : ℤ) :
    monicIntegerEtaleRootMap R F hF a ha hu (algebraMap ℤ _ n) = algebraMap ℤ R n :=
  AlgHom.commutes _ n
end VasiuICM
#print axioms VasiuICM.monicIntegerEtalePair
#print axioms VasiuICM.monicIntegerEtalePair_etale
#print axioms VasiuICM.monicIntegerEtaleRootMap
#print axioms VasiuICM.monicIntegerEtaleRootMap_root
#print axioms VasiuICM.monicIntegerEtaleRootMap_scalar
