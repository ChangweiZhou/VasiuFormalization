import RequestProject.Reuse.MonicIntegerEtaleRootMap
import RequestProject.Reuse.PrimitiveFiniteFieldSurjective

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))

def monicIntegerEtaleResidueMap : (monicIntegerEtalePair F hF).Ring →+* ResidueField R :=
  (residue R).comp (monicIntegerEtaleRootMap R F hF a ha hu).toRingHom

def monicIntegerEtaleResiduePrime : Ideal (monicIntegerEtalePair F hF).Ring :=
  RingHom.ker (monicIntegerEtaleResidueMap R F hF a ha hu)

theorem monicIntegerEtaleResidueMap_root :
    monicIntegerEtaleResidueMap R F hF a ha hu (monicIntegerEtalePair F hF).X = residue R a := by
  change residue R (monicIntegerEtaleRootMap R F hF a ha hu _) = _
  rw [monicIntegerEtaleRootMap_root]

theorem monicIntegerEtaleResiduePrime_isPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime := by
  exact RingHom.ker_isPrime _

theorem monicIntegerEtaleResidueMap_surjective (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField R) p] [Finite (ResidueField R)] :
    letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
    ∀ α : ResidueField R, IntermediateField.adjoin (ZMod p) {α} = ⊤ →
      residue R a = α → Function.Surjective (monicIntegerEtaleResidueMap R F hF a ha hu) := by
  letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
  intro α hα hres
  exact primitiveFiniteField_surjective p (ResidueField R) _
    (monicIntegerEtaleResidueMap R F hF a ha hu) (monicIntegerEtalePair F hF).X α hα
    ((monicIntegerEtaleResidueMap_root R F hF a ha hu).trans hres)
end VasiuICM
#print axioms VasiuICM.monicIntegerEtaleResidueMap
#print axioms VasiuICM.monicIntegerEtaleResiduePrime
#print axioms VasiuICM.monicIntegerEtaleResidueMap_root
#print axioms VasiuICM.monicIntegerEtaleResiduePrime_isPrime
#print axioms VasiuICM.monicIntegerEtaleResidueMap_surjective
