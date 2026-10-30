import RequestProject.Vasiu.UnsignedSwapMatrixConjugation
import RequestProject.Vasiu.AwayIntegralMatrixImage

/-! Unsigned swap conjugation on the ORIGINAL away-integral matrix subgroup,
constructed through its actual integral lift and image. -/
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness
variable (p : ℕ) (hp : p.Prime)

def awayIntegralUnsignedSwapConjugate :
    generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp) →*
      generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp) :=
  (awayIntegralMatrixImage p hp).comp
    ((unsignedSwapConjugate (RationalAwayFromPIntegralProduct p)).comp
      (awayIntegralMatrixLiftHom p hp))

theorem awayIntegralUnsignedSwapConjugate_matrix
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp)) :
    (awayIntegralUnsignedSwapConjugate p hp g).val =
      unsignedSwapConjugate (RationalAwayFromPAdeleRing p hp) g.val := by
  change Matrix.GeneralLinearGroup.map (integralRingHom (hell := hp))
    (unsignedSwapConjugate _ (awayIntegralMatrixLift p hp g)) = _
  rw [unsignedSwapConjugate_map, awayIntegralMatrixLift_spec]

theorem awayIntegralUnsignedSwapConjugate_residue
    (n : ℕ) (hn : n ≠ 0) (hnp : Nat.Coprime n p)
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp)) :
    awayIntegralMatrixResidue p hp n hn hnp (awayIntegralUnsignedSwapConjugate p hp g) =
      unsignedSwapConjugate (ZMod n) (awayIntegralMatrixResidue p hp n hn hnp g) := by
  change awayIntegralMatrixResidue p hp n hn hnp
    (awayIntegralMatrixImage p hp
      (unsignedSwapConjugate _ (awayIntegralMatrixLift p hp g))) = _
  rw [awayIntegralMatrixResidue_image, unsignedSwapConjugate_map]
  rfl

theorem awayIntegralUnsignedSwapConjugate_principalThree
    (hp5 : 5 ≤ p) (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp 3
      (awayIntegralUnsignedSwapConjugate p hp
        (awayPrincipalThreeIntegralMatrixHom p hp g)).val := by
  apply (awayIntegralMatrixResidue_eq_one_iff p hp 3 (by decide)
    (three_coprime_of_prime_five_le p hp hp5) _).mp
  rw [awayIntegralUnsignedSwapConjugate_residue]
  have hg := (awayIntegralMatrixResidue_eq_one_iff p hp 3 (by decide)
    (three_coprime_of_prime_five_le p hp hp5) _).mpr
    (awayPrincipalThreeIntegralMatrixHom_congruent p hp g)
  rw [hg, map_one]

end VasiuICM
#print axioms VasiuICM.awayIntegralUnsignedSwapConjugate_matrix
#print axioms VasiuICM.awayIntegralUnsignedSwapConjugate_residue
#print axioms VasiuICM.awayIntegralUnsignedSwapConjugate_principalThree
