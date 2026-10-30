import RequestProject.Vasiu.AwayIntegralMatrixResidueKernel
import RequestProject.Vasiu.OriginalThreeKernelReduction

/-! The ORIGINAL represented principal-three away-from-p subgroup maps to the
actual finite reduction kernels. Its integral matrix and congruence evidence
are extracted from the original subgroup predicate, not supplied separately. -/
noncomputable section
namespace VasiuICM
open GeneralLinearCoordinate
variable (p : ℕ) (hp : p.Prime)

def awayPrincipalThreeIntegralMatrixHom :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 →*
      generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp) where
  toFun g := ⟨affineGroupPointsMulEquiv (Fin 2) ℚ g.val,g.property.1⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (affineGroupPointsMulEquiv (Fin 2) ℚ)
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul (affineGroupPointsMulEquiv (Fin 2) ℚ) g.val h.val

theorem awayPrincipalThreeIntegralMatrixHom_congruent
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp 3
      (awayPrincipalThreeIntegralMatrixHom p hp g).val := g.property.2

def awayPrincipalThreeResidueHom (hp5 : 5 ≤ p)
    (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p) (hthree : 3 ∣ N) :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 →* drinfeldReductionKernel hthree where
  toFun g := ⟨awayIntegralMatrixResidue p hp N hN hNp
      (awayPrincipalThreeIntegralMatrixHom p hp g),by
    change Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3))
      (awayIntegralMatrixResidue p hp N hN hNp
        (awayPrincipalThreeIntegralMatrixHom p hp g)) = 1
    rw [awayIntegralMatrixResidue_reduce p hp 3 N (by decide) hN
      (three_coprime_of_prime_five_le p hp hp5) hNp hthree]
    exact (awayIntegralMatrixResidue_eq_one_iff p hp 3 (by decide)
      (three_coprime_of_prime_five_le p hp hp5) _).mpr
      (awayPrincipalThreeIntegralMatrixHom_congruent p hp g)⟩
  map_one' := by
    apply Subtype.ext
    exact map_one ((awayIntegralMatrixResidue p hp N hN hNp).comp
      (awayPrincipalThreeIntegralMatrixHom p hp))
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul ((awayIntegralMatrixResidue p hp N hN hNp).comp
      (awayPrincipalThreeIntegralMatrixHom p hp)) g h

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeIntegralMatrixHom
#print axioms VasiuICM.awayPrincipalThreeResidueHom
