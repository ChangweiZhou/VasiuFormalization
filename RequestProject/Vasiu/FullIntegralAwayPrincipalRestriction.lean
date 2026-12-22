import RequestProject.Vasiu.FullIntegralAwayMatrixRestriction
import RequestProject.Vasiu.AwayIntegralMatrixResidueKernel

/-! Actual full principal congruence restricts to the same away principal
congruence; hence its literal away-integral residue is one. -/
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness

 theorem finiteAdeleIntegralMultiple_awayRestriction
    (p : ℕ) (hp : p.Prime) (N : ℕ) (x : RationalFiniteAdeleRing)
    (hx : finiteAdeleIntegralMultiple N x) :
    awayFromPIntegralMultiple p hp N (rationalFiniteAdeleAwayRestriction p hp x) := by
  obtain ⟨a,ha,hx⟩ := hx
  refine ⟨rationalFiniteAdeleAwayRestriction p hp a,?_,?_⟩
  · apply (RationalAwayFromPIntegralSet.mem_iff _).mpr
    intro v
    exact (RationalFiniteAdeleIntegralSet.mem_iff a).mp ha v.val
  · rw [hx,map_mul,map_natCast]

 theorem fullIntegralAwayMatrixRestriction_principal
    (p : ℕ) (hp : p.Prime) (N : ℕ)
    (u : generalLinearTwoMatrixPrincipalLevel N) :
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N
      (fullIntegralAwayMatrixRestriction p hp ⟨u.val,u.property.1⟩).val := by
  intro i j
  have h := finiteAdeleIntegralMultiple_awayRestriction p hp N _ (u.property.2 i j)
  change awayFromPIntegralMultiple p hp N
    (rationalFiniteAdeleAwayRestriction p hp (u.val i j) - if i=j then 1 else 0)
  by_cases hij : i=j
  · simpa only [if_pos hij,map_sub,map_one] using! h
  · simpa only [if_neg hij,map_sub,map_zero] using! h

 theorem fullIntegralAwayMatrixRestriction_principal_residue
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p)
    (u : generalLinearTwoMatrixPrincipalLevel N) :
    awayIntegralMatrixResidue p hp N hN hNp
      (fullIntegralAwayMatrixRestriction p hp ⟨u.val,u.property.1⟩) = 1 :=
  (awayIntegralMatrixResidue_eq_one_iff p hp N hN hNp _).2
    (fullIntegralAwayMatrixRestriction_principal p hp N u)

end VasiuICM
#print axioms VasiuICM.finiteAdeleIntegralMultiple_awayRestriction
#print axioms VasiuICM.fullIntegralAwayMatrixRestriction_principal
#print axioms VasiuICM.fullIntegralAwayMatrixRestriction_principal_residue
