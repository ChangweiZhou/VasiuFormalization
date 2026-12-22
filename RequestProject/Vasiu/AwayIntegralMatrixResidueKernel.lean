import RequestProject.Vasiu.AwayIntegralMatrixResidue
import RequestProject.Vasiu.AwayIntegralPrincipalCongruenceReadback

/-! The residue kernel is the existing represented principal congruence,
not a newly defined surrogate subgroup. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness
variable (p : ℕ) (hp : p.Prime)

theorem awayIntegralResidue_zero_iff_principal (N : ℕ) (hN : N ≠ 0)
    (hNp : Nat.Coprime N p) (x : RationalAwayFromPIntegralProduct p) :
    rationalAwayIntegralResidue p hp N hN hNp x = 0 ↔
      awayFromPIntegralMultiple p hp N (integralRingHom (hell := hp) x) := by
  rw [rationalAwayIntegralResidue_eq_zero_iff_dvd]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨integralRingHom (hell := hp) y, ?_, ?_⟩
    · change integralRingHom (hell := hp) y ∈ Set.range (rationalAwayFromPIntegralMap p hp)
      exact ⟨y,rfl⟩
    · rw [hy,map_mul,map_natCast]
  · exact integralRingHom_principal_lift (hp := hp) N x

theorem awayIntegralResidue_entry_iff (N : ℕ) (hN : N ≠ 0)
    (hNp : Nat.Coprime N p) (x : RationalAwayFromPIntegralProduct p) (i j : Fin 2) :
    rationalAwayIntegralResidue p hp N hN hNp x = (if i=j then 1 else 0) ↔
      awayFromPIntegralMultiple p hp N
        (integralRingHom (hell := hp) x - if i=j then 1 else 0) := by
  have h := awayIntegralResidue_zero_iff_principal p hp N hN hNp
    (x - if i=j then 1 else 0)
  by_cases hij : i=j
  · simpa only [if_pos hij,map_sub,map_one,sub_eq_zero] using! h
  · simpa only [if_neg hij,map_sub,map_zero,sub_eq_zero] using! h

theorem awayIntegralMatrixResidue_eq_one_iff (N : ℕ) (hN : N ≠ 0)
    (hNp : Nat.Coprime N p)
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp)) :
    awayIntegralMatrixResidue p hp N hN hNp g = 1 ↔
      generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g.val := by
  have he (i j : Fin 2) : integralRingHom (hell := hp)
      ((awayIntegralMatrixLift p hp g).val i j) = g.val.val i j :=
    congrArg (fun a : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp) => a.val i j)
      (awayIntegralMatrixLift_spec p hp g)
  constructor
  · intro h i j
    have hij := congrArg (fun a : Matrix.GeneralLinearGroup (Fin 2) (ZMod N) => a.val i j) h
    change rationalAwayIntegralResidue p hp N hN hNp ((awayIntegralMatrixLift p hp g).val i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j at hij
    rw [Matrix.one_apply] at hij
    have hm := (awayIntegralResidue_entry_iff p hp N hN hNp _ i j).mp hij
    rw [he] at hm
    exact hm
  · intro h
    apply Units.ext
    apply Matrix.ext
    intro i j
    change rationalAwayIntegralResidue p hp N hN hNp ((awayIntegralMatrixLift p hp g).val i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j
    rw [Matrix.one_apply,awayIntegralResidue_entry_iff,he]
    exact h i j

end VasiuICM
#print axioms VasiuICM.awayIntegralResidue_zero_iff_principal
#print axioms VasiuICM.awayIntegralMatrixResidue_eq_one_iff
