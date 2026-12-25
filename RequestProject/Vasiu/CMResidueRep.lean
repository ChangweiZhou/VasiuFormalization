import RequestProject.Vasiu.CMMainTheoremStatement
import RequestProject.Vasiu.AwayLiftPrincipal
import RequestProject.Vasiu.StageHeckePLocal
import RequestProject.Vasiu.RationalAwayIntegralResidueKernel


set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Torsion representatives from residues

For `G = q k` with `q` rational and `k` integral, and `C` the residue modulo `N` (prime to `p`) of
the away component of `k`, the rational vector `q (C e_j / N)` represents `G (e_j / N)`
(`isLatticeRep_residue`).
-/
noncomputable section
open IsDedekindDomain
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness StandardModularFullLevelReduction CanonicalShimuraModel

variable (p : ℕ) (hp : p.Prime)

/-- The entries of an integral matrix at a place away from `p` are those of the lift of its away
component. -/
theorem entry_eq_awayLift (k : generalLinearTwoMatrixIntegralSubgroup) (i j : Fin 2)
    (v : HeightOneSpectrum ℤ) (hv : v.asIdeal ≠ Ideal.span {(p : ℤ)}) :
    ((k.val : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j) v =
      ((((awayIntegralMatrixLift p hp (fullIntegralAwayMatrixRestriction p hp k)).val :
        Matrix (Fin 2) (Fin 2) (RationalAwayFromPIntegralProduct p)) i j ⟨v, hv⟩ :
          v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) := by
  have h := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp) =>
    ((M : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) i j) ⟨v, hv⟩)
    (awayIntegralMatrixLift_spec p hp (fullIntegralAwayMatrixRestriction p hp k))
  exact h.symm

/-- **Congruence of the entries with the residue** at places away from `p`. -/
theorem entry_congr_residue (k : generalLinearTwoMatrixIntegralSubgroup) (N : ℕ) (hN : N ≠ 0)
    (hNp : Nat.Coprime N p) (i j : Fin 2) (v : HeightOneSpectrum ℤ)
    (hv : v.asIdeal ≠ Ideal.span {(p : ℤ)}) :
    ∃ y ∈ v.adicCompletionIntegers ℚ,
      ((k.val : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j) v -
        ((((awayIntegralMatrixResidue p hp N hN hNp (fullIntegralAwayMatrixRestriction p hp k) :
          Matrix (Fin 2) (Fin 2) (ZMod N)) i j).val : ℕ) : v.adicCompletion ℚ) = N * y := by
  set x := (((awayIntegralMatrixLift p hp (fullIntegralAwayMatrixRestriction p hp k)).val :
    Matrix (Fin 2) (Fin 2) (RationalAwayFromPIntegralProduct p)) i j)
  set c := ((awayIntegralMatrixResidue p hp N hN hNp (fullIntegralAwayMatrixRestriction p hp k) :
    Matrix (Fin 2) (Fin 2) (ZMod N)) i j)
  have hres : rationalAwayIntegralResidue p hp N hN hNp x = c := rfl
  have : NeZero N := ⟨hN⟩
  have hz : rationalAwayIntegralResidue p hp N hN hNp (x - (c.val : RationalAwayFromPIntegralProduct p))
      = 0 := by
    rw [map_sub, hres, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨y, hy⟩ := (rationalAwayIntegralResidue_eq_zero_iff_dvd p hp N hN hNp _).mp hz
  refine ⟨(y ⟨v, hv⟩ : v.adicCompletion ℚ), (y ⟨v, hv⟩).2, ?_⟩
  have hv' := congrArg (fun z : RationalAwayFromPIntegralProduct p =>
    ((z ⟨v, hv⟩ : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ)) hy
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply] at hv'
  rw [entry_eq_awayLift p hp k i j v hv]
  push_cast at hv'
  exact hv'

include hp in
theorem pInt_natCast_div (N : ℕ) (hNp : Nat.Coprime N p) (a : ℕ) :
    RationalPIntegral.PInt p ((a : ℚ) / N) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : a = 0
  · left; simp [ha]
  by_cases hN : N = 0
  · left; simp [hN]
  right
  have hNp' : ¬ p ∣ N := by
    intro h
    have h3 : p ∣ Nat.gcd N p := Nat.dvd_gcd h dvd_rfl
    rw [hNp] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  rw [padicValRat.div (by exact_mod_cast ha) (by exact_mod_cast hN), padicValRat.of_nat,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hNp']
  simp

include hp in
theorem integers_of_pInt (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(p : ℤ)})
    (x : ℚ) (hx : RationalPIntegral.PInt p x) :
    algebraMap ℚ (v.adicCompletion ℚ) x ∈ v.adicCompletionIntegers ℚ := by
  have : Fact p.Prime := ⟨hp⟩
  have hvp : v = RationalPIntegral.pPlace p :=
    HeightOneSpectrum.ext (hv.trans (RationalPIntegral.pPlace_asIdeal p).symm)
  subst hvp
  have h := (RationalPIntegral.algebraMap_mem_integers_iff p x).mpr hx
  rw [eq_ratCast] at h ⊢
  exact h

include hp in
theorem ratCast_integers_of_pInt (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(p : ℤ)})
    (x : ℚ) (hx : RationalPIntegral.PInt p x) :
    ((x : ℚ) : v.adicCompletion ℚ) ∈ v.adicCompletionIntegers ℚ := by
  have h := integers_of_pInt p hp v hv x hx
  rw [eq_ratCast] at h
  exact h

/-- **The residue gives a torsion representative.** -/
theorem isLatticeRep_residue (q : RationalMatrixGL2) (k : generalLinearTwoMatrixIntegralSubgroup)
    (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p) (j : Fin 2) :
    IsLatticeRep (rationalMatrixToFiniteAdeles q * k.val)
      (fun i => if i = j then (1 / N : ℚ) else 0)
      ((q : Matrix (Fin 2) (Fin 2) ℚ).mulVec (fun i =>
        ((((awayIntegralMatrixResidue p hp N hN hNp (fullIntegralAwayMatrixRestriction p hp k) :
          Matrix (Fin 2) (Fin 2) (ZMod N)) i j).val : ℕ) : ℚ) / N)) := by
  set C := ((awayIntegralMatrixResidue p hp N hN hNp (fullIntegralAwayMatrixRestriction p hp k) :
    Matrix (Fin 2) (Fin 2) (ZMod N)))
  set K : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing :=
    ((k.val : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)
  set Ki : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing :=
    ((k.val⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)
  let am := algebraMap ℚ RationalFiniteAdeleRing
  let D : Fin 2 → RationalFiniteAdeleRing := fun l => am (((C l j).val : ℚ) / N) - K l j * am (1 / N)
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hint := RationalFiniteAdeleIntegralSet.mem_iff
  have hD : ∀ l, D l ∈ rationalFiniteAdeleIntegralSet := by
    intro l
    rw [hint]
    intro v
    show (am (((C l j).val : ℚ) / N) - K l j * am (1 / N)) v ∈ _
    rw [fa_sub_apply, fa_mul_apply]
    rw [fa_algebraMap_apply, fa_algebraMap_apply, eq_ratCast, eq_ratCast]
    by_cases hv : v.asIdeal = Ideal.span {(p : ℤ)}
    · refine sub_mem (ratCast_integers_of_pInt p hp v hv _ (pInt_natCast_div p hp N hNp _))
        (mul_mem ((hint _).mp (k.property.1 l j) v) ?_)
      have := pInt_natCast_div p hp N hNp 1
      simpa using ratCast_integers_of_pInt p hp v hv _ this
    · obtain ⟨y, hy, hxy⟩ := entry_congr_residue p hp k N hN hNp l j v hv
      have hNv : (N : v.adicCompletion ℚ) ≠ 0 := by
        have := (algebraMap ℚ (v.adicCompletion ℚ)).injective.ne hN0
        simpa using this
      have heq : ((((C l j).val : ℚ) / N : ℚ) : v.adicCompletion ℚ) - K l j v *
          ((1 / N : ℚ) : v.adicCompletion ℚ) = -y := by
        push_cast
        have hk : K l j v = N * y + ((C l j).val : v.adicCompletion ℚ) := by
          rw [← hxy]; ring
        rw [hk]
        field_simp
        ring
      rw [heq]
      exact neg_mem hy
  have hKi : K * Ki = 1 := by
    simp only [K, Ki]
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; rfl
  refine ⟨Ki.mulVec D, ?_, ?_⟩
  · intro i
    rw [hint]
    intro v
    have hKiv : ∀ l, Ki i l v ∈ v.adicCompletionIntegers ℚ := fun l =>
      (hint _).mp (k.property.2 i l) v
    have hw : Ki.mulVec D i = Ki i 0 * D 0 + Ki i 1 * D 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hw]
    change Ki i 0 v * D 0 v + Ki i 1 v * D 1 v ∈ v.adicCompletionIntegers ℚ
    exact add_mem (mul_mem (hKiv 0) ((hint _).mp (hD 0) v))
      (mul_mem (hKiv 1) ((hint _).mp (hD 1) v))
  · have hG : (((rationalMatrixToFiniteAdeles q * k.val : FiniteAdeleMatrixGL2)) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) =
        (q : Matrix (Fin 2) (Fin 2) ℚ).map am * K := rfl
    rw [hG, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hKi,
      Matrix.one_mulVec]
    have hinner : K.mulVec (fun i => am (if i = j then (1 / N : ℚ) else 0)) + D =
        fun l => am (((C l j).val : ℚ) / N) := by
      funext l
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, D]
      fin_cases j <;> simp
    rw [hinner]
    funext i
    exact RingHom.map_mulVec am _ _ i

end VasiuICM
