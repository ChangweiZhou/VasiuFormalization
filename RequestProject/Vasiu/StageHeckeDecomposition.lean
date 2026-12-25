import RequestProject.Vasiu.StageHeckeGeneral
import RequestProject.Vasiu.AwayLiftPrincipal
import RequestProject.Vasiu.StageHeckeAway
import RequestProject.Vasiu.StandardModularFullLevelSaturation

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Decomposing a level-conjugating adelic matrix

If `G` conjugates `K(N)` into `K(N')` (levels prime to `p`), then
`G = lift(h⁻¹) · F · r` with `r` a rational scalar, `F` integral with trivial away component, and
`h` an away matrix conjugating `K^p(N)` into `K^p(N')`.
-/
noncomputable section
open IsDedekindDomain
namespace VasiuICM.StandardModularPeriodUniformization
open RationalPIntegral StandardModularFullLevelReduction GeneralLinearTwoAwayFromPCompactness

variable (p : ℕ) (hp : p.Prime)

theorem integral_of_forall_place (M : FiniteAdeleMatrixGL2)
    (h : ∀ v, finiteMatrixIntegralAt v M) : generalLinearTwoMatrixIntegral M :=
  ⟨fun i j => (RationalFiniteAdeleIntegralSet.mem_iff _).mpr fun v => (h v).1 i j,
    fun i j => (RationalFiniteAdeleIntegralSet.mem_iff _).mpr fun v => (h v).2 i j⟩

theorem scalar_commute_finite (r : ℚˣ) (X : FiniteAdeleMatrixGL2) :
    rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r) * X =
      X * rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r) := by
  apply Units.ext
  have hS : (rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r)).val =
      Matrix.scalar (Fin 2) (algebraMap ℚ RationalFiniteAdeleRing (r : ℚ)) := by
    apply Matrix.ext; intro i j
    change algebraMap ℚ RationalFiniteAdeleRing (if i = j then (r : ℚ) else 0) = _
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  simp only [Units.val_mul, hS]
  exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) X.val).eq

theorem scalar_commute_away (r : ℚˣ)
    (X : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
    Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp)
        (rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r)) * X =
      X * Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp)
        (rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r)) := by
  apply Units.ext
  have hS : (Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp)
      (rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r))).val =
      Matrix.scalar (Fin 2) (rationalFiniteAdeleAwayRestriction p hp
        (algebraMap ℚ RationalFiniteAdeleRing (r : ℚ))) := by
    apply Matrix.ext; intro i j
    change rationalFiniteAdeleAwayRestriction p hp
      (algebraMap ℚ RationalFiniteAdeleRing (if i = j then (r : ℚ) else 0)) = _
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  simp only [Units.val_mul, hS]
  exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) X.val).eq

theorem exists_hecke_decomposition (N N' : AwayRationalDrinfeldIndex p) (G : FiniteAdeleMatrixGL2)
    (hG : ∀ k ∈ generalLinearTwoMatrixPrincipalLevel N.val,
      G⁻¹ * k * G ∈ generalLinearTwoMatrixPrincipalLevel N'.val) :
    ∃ (r : ℚˣ) (hinv : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp))
      (F : generalLinearTwoMatrixIntegralSubgroup),
      fullIntegralAwayMatrixRestriction p hp F = 1 ∧
      G = awayMatrixFullLift p hp hinv * F.val *
        rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r) ∧
      AwayHeckeCondition p hp N N' hinv⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  let q := rationalAdelicLatticeBasisChange G
  let k0 : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor G, rationalAdelicLatticeIntegralFactor_integral G⟩
  have hf : rationalMatrixToFiniteAdeles q * k0.val = G :=
    rationalAdelicLatticeLeftFactor_factorization G
  have hNp : ¬ p ∣ N.val := (Nat.Prime.coprime_iff_not_dvd hp).mp N.coprime.symm
  let qm : Matrix (Fin 2) (Fin 2) ℚ := q
  let qi : Matrix (Fin 2) (Fin 2) ℚ := ((q⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ)
  have h12 : ∀ k l, PInt p ((qi * elem 0 1 * qm) k l) := fun k l => by
    simpa [qi, qm, Matrix.coe_units_inv] using
      rational_conj_pInt p N.val N'.val hNp G hG q k0 hf true k l
  have h21 : ∀ k l, PInt p ((qi * elem 1 0 * qm) k l) := fun k l => by
    simpa [qi, qm, Matrix.coe_units_inv] using
      rational_conj_pInt p N.val N'.val hNp G hG q k0 hf false k l
  have hqq : qm * qi = 1 := by
    simp only [qm, qi]; rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; rfl
  obtain ⟨a, ha1, ha2⟩ := exists_pPower_normalize p qm qi hqq
    (pInt_all_of_offDiagonal p qm qi hqq h12 h21)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let r : ℚˣ := Units.mk0 ((p : ℚ) ^ a) (zpow_ne_zero _ hp0)
  let q' : RationalMatrixGL2 := Matrix.GeneralLinearGroup.scalar (Fin 2) r⁻¹ * q
  have hq'1 : ∀ i j, PInt p ((q' : Matrix (Fin 2) (Fin 2) ℚ) i j) := by
    intro i j
    have : (q' : Matrix (Fin 2) (Fin 2) ℚ) i j = (p : ℚ) ^ (-a) * qm i j := by
      simp [q', qm, r, Matrix.GeneralLinearGroup.scalar, zpow_neg]
    rw [this]; exact ha1 i j
  have hq'2 : ∀ i j, PInt p (((q'⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) i j) := by
    intro i j
    have : ((q'⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) i j = (p : ℚ) ^ a * qi i j := by
      simp [q', qi, r, Matrix.GeneralLinearGroup.scalar, mul_inv_rev, mul_comm]
    rw [this]; exact ha2 i j
  let Y : FiniteAdeleMatrixGL2 := rationalMatrixToFiniteAdeles q' * k0.val
  let hinv := Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) Y
  let Fv : FiniteAdeleMatrixGL2 := (awayMatrixFullLift p hp hinv)⁻¹ * Y
  have hres : Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) Fv = 1 := by
    simp only [Fv, map_mul, map_inv, awayMatrixFullLift_restrict, hinv, inv_mul_cancel]
  have hFint : generalLinearTwoMatrixIntegral Fv := by
    apply integral_of_forall_place
    intro v
    by_cases hv : v.asIdeal = Ideal.span {(p:ℤ)}
    · have hvp : v = pPlace p := HeightOneSpectrum.ext (hv.trans (pPlace_asIdeal p).symm)
      subst hvp
      refine finiteMatrixIntegralAt_mul _
        (finiteMatrixIntegralAt_inv _ (awayMatrixFullLift_integralAt_p p hp hinv _ (pPlace_asIdeal p)))
        (finiteMatrixIntegralAt_mul _ ⟨fun i j => (algebraMap_mem_integers_iff p _).mpr (hq'1 i j),
          fun i j => by rw [← map_inv]; exact (algebraMap_mem_integers_iff p _).mpr (hq'2 i j)⟩
          (finiteMatrixIntegralAt_of_integral _ k0))
    · have hent : ∀ (M : FiniteAdeleMatrixGL2),
          Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) M = 1 →
          ∀ i j, (M i j) v ∈ v.adicCompletionIntegers ℚ := by
        intro M hM i j
        have := congrArg (fun X : GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp) =>
          ((X : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) i j) ⟨v, hv⟩) hM
        change (M i j) v = _ at this
        rw [this, Units.val_one, Matrix.one_apply]
        split_ifs
        · exact (v.adicCompletionIntegers ℚ).one_mem
        · exact (v.adicCompletionIntegers ℚ).zero_mem
      exact ⟨hent Fv hres, hent Fv⁻¹ (by rw [map_inv, hres, inv_one])⟩
  let F : generalLinearTwoMatrixIntegralSubgroup := ⟨Fv, hFint⟩
  have hFres : fullIntegralAwayMatrixRestriction p hp F = 1 := Subtype.ext hres
  let S := rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r)
  have hYdec : awayMatrixFullLift p hp hinv * Fv = Y := by
    simp only [Fv, mul_inv_cancel_left]
  have hGdec : G = awayMatrixFullLift p hp hinv * F.val * S := by
    change G = awayMatrixFullLift p hp hinv * Fv * S
    rw [hYdec, ← hf, ← scalar_commute_finite]
    simp only [Y, S, q', ← mul_assoc, ← map_mul]
    rw [mul_inv_cancel, map_one, one_mul]
  refine ⟨r, hinv, F, hFres, hGdec, ?_⟩
  intro k hk
  have hkt := awayMatrixFullLift_mem_principal p hp N.val (by have := N.two_le; omega)
    N.coprime k hk
  have hm := hG _ hkt
  refine ⟨fullIntegralAwayMatrixRestriction p hp ⟨_, hm.1⟩,
    fullIntegralAwayMatrixRestriction_principal_residue p hp N'.val (by have := N'.two_le; omega)
      N'.coprime ⟨_, hm⟩, ?_⟩
  change hinv⁻¹ * k.val * hinv⁻¹⁻¹ =
    Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp)
      (G⁻¹ * awayMatrixFullLift p hp k.val * G)
  have hmapG : Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) G =
      hinv * Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) S := by
    rw [hGdec, map_mul, map_mul, awayMatrixFullLift_restrict]
    rw [show Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) F.val = 1
      from hres, mul_one]
  rw [map_mul, map_mul, map_inv, hmapG, awayMatrixFullLift_restrict, inv_inv]
  have hc := scalar_commute_away p hp r (hinv⁻¹ * k.val * hinv)
  set mS := Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) S
  calc hinv⁻¹ * k.val * hinv = mS⁻¹ * (mS * (hinv⁻¹ * k.val * hinv)) := by group
    _ = mS⁻¹ * ((hinv⁻¹ * k.val * hinv) * mS) := by rw [hc]
    _ = (hinv * mS)⁻¹ * k.val * (hinv * mS) := by group

end VasiuICM.StandardModularPeriodUniformization
