import RequestProject.Vasiu.FullIntegralAwayMatrixRestriction
import RequestProject.Vasiu.RationalAwayIntegralDenominator

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Lift the SAME away-positive normalization to the full integral subgroup.
The excluded prime is handled using d coprime p; no away-only integral
intersection assertion and no independent choice of target factor is used. -/
noncomputable section
namespace VasiuICM
open IsDedekindDomain StandardModularFullLevelReduction

def finiteMatrixIntegralAt (v : HeightOneSpectrum ℤ)
    (g : FiniteAdeleMatrixGL2) : Prop :=
  (∀ i j, (g i j) v ∈ v.adicCompletionIntegers ℚ) ∧
  (∀ i j, ((g⁻¹) i j) v ∈ v.adicCompletionIntegers ℚ)

theorem finiteMatrixIntegralAt_mul (v : HeightOneSpectrum ℤ)
    {g h : FiniteAdeleMatrixGL2} (hg : finiteMatrixIntegralAt v g)
    (hh : finiteMatrixIntegralAt v h) : finiteMatrixIntegralAt v (g*h) := by
  have hm (a b : FiniteAdeleMatrixGL2)
      (ha : ∀ i j, (a i j) v ∈ v.adicCompletionIntegers ℚ)
      (hb : ∀ i j, (b i j) v ∈ v.adicCompletionIntegers ℚ) :
      ∀ i j, ((a*b) i j) v ∈ v.adicCompletionIntegers ℚ := by
    intro i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change ((a i 0) v * (b 0 j) v + (a i 1) v * (b 1 j) v) ∈ _
    exact (v.adicCompletionIntegers ℚ).add_mem _ _
      ((v.adicCompletionIntegers ℚ).mul_mem _ _ (ha i 0) (hb 0 j))
      ((v.adicCompletionIntegers ℚ).mul_mem _ _ (ha i 1) (hb 1 j))
  constructor
  · exact hm g h hg.1 hh.1
  · rw [mul_inv_rev]
    exact hm h⁻¹ g⁻¹ hh.2 hg.2

theorem finiteMatrixIntegralAt_inv (v : HeightOneSpectrum ℤ)
    {g : FiniteAdeleMatrixGL2} (hg : finiteMatrixIntegralAt v g) :
    finiteMatrixIntegralAt v g⁻¹ := by
  exact ⟨hg.2,by simpa only [inv_inv] using! hg.1⟩

theorem finiteMatrixIntegralAt_of_integral (v : HeightOneSpectrum ℤ)
    (g : generalLinearTwoMatrixIntegralSubgroup) : finiteMatrixIntegralAt v g.val :=
  ⟨fun i j => (RationalFiniteAdeleIntegralSet.mem_iff _).mp (g.property.1 i j) v,
   fun i j => (RationalFiniteAdeleIntegralSet.mem_iff _).mp (g.property.2 i j) v⟩

theorem finiteMatrixIntegralAt_integer (v : HeightOneSpectrum ℤ)
    (z : IntegralMatrixGL2) :
    finiteMatrixIntegralAt v (rationalMatrixToFiniteAdeles (integralMatrixToRationals z)) := by
  have hi (a : ℤ) : algebraMap ℚ (v.adicCompletion ℚ) (a : ℚ) ∈
      v.adicCompletionIntegers ℚ := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion]
    exact HeightOneSpectrum.coe_mem_adicCompletionIntegers (K:=ℚ) v a
  constructor
  · intro i j
    exact hi (z i j)
  · intro i j
    rw [← map_inv, ← map_inv]
    exact hi ((z⁻¹) i j)

theorem finiteMatrixIntegralAt_positiveDiagonal (p d : ℕ) (hp : p.Prime)
    (hd : 0 < d) (hdp : Nat.Coprime d p) (v : HeightOneSpectrum ℤ)
    (hv : v.asIdeal = Ideal.span {(p : ℤ)}) :
    finiteMatrixIntegralAt v (rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd)) := by
  have hinv : algebraMap ℚ (v.adicCompletion ℚ) ((d : ℚ)⁻¹) ∈
      v.adicCompletionIntegers ℚ := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.algebraMap_adicCompletion]
    simp only [Function.comp_apply, Algebra.algebraMap_self_apply]
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    apply Rat.valuation_le_one_iff_den.mpr
    rw [hv,Ideal.mem_span_singleton]
    have hden : ((d : ℚ)⁻¹).den = d := Rat.inv_natCast_den_of_pos hd
    rw [hden]
    intro hdiv
    have hpd : p ∣ d := by exact_mod_cast hdiv
    exact hp.ne_one (Nat.dvd_one.mp (by simpa [hdp.gcd_eq_one] using!
      (Nat.dvd_gcd hpd (dvd_refl p))))
  have hn : algebraMap ℚ (v.adicCompletion ℚ) (d : ℚ) ∈
      v.adicCompletionIntegers ℚ := by
    have he := HeightOneSpectrum.coe_mem_adicCompletionIntegers (K:=ℚ) v (d : ℤ)
    simpa only [map_natCast, Int.cast_natCast] using! he
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · change algebraMap ℚ (v.adicCompletion ℚ) 1 ∈ _
      simpa only [map_one] using! (v.adicCompletionIntegers ℚ).one_mem
    · change algebraMap ℚ (v.adicCompletion ℚ) 0 ∈ _
      simpa only [map_zero] using! (v.adicCompletionIntegers ℚ).zero_mem
    · change algebraMap ℚ (v.adicCompletion ℚ) 0 ∈ _
      simpa only [map_zero] using! (v.adicCompletionIntegers ℚ).zero_mem
    · exact hn
  · intro i j
    rw [← map_inv]
    fin_cases i <;> fin_cases j
    · change algebraMap ℚ (v.adicCompletion ℚ) 1 ∈ _
      simpa only [map_one] using! (v.adicCompletionIntegers ℚ).one_mem
    · change algebraMap ℚ (v.adicCompletion ℚ) 0 ∈ _
      simpa only [map_zero] using! (v.adicCompletionIntegers ℚ).zero_mem
    · change algebraMap ℚ (v.adicCompletion ℚ) 0 ∈ _
      simpa only [map_zero] using! (v.adicCompletionIntegers ℚ).zero_mem
    · exact hinv

/-- The exact away factor is retained, while full integrality is proved locally. -/
theorem exists_fullPositiveNormalizationLift (p : ℕ) (hp : p.Prime)
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p)
    (z : IntegralMatrixGL2) (k : generalLinearTwoMatrixIntegralSubgroup)
    (l : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    (h : (fullIntegralAwayMatrixRestriction p hp k).val *
        Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
          (positiveRationalDiagonalUnit d hd) =
      (awayIntegralIntegerMatrix p hp z).val *
        Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
          (positiveRationalDiagonalUnit d hd) * l.val) :
    ∃ lfull : generalLinearTwoMatrixIntegralSubgroup,
      fullIntegralAwayMatrixRestriction p hp lfull = l ∧
      k.val * rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd) =
        rationalMatrixToFiniteAdeles (integralMatrixToRationals z) *
          rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd) * lfull.val := by
  let D := rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd)
  let Z := rationalMatrixToFiniteAdeles (integralMatrixToRationals z)
  let c := D⁻¹ * Z⁻¹ * k.val * D
  let R : FiniteAdeleMatrixGL2 →* Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp) :=
    Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp)
  have hD : R D = Matrix.GeneralLinearGroup.map
      (algebraMap ℚ (RationalAwayFromPAdeleRing p hp)) (positiveRationalDiagonalUnit d hd) := rfl
  have hZ : R Z = (awayIntegralIntegerMatrix p hp z).val := by
    rw [awayIntegralIntegerMatrix_val]
    apply Units.ext
    apply Matrix.ext
    intro i j
    change rationalFiniteAdeleAwayRestriction p hp
      (algebraMap ℚ RationalFiniteAdeleRing (z i j : ℚ)) = (z i j : RationalAwayFromPAdeleRing p hp)
    simp only [map_intCast]
  have hc : R c = l.val := by
    have he : (R Z * R D) * l.val = R k.val * R D := by
      simpa only [hD,hZ] using! h.symm
    dsimp only [c]
    rw [map_mul,map_mul,map_mul,map_inv,map_inv]
    calc
      (R D)⁻¹ * (R Z)⁻¹ * R k.val * R D =
          (R Z * R D)⁻¹ * (R k.val * R D) := by group
      _ = l.val := by rw [←he]; group
  have hcint : generalLinearTwoMatrixIntegral c := by
    have hall : ∀ v : HeightOneSpectrum ℤ, finiteMatrixIntegralAt v c := by
      intro v
      by_cases hv : v.asIdeal = Ideal.span {(p : ℤ)}
      · have hdi := finiteMatrixIntegralAt_positiveDiagonal p d hp hd hdp v hv
        have hzi := finiteMatrixIntegralAt_integer v z
        exact finiteMatrixIntegralAt_mul v
          (finiteMatrixIntegralAt_mul v
            (finiteMatrixIntegralAt_mul v (finiteMatrixIntegralAt_inv v hdi)
              (finiteMatrixIntegralAt_inv v hzi))
            (finiteMatrixIntegralAt_of_integral v k)) hdi
      · let w : RationalAwayFromPPlaces p := ⟨v,hv⟩
        constructor
        · intro i j
          have he := (RationalAwayFromPIntegralSet.mem_iff _).mp (l.property.1 i j) w
          rw [←hc] at he
          exact he
        · intro i j
          have he := (RationalAwayFromPIntegralSet.mem_iff _).mp (l.property.2 i j) w
          rw [←hc,←map_inv] at he
          exact he
    exact ⟨fun i j => (RationalFiniteAdeleIntegralSet.mem_iff _).mpr (fun v => (hall v).1 i j),
      fun i j => (RationalFiniteAdeleIntegralSet.mem_iff _).mpr (fun v => (hall v).2 i j)⟩
  refine ⟨⟨c,hcint⟩,?_,?_⟩
  · apply Subtype.ext
    exact hc
  · change k.val*D=Z*D*c
    dsimp only [c]
    group

end VasiuICM
#print axioms VasiuICM.exists_fullPositiveNormalizationLift
