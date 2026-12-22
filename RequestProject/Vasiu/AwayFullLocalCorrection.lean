import RequestProject.Vasiu.AwayMatrixFullLift

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Full versus literal-away matrices differ by an ACTUAL integral
restriction-kernel factor whenever the omitted component is integral.
In particular this applies to positive degree coprime to p. -/
noncomputable section
namespace VasiuICM
open IsDedekindDomain StandardModularFullLevelReduction

theorem exists_awayFullLocalCorrection (p : ℕ) (hp : p.Prime)
    (g : FiniteAdeleMatrixGL2)
    (hg : ∀ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(p:ℤ)} →
      finiteMatrixIntegralAt v g) :
    ∃ u : generalLinearTwoMatrixIntegralSubgroup,
      fullIntegralAwayMatrixRestriction p hp u = 1 ∧
      awayMatrixFullLift p hp
        (Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) g) =
        g*u.val := by
  let R : FiniteAdeleMatrixGL2 →*
      Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp) :=
    Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp)
  let c := g⁻¹ * awayMatrixFullLift p hp (R g)
  have hc : R c = 1 := by
    dsimp only [c]
    rw [map_mul,map_inv]
    change (R g)⁻¹ *
      Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp)
        (awayMatrixFullLift p hp (R g)) = 1
    rw [awayMatrixFullLift_restrict,inv_mul_cancel]
  have hint : generalLinearTwoMatrixIntegral c := by
    have hall : ∀v : HeightOneSpectrum ℤ, finiteMatrixIntegralAt v c := by
      intro v
      by_cases hv : v.asIdeal = Ideal.span {(p:ℤ)}
      · exact finiteMatrixIntegralAt_mul v (finiteMatrixIntegralAt_inv v (hg v hv))
          (awayMatrixFullLift_integralAt_p p hp (R g) v hv)
      · let w : RationalAwayFromPPlaces p := ⟨v,hv⟩
        have hentry (a : FiniteAdeleMatrixGL2) (ha : R a = 1) (i j : Fin 2) :
            (a i j) v ∈ v.adicCompletionIntegers ℚ := by
          have he := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2)
            (RationalAwayFromPAdeleRing p hp) => (A i j) w) ha
          change (a i j) v = (if i=j then (1 : RationalAwayFromPAdeleRing p hp) else 0) w at he
          rw [he]
          by_cases hij : i=j
          · rw [if_pos hij]
            exact (v.adicCompletionIntegers ℚ).one_mem
          · rw [if_neg hij]
            exact (v.adicCompletionIntegers ℚ).zero_mem
        exact ⟨hentry c hc, hentry c⁻¹ (by rw [map_inv,hc,inv_one])⟩
    exact ⟨fun i j => (RationalFiniteAdeleIntegralSet.mem_iff _).mpr (fun v => (hall v).1 i j),
      fun i j => (RationalFiniteAdeleIntegralSet.mem_iff _).mpr (fun v => (hall v).2 i j)⟩
  refine ⟨⟨c,hint⟩,?_,?_⟩
  · apply Subtype.ext
    exact hc
  · change awayMatrixFullLift p hp (R g) = g*c
    dsimp only [c]
    group

theorem exists_awayFullPositiveCorrection (p : ℕ) (hp : p.Prime)
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    ∃ u : generalLinearTwoMatrixIntegralSubgroup,
      fullIntegralAwayMatrixRestriction p hp u = 1 ∧
      awayMatrixFullLift p hp
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
          (positiveRationalDiagonalUnit d hd)) =
        rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd)*u.val := by
  exact exists_awayFullLocalCorrection p hp
    (rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd))
    (fun v hv => finiteMatrixIntegralAt_positiveDiagonal p d hp hd hdp v hv)

end VasiuICM
#print axioms VasiuICM.exists_awayFullLocalCorrection
#print axioms VasiuICM.exists_awayFullPositiveCorrection
