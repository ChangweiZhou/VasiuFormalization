import RequestProject.Vasiu.IntrinsicHigherBasisShortNodalDescent

/-! Finite iteration on the actual integral short minimal equations and their
produced lower intrinsic bases. Each root of the original discriminant value
is the value of an actual integral model; no abstract step or coherent tower
is supplied as a hypothesis. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian WeierstrassCurve
namespace VasiuICM.WeierstrassCubic
open IsDedekindDomain.HeightOneSpectrum
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

 theorem intrinsicFiniteThreePower_exists_nodal_model_root
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (n : ℕ) :
    ∀ (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
      [IsMinimal R (W.baseChange K)],
    ¬ IsUnit W.Δ →
    ∀ (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom),
    (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver (3^n) (𝟙 _) P Q →
    ∃ V : WeierstrassCurve R,
      V.IsShortNF ∧ IsMinimal R (V.baseChange K) ∧ ¬ IsUnit V.Δ ∧
      (V.baseChange K).IsElliptic ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K W.Δ) =
        (valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (algebraMap R K V.Δ))^(3^n) := by
  induction n with
  | zero =>
    intro W hshort hell hmin hΔ P Q hb
    exact ⟨W, hshort, hmin, hΔ, hell, by simp⟩
  | succ n ih =>
    intro W hshort hell hmin hΔ P Q hb
    have hb' : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver
        (3*3^n) (𝟙 _) P Q := by
      simpa only [pow_succ, Nat.mul_comm] using! hb
    obtain ⟨V,hs,hm,hnon,hstep,hVE,P',Q',hPQ⟩ :=
      intrinsicHigherBasis_exists_short_nodal_descent W h2 h3 hΔ n P Q hb'
    letI : V.IsShortNF := hs
    letI : IsMinimal R (V.baseChange K) := hm
    letI : (V.baseChange K).IsElliptic := hVE
    obtain ⟨U,hUs,hUm,hUn,hUe,hroot⟩ := ih V hnon P' Q' hPQ
    refine ⟨U,hUs,hUm,hUn,hUe,?_⟩
    calc
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K W.Δ) =
          (valuation K (IsDiscreteValuationRing.maximalIdeal R)
            (algebraMap R K U.Δ) ^ (3^n)) ^ 3 :=
        hstep.trans (congrArg (fun x : WithZero (Multiplicative ℤ) => x^3) hroot)
      _ = (valuation K (IsDiscreteValuationRing.maximalIdeal R)
            (algebraMap R K U.Δ))^(3^(n+1)) := by
        rw [← pow_mul, pow_succ]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicFiniteThreePower_exists_nodal_model_root
