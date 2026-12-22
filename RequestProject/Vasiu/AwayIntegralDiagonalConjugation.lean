import RequestProject.Vasiu.IntegralDiagonalConjugation
import RequestProject.Vasiu.AwayIntegralDiagonalResidueDivisibility
import RequestProject.Vasiu.AwayOriginalRepresentedPositiveDegreeReadback

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Actual denominator cancellation inside the ORIGINAL away-integral
matrix subgroup. A diagonal high residue is used for matrix and inverse;
there is no false claim that a positive rational diagonal normalizes all K. -/
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness IntegralMatrixReduction

 def awayIntegralMatrixOfProduct (p : ℕ) (hp : p.Prime)
    (H : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPIntegralProduct p)) :
    generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp) :=
  ⟨Matrix.GeneralLinearGroup.map (integralRingHom (hell:=hp)) H,by
    constructor
    · intro i j
      exact ⟨H i j,rfl⟩
    · intro i j
      change ((Matrix.GeneralLinearGroup.map (integralRingHom (hell:=hp)) H)⁻¹) i j ∈ _
      rw [← map_inv]
      exact ⟨(H⁻¹) i j,rfl⟩⟩

 theorem awayIntegralMatrixLift_ofProduct (p : ℕ) (hp : p.Prime)
    (H : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPIntegralProduct p)) :
    awayIntegralMatrixLift p hp (awayIntegralMatrixOfProduct p hp H)=H := by
  apply awayIntegralMatrixMap_injective p hp
  rw [awayIntegralMatrixLift_spec]
  rfl

 theorem awayIntegral_nat_mul_injective (p : ℕ) (d : ℕ) (hd : d ≠ 0) :
    Function.Injective (fun x : RationalAwayFromPIntegralProduct p => (d:RationalAwayFromPIntegralProduct p)*x) := by
  intro a b h
  funext v
  have hv := congrFun h v
  change (d : v.val.adicCompletionIntegers ℚ)*a v = (d : v.val.adicCompletionIntegers ℚ)*b v at hv
  apply Subtype.ext
  have hv' := congrArg Subtype.val hv
  change (d : v.val.adicCompletion ℚ)*(a v : v.val.adicCompletion ℚ) =
    (d : v.val.adicCompletion ℚ)*(b v : v.val.adicCompletion ℚ) at hv'
  have hd' : (d : v.val.adicCompletion ℚ) ≠ 0 := by
    intro hz
    have hz' : algebraMap ℚ (v.val.adicCompletion ℚ) (d:ℚ) =
        algebraMap ℚ (v.val.adicCompletion ℚ) 0 := by
      simpa only [map_natCast,map_zero] using! hz
    exact (Nat.cast_ne_zero.mpr hd : (d:ℚ) ≠ 0)
      ((algebraMap ℚ (v.val.adicCompletion ℚ)).injective hz')
  exact mul_left_cancel₀ hd' hv'  

 theorem exists_awayIntegral_diagonalConjugate (p : ℕ) (hp : p.Prime)
    (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (hprod : Nat.Coprime (d*m) p)
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    (u : (ZMod (d*m))ˣ)
    (hdiag : awayIntegralMatrixResidue p hp (d*m) (Nat.ne_of_gt (Nat.mul_pos hd hm)) hprod g = diagonalUnit u) :
    let D := Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
      (positiveRationalDiagonalUnit d hd)
    ∃ g' : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp),
      g'.val = D⁻¹*g.val*D ∧
      awayIntegralMatrixResidue p hp m (Nat.ne_of_gt hm) (Nat.coprime_mul_iff_left.mp hprod).2 g' =
        diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left m d) (ZMod m)).toMonoidHom u) := by
  let R := RationalAwayFromPIntegralProduct p
  let f := integralRingHom (hell:=hp)
  let H := awayIntegralMatrixLift p hp g
  obtain ⟨b,c,hb,hc⟩ := awayIntegralDiagonalResidue_lowerLeft_factor p hp (d*m)
    (Nat.ne_of_gt (Nat.mul_pos hd hm)) hprod g u hdiag d m rfl
  have hInv : H⁻¹=awayIntegralMatrixLift p hp g⁻¹ :=
    (map_inv (awayIntegralMatrixLiftHom p hp) g).symm
  have hc' : (H⁻¹) 1 0=(d:R)*((m:R)*c) := by rw [hInv]; exact hc
  let C := integralDiagonalConjugate (d:R)
    (awayIntegral_nat_mul_injective p d (Nat.ne_of_gt hd)) H ((m:R)*b) ((m:R)*c) hb hc'
  let g' := awayIntegralMatrixOfProduct p hp C
  let D := Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
    (positiveRationalDiagonalUnit d hd)
  have hD : D.val=secondDiagonalMatrix (d:RationalAwayFromPAdeleRing p hp) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D,Matrix.GeneralLinearGroup.map_apply,positiveRationalDiagonalUnit,weightedDiagonalTwo,secondDiagonalMatrix]
  have hH : H.val.map f = g.val.val := congrArg Units.val (awayIntegralMatrixLift_spec p hp g)
  have hC : C.val.map f = g'.val.val := rfl
  have hr := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M.map f)
    (integralDiagonalConjugate_relation (d:R)
      (awayIntegral_nat_mul_injective p d (Nat.ne_of_gt hd)) H ((m:R)*b) ((m:R)*c) hb hc')
  change (secondDiagonalMatrix (d:R)*C.val).map f = (H.val*secondDiagonalMatrix (d:R)).map f at hr
  rw [Matrix.map_mul,Matrix.map_mul,secondDiagonalMatrix_map,map_natCast,hH,hC] at hr
  have hunit : D*g'.val=g.val*D := by
    apply Units.ext
    change D.val*g'.val.val=g.val.val*D.val
    rw [hD]
    exact hr
  refine ⟨g',?_,?_⟩
  · calc
      g'.val = D⁻¹*(D*g'.val) := (inv_mul_cancel_left _ _).symm
      _ = D⁻¹*(g.val*D) := by rw [hunit]
      _ = D⁻¹*g.val*D := (mul_assoc _ _ _).symm
  · let ρ := rationalAwayIntegralResidue p hp m (Nat.ne_of_gt hm) (Nat.coprime_mul_iff_left.mp hprod).2
    let u₀ := Units.map (ZMod.castHom (dvd_mul_left m d) (ZMod m)).toMonoidHom u
    have hlow : Matrix.GeneralLinearGroup.map ρ H = diagonalUnit u₀ := by
      change awayIntegralMatrixResidue p hp m (Nat.ne_of_gt hm) (Nat.coprime_mul_iff_left.mp hprod).2 g = _
      rw [← awayIntegralMatrixResidue_reduce p hp m (d*m) (Nat.ne_of_gt hm)
        (Nat.ne_of_gt (Nat.mul_pos hd hm)) (Nat.coprime_mul_iff_left.mp hprod).2
        hprod (dvd_mul_left m d) g,hdiag,diagonalUnit_map]
      rfl
    have hz : ρ ((m:R)*b)=0 := by
      simp only [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
    have hres := integralDiagonalConjugate_residue ρ (d:R)
      (awayIntegral_nat_mul_injective p d (Nat.ne_of_gt hd)) H ((m:R)*b) ((m:R)*c) hb hc' u₀ hlow hz
    change Matrix.GeneralLinearGroup.map ρ (awayIntegralMatrixLift p hp g') = _
    rw [awayIntegralMatrixLift_ofProduct]
    exact hres

end VasiuICM
#print axioms VasiuICM.exists_awayIntegral_diagonalConjugate
