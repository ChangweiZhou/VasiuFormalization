import RequestProject.Vasiu.FullPositiveNormalizationLift

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Literal full finite-adelic GL2 embedding with identity at the omitted
place. This is a GROUP map, not a zero-extension unital ring map. -/
noncomputable section
namespace VasiuICM
open IsDedekindDomain StandardModularFullLevelReduction

private def awayFullIntegralFill (p : ℕ) (hp : p.Prime)
    (x : RationalAwayFromPAdeleRing p hp) (b : ℤ) : RationalFiniteAdeleRing := by
  classical
  refine ⟨(fun v => if hv : v.asIdeal = Ideal.span {(p:ℤ)} then
    (b : v.adicCompletion ℚ) else x ⟨v,hv⟩),?_⟩
  apply Filter.eventually_cofinite.mpr
  have hx := Filter.eventually_cofinite.mp x.property
  apply (hx.image (fun v : RationalAwayFromPPlaces p => v.val)).subset
  intro v hv
  change (if he : v.asIdeal = Ideal.span {(p:ℤ)} then
    (b : v.adicCompletion ℚ) else x ⟨v,he⟩) ∉ v.adicCompletionIntegers ℚ at hv
  by_cases he : v.asIdeal = Ideal.span {(p:ℤ)}
  · simp only [dif_pos he] at hv
    exact False.elim (hv (intCast_mem (v.adicCompletionIntegers ℚ) b))
  · refine ⟨⟨v,he⟩,?_,rfl⟩
    change x ⟨v,he⟩ ∉ v.adicCompletionIntegers ℚ
    simpa only [dif_neg he] using! hv

private theorem awayFullIntegralFill_at_away (p : ℕ) (hp : p.Prime)
    (x : RationalAwayFromPAdeleRing p hp) (b : ℤ) (v : RationalAwayFromPPlaces p) :
    awayFullIntegralFill p hp x b v.val = x v := by
  classical
  change (if hv : v.val.asIdeal = Ideal.span {(p:ℤ)} then
    (b : v.val.adicCompletion ℚ) else x ⟨v.val,hv⟩) = x v
  rw [dif_neg v.property]

private theorem awayFullIntegralFill_at_p (p : ℕ) (hp : p.Prime)
    (x : RationalAwayFromPAdeleRing p hp) (b : ℤ) (v : HeightOneSpectrum ℤ)
    (hv : v.asIdeal = Ideal.span {(p:ℤ)}) :
    awayFullIntegralFill p hp x b v = (b : v.adicCompletion ℚ) := by
  classical
  change (if he : v.asIdeal = Ideal.span {(p:ℤ)} then
    (b : v.adicCompletion ℚ) else x ⟨v,he⟩) = (b : v.adicCompletion ℚ)
  rw [dif_pos hv]

private def awayFullMatrix (p : ℕ) (hp : p.Prime)
    (g : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp)) :
    Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing :=
  fun i j => awayFullIntegralFill p hp (g i j) (if i=j then 1 else 0)

private theorem awayFullMatrix_mul (p : ℕ) (hp : p.Prime)
    (g h : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp)) :
    awayFullMatrix p hp (g*h) = awayFullMatrix p hp g * awayFullMatrix p hp h := by
  classical
  apply Matrix.ext
  intro i j
  apply DFunLike.ext
  intro v
  by_cases hv : v.asIdeal = Ideal.span {(p:ℤ)}
  · rw [Matrix.mul_apply,Fin.sum_univ_two]
    change awayFullIntegralFill p hp ((g*h) i j) _ v =
      awayFullIntegralFill p hp (g i 0) _ v * awayFullIntegralFill p hp (h 0 j) _ v +
      awayFullIntegralFill p hp (g i 1) _ v * awayFullIntegralFill p hp (h 1 j) _ v
    simp only [awayFullIntegralFill_at_p p hp _ _ v hv]
    fin_cases i <;> fin_cases j <;> norm_num
  · let w : RationalAwayFromPPlaces p := ⟨v,hv⟩
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change awayFullIntegralFill p hp ((g*h) i j) _ w.val =
      awayFullIntegralFill p hp (g i 0) _ w.val * awayFullIntegralFill p hp (h 0 j) _ w.val +
      awayFullIntegralFill p hp (g i 1) _ w.val * awayFullIntegralFill p hp (h 1 j) _ w.val
    simp only [awayFullIntegralFill_at_away]
    rw [Matrix.GeneralLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    rfl

private theorem awayFullMatrix_one (p : ℕ) (hp : p.Prime) :
    awayFullMatrix p hp 1 = 1 := by
  classical
  apply Matrix.ext
  intro i j
  apply DFunLike.ext
  intro v
  by_cases hv : v.asIdeal = Ideal.span {(p:ℤ)}
  · change awayFullIntegralFill p hp _ _ v = _
    rw [awayFullIntegralFill_at_p p hp _ _ v hv]
    change ((if i=j then 1 else 0 : ℤ) : v.adicCompletion ℚ) =
      (if i=j then (1 : RationalFiniteAdeleRing) else 0) v
    by_cases hij : i=j <;> simp only [hij,ite_true,ite_false,Int.cast_one,Int.cast_zero] <;> rfl
  · let w : RationalAwayFromPPlaces p := ⟨v,hv⟩
    change awayFullIntegralFill p hp _ _ w.val = _
    rw [awayFullIntegralFill_at_away]
    change (if i=j then (1 : RationalAwayFromPAdeleRing p hp) else 0) w =
      (if i=j then (1 : RationalFiniteAdeleRing) else 0) v
    by_cases hij : i=j <;> simp only [hij,ite_true,ite_false] <;> rfl

def awayMatrixFullLift (p : ℕ) (hp : p.Prime) :
    Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp) →*
      FiniteAdeleMatrixGL2 where
  toFun g :=
    { val := awayFullMatrix p hp g
      inv := awayFullMatrix p hp g⁻¹
      val_inv := by rw [←awayFullMatrix_mul,mul_inv_cancel,awayFullMatrix_one]
      inv_val := by rw [←awayFullMatrix_mul,inv_mul_cancel,awayFullMatrix_one] }
  map_one' := by apply Units.ext; exact awayFullMatrix_one p hp
  map_mul' g h := by apply Units.ext; exact awayFullMatrix_mul p hp g h

theorem awayMatrixFullLift_restrict (p : ℕ) (hp : p.Prime)
    (g : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp)) :
    Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp)
      (awayMatrixFullLift p hp g) = g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply DFunLike.ext
  intro v
  exact awayFullIntegralFill_at_away p hp (g i j) _ v

theorem awayMatrixFullLift_at_p (p : ℕ) (hp : p.Prime)
    (g : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp))
    (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(p:ℤ)}) (i j : Fin 2) :
    ((awayMatrixFullLift p hp g) i j) v = if i=j then 1 else 0 := by
  classical
  change awayFullIntegralFill p hp (g i j) _ v = _
  rw [awayFullIntegralFill_at_p p hp _ _ v hv]
  by_cases hij : i=j <;> simp [hij]

theorem awayMatrixFullLift_integralAt_p (p : ℕ) (hp : p.Prime)
    (g : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp))
    (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(p:ℤ)}) :
    finiteMatrixIntegralAt v (awayMatrixFullLift p hp g) := by
  constructor
  · intro i j
    rw [awayMatrixFullLift_at_p p hp g v hv]
    split_ifs <;> first | exact (v.adicCompletionIntegers ℚ).one_mem |
      exact (v.adicCompletionIntegers ℚ).zero_mem
  · rw [←map_inv]
    intro i j
    rw [awayMatrixFullLift_at_p p hp g⁻¹ v hv]
    split_ifs <;> first | exact (v.adicCompletionIntegers ℚ).one_mem |
      exact (v.adicCompletionIntegers ℚ).zero_mem

def awayIntegralMatrixFullLift (p : ℕ) (hp : p.Prime) :
    generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp) →*
      generalLinearTwoMatrixIntegralSubgroup where
  toFun g := ⟨awayMatrixFullLift p hp g.val, by
    have hall : ∀v : HeightOneSpectrum ℤ,
        finiteMatrixIntegralAt v (awayMatrixFullLift p hp g.val) := by
      intro v
      by_cases hv : v.asIdeal = Ideal.span {(p:ℤ)}
      · exact awayMatrixFullLift_integralAt_p p hp g.val v hv
      · let w : RationalAwayFromPPlaces p := ⟨v,hv⟩
        constructor
        · intro i j
          change awayFullIntegralFill p hp (g.val i j) _ w.val ∈ _
          rw [awayFullIntegralFill_at_away]
          exact (RationalAwayFromPIntegralSet.mem_iff _).mp (g.property.1 i j) w
        · rw [←map_inv]
          intro i j
          change awayFullIntegralFill p hp ((g.val⁻¹) i j) _ w.val ∈ _
          rw [awayFullIntegralFill_at_away]
          exact (RationalAwayFromPIntegralSet.mem_iff _).mp (g.property.2 i j) w
    exact ⟨fun i j => (RationalFiniteAdeleIntegralSet.mem_iff _).mpr (fun v => (hall v).1 i j),
      fun i j => (RationalFiniteAdeleIntegralSet.mem_iff _).mpr (fun v => (hall v).2 i j)⟩⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by apply Subtype.ext; exact map_mul _ _ _

theorem awayIntegralMatrixFullLift_restrict (p : ℕ) (hp : p.Prime)
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    fullIntegralAwayMatrixRestriction p hp (awayIntegralMatrixFullLift p hp g) = g := by
  apply Subtype.ext
  exact awayMatrixFullLift_restrict p hp g.val

end VasiuICM
#print axioms VasiuICM.awayMatrixFullLift
#print axioms VasiuICM.awayMatrixFullLift_restrict
#print axioms VasiuICM.awayMatrixFullLift_at_p
#print axioms VasiuICM.awayIntegralMatrixFullLift
#print axioms VasiuICM.awayIntegralMatrixFullLift_restrict
