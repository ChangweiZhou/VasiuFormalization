import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit
import RequestProject.Vasiu.UniversalPrescribedBasisClassifier
import RequestProject.Vasiu.UniversalPrescribedThreePowerPointsExt
import RequestProject.Vasiu.UniversalPrescribedThreePowerTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual basis-classifier maps from original 3-power stages. Not cofinality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def originalThreePowerIndex (r : ℕ) : ThreeDivisibleUnitDrinfeldLevel R :=
  ⟨⟨3^(r+1),
    le_trans (by decide : 2 ≤ 3)
      (Nat.le_of_dvd (pow_pos (by decide) _) (dvd_pow_self 3 (by omega))),
    by simpa only [Nat.cast_pow,Nat.cast_ofNat] using! (coordinateThree_isUnit R).pow (r+1)⟩,
    dvd_pow_self 3 (by omega)⟩

theorem originalThreePowerIndex_succ (r : ℕ) :
    originalThreePowerIndex R r ≤ originalThreePowerIndex R (r+1) := by
  change 3^(r+1) ∣ 3^((r+1)+1)
  rw [pow_succ]
  exact ⟨3, rfl⟩

theorem originalThreePowerIndex_div_three (r : ℕ) :
    (originalThreePowerIndex R r).val.val / 3 = 3^r := by
  change 3^(r+1)/3=3^r
  rw [pow_succ,Nat.mul_div_left _ (by decide)]

theorem originalThreePowerIndex_succ_div (r : ℕ) :
    (originalThreePowerIndex R (r+1)).val.val /
      (originalThreePowerIndex R r).val.val = 3 := by
  change 3^((r+1)+1)/3^(r+1)=3
  rw [pow_succ,Nat.mul_div_right _ (pow_pos (by decide) _)]

abbrev originalThreePowerStage (r : ℕ) :=
  originalPrescribedDrinfeldAlgebra R (originalThreePowerIndex R r).val
    (originalThreePowerIndex R r).property

theorem exists_originalToThreePowerStage (r : ℕ) :
    ∃ l : Spec (.of (originalThreePowerStage R r).carrier) ⟶
      Spec (.of (prescribedThreePowerAlgebra R r).carrier),
      l ≫ (prescribedThreePowerAlgebra R r).baseMap = (originalThreePowerStage R r).baseMap ∧
      l ≫ (prescribedThreePowerAlgebra R r).first.val = (originalThreePowerStage R r).first.val ∧
      l ≫ (prescribedThreePowerAlgebra R r).second.val = (originalThreePowerStage R r).second.val := by
  let D := originalThreePowerStage R r
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier))
  have ht : (𝟙 (Spec (.of D.carrier))) ≫ D.baseMap = t := by
    simpa only [Category.id_comp] using! D.baseMap_eq_spec
  let P := schemeHomOverComp (𝟙 _) ht D.first
  let Q := schemeHomOverComp (𝟙 _) ht D.second
  have hb : G.IsDrinfeldBasisOver (3^(r+1)) t P Q :=
    D.basis.test_natural G D.baseMap t (𝟙 _) ht _ D.first D.second
  have hP : (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) P).val =
      t ≫ (universalIntrinsicFirst R).val := by
    rw [G.native_nsmul_val]
    change (𝟙 _ ≫ D.first.val) ≫ G.mulByN (3^r) = _
    rw [Category.id_comp,← G.native_nsmul_val,
      ← originalThreePowerIndex_div_three R r,D.first_lower,D.baseMap_eq_spec]
  have hQ : (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) Q).val =
      t ≫ (universalIntrinsicSecond R).val := by
    rw [G.native_nsmul_val]
    change (𝟙 _ ≫ D.second.val) ≫ G.mulByN (3^r) = _
    rw [Category.id_comp,← G.native_nsmul_val,
      ← originalThreePowerIndex_div_three R r,D.second_lower,D.baseMap_eq_spec]
  obtain ⟨l,hl,hfirst,hsecond⟩ := exists_prescribedThreePower_point_of_basis
    R D.carrier r P Q hb hP hQ
  refine ⟨l,hl.trans D.baseMap_eq_spec.symm,?_,?_⟩
  · change l ≫ _ = 𝟙 _ ≫ D.first.val at hfirst
    simpa only [Category.id_comp] using! hfirst
  · change l ≫ _ = 𝟙 _ ≫ D.second.val at hsecond
    simpa only [Category.id_comp] using! hsecond

def originalToThreePowerStage (r : ℕ) :
    Spec (.of (originalThreePowerStage R r).carrier) ⟶
      Spec (.of (prescribedThreePowerAlgebra R r).carrier) :=
  Classical.choose (exists_originalToThreePowerStage R r)

@[reassoc] theorem originalToThreePowerStage_over (r : ℕ) :
    originalToThreePowerStage R r ≫ (prescribedThreePowerAlgebra R r).baseMap =
      (originalThreePowerStage R r).baseMap :=
  (Classical.choose_spec (exists_originalToThreePowerStage R r)).1
@[reassoc] theorem originalToThreePowerStage_first (r : ℕ) :
    originalToThreePowerStage R r ≫ (prescribedThreePowerAlgebra R r).first.val =
      (originalThreePowerStage R r).first.val :=
  (Classical.choose_spec (exists_originalToThreePowerStage R r)).2.1
@[reassoc] theorem originalToThreePowerStage_second (r : ℕ) :
    originalToThreePowerStage R r ≫ (prescribedThreePowerAlgebra R r).second.val =
      (originalThreePowerStage R r).second.val :=
  (Classical.choose_spec (exists_originalToThreePowerStage R r)).2.2

theorem originalToThreePowerStage_transition (r : ℕ) :
    originalPrescribedDrinfeldTransitionMap R
      (show (originalThreePowerIndex R r).val ≤ (originalThreePowerIndex R (r+1)).val from
        originalThreePowerIndex_succ R r)
      (originalThreePowerIndex R r).property
      (originalThreePowerStage R r) (originalThreePowerStage R (r+1)) ≫
        originalToThreePowerStage R r =
      originalToThreePowerStage R (r+1) ≫ prescribedThreePowerTransitionMap R r := by
  apply (prescribedThreePowerAlgebra R r).points_ext
  · rw [Category.assoc,originalToThreePowerStage_over,
      originalPrescribedDrinfeldTransitionMap_over]
    exact (originalThreePowerStage R (r+1)).baseMap_eq_spec
  · rw [Category.assoc,prescribedThreePowerTransitionMap_over,originalToThreePowerStage_over]
    exact (originalThreePowerStage R (r+1)).baseMap_eq_spec
  · rw [Category.assoc,originalToThreePowerStage_first,
      originalPrescribedDrinfeldTransitionMap_first,originalThreePowerIndex_succ_div,
      Category.assoc,prescribedThreePowerTransitionMap_first]
    rw [(universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val,
      (universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val,
      ← Category.assoc,originalToThreePowerStage_first]
  · rw [Category.assoc,originalToThreePowerStage_second,
      originalPrescribedDrinfeldTransitionMap_second,originalThreePowerIndex_succ_div,
      Category.assoc,prescribedThreePowerTransitionMap_second]
    rw [(universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val,
      (universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val,
      ← Category.assoc,originalToThreePowerStage_second]
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_originalToThreePowerStage
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalToThreePowerStage_transition
