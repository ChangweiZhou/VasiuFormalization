import RequestProject.Crystalline.AbelianSchemeCore

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Four actual group-word readbacks, before any group law is imposed on
coefficient-stage operations. All product comparisons use the canonical
pullback map with BOTH original-to-stage legs. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
  {Y : Scheme.{u}} (p : Y ⟶ T) (b : S ⟶ T) (q : A.carrier ⟶ Y)
  (hq : q ≫ p = A.hom ≫ b)
  (oneE : T ⟶ Y) (invE : Y ⟶ Y) (mulE : pullback p p ⟶ Y)
  (h1 : oneE ≫ p = 𝟙 T) (hi : invE ≫ p = p)
  (hone : b ≫ oneE = A.one ≫ q) (hinv : q ≫ invE = A.inv ≫ q)


variable (hmul : (pullback.map A.hom A.hom p p q q b hq.symm hq.symm) ≫ mulE = A.mul ≫ q)

include hq hone hmul in
theorem originalToStage_leftUnit_word :
    q ≫ oneSectionLift p oneE h1 ≫ mulE = q := by
  have hh : q ≫ oneSectionLift p oneE h1 =
      oneSectionLift A.hom A.one A.one_hom ≫ (pullback.map A.hom A.hom p p q q b hq.symm hq.symm) := by
    apply pullback.hom_ext
    · simp only [oneSectionLift,pullback.map,pullback.lift_fst,
        pullback.lift_fst_assoc,Category.assoc]
      rw [← Category.assoc q,hq,Category.assoc,hone]
    · simp only [oneSectionLift,pullback.map,pullback.lift_snd,
        pullback.lift_snd_assoc,Category.assoc,Category.comp_id,Category.id_comp]
  rw [← Category.assoc,hh,Category.assoc,hmul,← Category.assoc,A.one_mul,Category.id_comp]

include hq hone hmul in
theorem originalToStage_rightUnit_word :
    q ≫ sectionOneLift p oneE h1 ≫ mulE = q := by
  have hh : q ≫ sectionOneLift p oneE h1 =
      sectionOneLift A.hom A.one A.one_hom ≫ (pullback.map A.hom A.hom p p q q b hq.symm hq.symm) := by
    apply pullback.hom_ext
    · simp only [sectionOneLift,pullback.map,pullback.lift_fst,
        pullback.lift_fst_assoc,Category.assoc,Category.comp_id,Category.id_comp]
    · simp only [sectionOneLift,pullback.map,pullback.lift_snd,
        pullback.lift_snd_assoc,Category.assoc]
      rw [← Category.assoc q,hq,Category.assoc,hone]
  rw [← Category.assoc,hh,Category.assoc,hmul,← Category.assoc,A.mul_one,Category.id_comp]

include hq hone hinv hmul in
theorem originalToStage_leftInverse_word :
    q ≫ invLeftLift p invE hi ≫ mulE = q ≫ p ≫ oneE := by
  have hh : q ≫ invLeftLift p invE hi =
      invLeftLift A.hom A.inv A.inv_hom ≫ (pullback.map A.hom A.hom p p q q b hq.symm hq.symm) := by
    apply pullback.hom_ext
    · simp only [invLeftLift,pullback.map,pullback.lift_fst,
        pullback.lift_fst_assoc,Category.assoc]
      exact hinv
    · simp only [invLeftLift,pullback.map,pullback.lift_snd,
        pullback.lift_snd_assoc,Category.assoc,Category.comp_id,Category.id_comp]
  rw [← Category.assoc,hh,Category.assoc,hmul,← Category.assoc,A.inv_mul_cancel]
  calc
    (A.hom ≫ A.one) ≫ q = A.hom ≫ b ≫ oneE := by
      rw [Category.assoc,← hone]
    _ = q ≫ p ≫ oneE := by rw [← Category.assoc q,hq,Category.assoc]

include hq hone hinv hmul in
theorem originalToStage_rightInverse_word :
    q ≫ invRightLift p invE hi ≫ mulE = q ≫ p ≫ oneE := by
  have hh : q ≫ invRightLift p invE hi =
      invRightLift A.hom A.inv A.inv_hom ≫ (pullback.map A.hom A.hom p p q q b hq.symm hq.symm) := by
    apply pullback.hom_ext
    · simp only [invRightLift,pullback.map,pullback.lift_fst,
        pullback.lift_fst_assoc,Category.assoc,Category.comp_id,Category.id_comp]
    · simp only [invRightLift,pullback.map,pullback.lift_snd,
        pullback.lift_snd_assoc,Category.assoc]
      exact hinv
  rw [← Category.assoc,hh,Category.assoc,hmul,← Category.assoc,A.mul_inv_cancel]
  calc
    (A.hom ≫ A.one) ≫ q = A.hom ≫ b ≫ oneE := by
      rw [Category.assoc,← hone]
    _ = q ≫ p ≫ oneE := by rw [← Category.assoc q,hq,Category.assoc]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalToStage_leftUnit_word
#print axioms VasiuICM.AbelianSchemeCore.originalToStage_rightUnit_word
#print axioms VasiuICM.AbelianSchemeCore.originalToStage_leftInverse_word
#print axioms VasiuICM.AbelianSchemeCore.originalToStage_rightInverse_word
