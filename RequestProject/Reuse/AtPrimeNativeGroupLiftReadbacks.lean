import RequestProject.Reuse.AtPrimeNativeGroupMultiplication
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable (G : GroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable (hx : IsSMulRegular (Localization.AtPrime q) x)
variable (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
set_option quotPrecheck false in
local notation "s" => nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)
local notation "u" => atPrimeNativeGroupOne R q x y G hx hy
local notation "v" => atPrimeNativeGroupInv R q x y G
local notation "qP" => atPrimeNativeProductToGlobal R q x y G.hom
@[reassoc] theorem atPrimeNativeGroup_oneLift_restriction :
    G.carrier.toSpecΓ ≫ oneSectionLift s u (atPrimeNativeGroupOne_over R q x y G hx hy) =
      oneSectionLift G.hom G.one G.one_hom ≫ qP := by
  apply pullback.hom_ext
  · simp only [oneSectionLift, atPrimeNativeProductToGlobal, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [← Category.assoc, nativeGlobalToSpec_over, Category.assoc,
      atPrimeNativeGroupOne_restriction]
  · simp only [oneSectionLift, atPrimeNativeProductToGlobal, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, Category.id_comp]
@[reassoc] theorem atPrimeNativeGroup_liftOne_restriction :
    G.carrier.toSpecΓ ≫ sectionOneLift s u (atPrimeNativeGroupOne_over R q x y G hx hy) =
      sectionOneLift G.hom G.one G.one_hom ≫ qP := by
  apply pullback.hom_ext
  · simp only [sectionOneLift, atPrimeNativeProductToGlobal, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
  · simp only [sectionOneLift, atPrimeNativeProductToGlobal, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [← Category.assoc, nativeGlobalToSpec_over, Category.assoc,
      atPrimeNativeGroupOne_restriction]
@[reassoc] theorem atPrimeNativeGroup_invLift_restriction :
    G.carrier.toSpecΓ ≫ invLeftLift s v (atPrimeNativeGroupInv_over R q x y G) =
      invLeftLift G.hom G.inv G.inv_hom ≫ qP := by
  apply pullback.hom_ext
  · simp only [invLeftLift, atPrimeNativeProductToGlobal, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, atPrimeNativeGroupInv_restriction]
  · simp only [invLeftLift, atPrimeNativeProductToGlobal, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, Category.id_comp]
@[reassoc] theorem atPrimeNativeGroup_liftInv_restriction :
    G.carrier.toSpecΓ ≫ invRightLift s v (atPrimeNativeGroupInv_over R q x y G) =
      invRightLift G.hom G.inv G.inv_hom ≫ qP := by
  apply pullback.hom_ext
  · simp only [invRightLift, atPrimeNativeProductToGlobal, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
  · simp only [invRightLift, atPrimeNativeProductToGlobal, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, atPrimeNativeGroupInv_restriction]
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroup_oneLift_restriction
#print axioms VasiuICM.atPrimeNativeGroup_liftOne_restriction
#print axioms VasiuICM.atPrimeNativeGroup_invLift_restriction
#print axioms VasiuICM.atPrimeNativeGroup_liftInv_restriction
