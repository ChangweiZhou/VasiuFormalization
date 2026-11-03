import RequestProject.Reuse.AtPrimeNativeGroupLiftReadbacks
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
variable [IsFinite G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
variable [IsNoetherianRing (Localization.AtPrime q)]
variable (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span {x,y})
local notation "m" => atPrimeNativeGroupMul R q x y G hx hy hm
theorem atPrimeNativeGroup_one_mul :
    oneSectionLift s u (atPrimeNativeGroupOne_over R q x y G hx hy) ≫ m = 𝟙 _ := by
  apply nativeAffinization_hom_ext
  rw [atPrimeNativeGroup_oneLift_restriction_assoc,
    atPrimeNativeGroupMul_restriction,
    ← Category.assoc, G.one_mul]
  simp only [Category.id_comp, Category.comp_id]
theorem atPrimeNativeGroup_mul_one :
    sectionOneLift s u (atPrimeNativeGroupOne_over R q x y G hx hy) ≫ m = 𝟙 _ := by
  apply nativeAffinization_hom_ext
  rw [atPrimeNativeGroup_liftOne_restriction_assoc,
    atPrimeNativeGroupMul_restriction,
    ← Category.assoc, G.mul_one]
  simp only [Category.id_comp, Category.comp_id]
theorem atPrimeNativeGroup_inv_mul_cancel :
    invLeftLift s v (atPrimeNativeGroupInv_over R q x y G) ≫ m = s ≫ u := by
  apply nativeAffinization_hom_ext
  rw [atPrimeNativeGroup_invLift_restriction_assoc,
    atPrimeNativeGroupMul_restriction,
    ← Category.assoc, G.inv_mul_cancel]
  rw [← Category.assoc G.carrier.toSpecΓ s u, nativeGlobalToSpec_over]
  simp only [Category.assoc, atPrimeNativeGroupOne_restriction]
theorem atPrimeNativeGroup_mul_inv_cancel :
    invRightLift s v (atPrimeNativeGroupInv_over R q x y G) ≫ m = s ≫ u := by
  apply nativeAffinization_hom_ext
  rw [atPrimeNativeGroup_liftInv_restriction_assoc,
    atPrimeNativeGroupMul_restriction,
    ← Category.assoc, G.mul_inv_cancel]
  rw [← Category.assoc G.carrier.toSpecΓ s u, nativeGlobalToSpec_over]
  simp only [Category.assoc, atPrimeNativeGroupOne_restriction]
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroup_one_mul
#print axioms VasiuICM.atPrimeNativeGroup_mul_one
#print axioms VasiuICM.atPrimeNativeGroup_inv_mul_cancel
#print axioms VasiuICM.atPrimeNativeGroup_mul_inv_cancel
