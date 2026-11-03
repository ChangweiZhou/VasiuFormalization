import RequestProject.Reuse.AtPrimeNativeGroupUnitInverseLaws
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable (C : CommGroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
local notation "G" => C.toGroupSchemeOver
variable [IsFinite C.hom] [Flat C.hom] [LocallyOfFinitePresentation C.hom]
variable [IsNoetherianRing (Localization.AtPrime q)]
variable (hx : IsSMulRegular (Localization.AtPrime q) x)
variable (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
variable (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span {x,y})
set_option quotPrecheck false in
local notation "s" => nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (C.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)
local notation "m" => atPrimeNativeGroupMul R q x y G hx hy hm
local notation "qP" => atPrimeNativeProductToGlobal R q x y C.hom
@[reassoc] theorem atPrimeNativeGroup_swap_restriction :
    qP ≫ (pullbackSymmetry s s).hom = (pullbackSymmetry C.hom C.hom).hom ≫ qP := by
  apply pullback.hom_ext <;> simp [atPrimeNativeProductToGlobal, pullback.map, Category.assoc]
theorem atPrimeNativeGroup_mul_comm : (pullbackSymmetry s s).hom ≫ m = m := by
  apply nativeSourceAffinization_hom_ext
    (D := pullback C.hom C.hom) (X := pullback s s) (Y := Spec Γ(C.carrier,⊤))
    (f := (pullbackSymmetry s s).hom ≫ m) (g := m)
    (atPrimeNativeProductAffinization R q x y C.hom hx hy hm) qP
    (atPrimeNativeProductAffinization_restriction R q x y C.hom hx hy hm)
  rw [atPrimeNativeGroup_swap_restriction_assoc,
    atPrimeNativeGroupMul_restriction, ← Category.assoc, C.mul_comm]
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroup_swap_restriction
#print axioms VasiuICM.atPrimeNativeGroup_mul_comm
