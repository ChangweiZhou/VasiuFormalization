import RequestProject.Reuse.AtPrimeNativeCubeAffinization
import RequestProject.Reuse.AtPrimeNativeGroupUnitInverseLaws
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable (G : GroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
variable [IsNoetherianRing (Localization.AtPrime q)]
variable (hx : IsSMulRegular (Localization.AtPrime q) x)
variable (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
variable (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span {x,y})
set_option quotPrecheck false in
local notation "j" => (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι
local notation "s" => nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ j)
local notation "m" => atPrimeNativeGroupMul R q x y G hx hy hm
local notation "hmul" => atPrimeNativeGroupMul_over R q x y G hx hy hm
local notation "qP" => atPrimeNativeProductToGlobal R q x y G.hom
local notation "qT" => atPrimeNativeCubeToGlobal R q x y G.hom
theorem atPrimeNativeGroup_mul_assoc :
    mulFirstTwo s m hmul ≫ m = mulLastTwo s m hmul ≫ m := by
  apply nativeSourceAffinization_hom_ext
    (D := cubeOver G.hom) (X := cubeOver s) (Y := Spec Γ(G.carrier,⊤))
    (f := mulFirstTwo s m hmul ≫ m) (g := mulLastTwo s m hmul ≫ m)
    (atPrimeNativeCubeAffinization R q x y G.hom hx hy hm) qT
    (atPrimeNativeCubeAffinization_restriction R q x y G.hom hx hy hm)
  have hq := nativeGlobalToSpec_over (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ j)
  have hf : qT ≫ mulFirstTwo s m hmul = mulFirstTwo G.hom G.mul G.mul_hom ≫ qP :=
    operationTripleMap_mulFirstTwo G.hom s j G.carrier.toSpecΓ hq G.mul m G.mul_hom hmul
      (atPrimeNativeGroupMul_restriction R q x y G hx hy hm)
  have hl : qT ≫ mulLastTwo s m hmul = mulLastTwo G.hom G.mul G.mul_hom ≫ qP :=
    operationTripleMap_mulLastTwo G.hom s j G.carrier.toSpecΓ hq G.mul m G.mul_hom hmul
      (atPrimeNativeGroupMul_restriction R q x y G hx hy hm)
  calc
    qT ≫ mulFirstTwo s m hmul ≫ m =
        mulFirstTwo G.hom G.mul G.mul_hom ≫ G.mul ≫ G.carrier.toSpecΓ := by
      rw [← Category.assoc, hf, Category.assoc, atPrimeNativeGroupMul_restriction]
    _ = mulLastTwo G.hom G.mul G.mul_hom ≫ G.mul ≫ G.carrier.toSpecΓ := by
      rw [← Category.assoc, G.mul_assoc, Category.assoc]
    _ = qT ≫ mulLastTwo s m hmul ≫ m := by
      rw [← Category.assoc qT, hl, Category.assoc, atPrimeNativeGroupMul_restriction]
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroup_mul_assoc
