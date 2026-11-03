import RequestProject.Reuse.AtPrimeNativeGroupAssociativity
import RequestProject.Reuse.AtPrimeNativeGroupCommutativity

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

/-- The checked canonical operations, now packaged on the literal native Spec Gamma carrier. -/
def atPrimeNativeGroupExtension : GroupSchemeOver (Spec (CommRingCat.of (Localization.AtPrime q))) where
  carrier := Spec Γ(G.carrier,⊤)
  hom := nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q))
    (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)
  mul := atPrimeNativeGroupMul R q x y G hx hy hm
  one := atPrimeNativeGroupOne R q x y G hx hy
  inv := atPrimeNativeGroupInv R q x y G
  mul_hom := atPrimeNativeGroupMul_over R q x y G hx hy hm
  one_hom := atPrimeNativeGroupOne_over R q x y G hx hy
  inv_hom := atPrimeNativeGroupInv_over R q x y G
  one_mul := atPrimeNativeGroup_one_mul R q x y G hx hy hm
  mul_one := atPrimeNativeGroup_mul_one R q x y G hx hy hm
  mul_assoc := atPrimeNativeGroup_mul_assoc R q x y G hx hy hm
  inv_mul_cancel := atPrimeNativeGroup_inv_mul_cancel R q x y G hx hy hm
  mul_inv_cancel := atPrimeNativeGroup_mul_inv_cancel R q x y G hx hy hm

theorem atPrimeNativeGroupExtension_carrier :
    (atPrimeNativeGroupExtension R q x y G hx hy hm).carrier = Spec Γ(G.carrier,⊤) := rfl

theorem atPrimeNativeGroupExtension_hom :
    (atPrimeNativeGroupExtension R q x y G hx hy hm).hom =
      nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q))
        (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) := rfl

theorem atPrimeNativeGroupExtension_one :
    (atPrimeNativeGroupExtension R q x y G hx hy hm).one =
      atPrimeNativeGroupOne R q x y G hx hy := rfl

theorem atPrimeNativeGroupExtension_inv :
    (atPrimeNativeGroupExtension R q x y G hx hy hm).inv =
      atPrimeNativeGroupInv R q x y G := rfl

theorem atPrimeNativeGroupExtension_mul :
    (atPrimeNativeGroupExtension R q x y G hx hy hm).mul =
      atPrimeNativeGroupMul R q x y G hx hy hm := rfl

variable (C : CommGroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite C.hom] [Flat C.hom] [LocallyOfFinitePresentation C.hom]
/-- Commutativity is transported only when the original group is commutative. -/
def atPrimeNativeCommGroupExtension : CommGroupSchemeOver (Spec (CommRingCat.of (Localization.AtPrime q))) where
  toGroupSchemeOver := atPrimeNativeGroupExtension R q x y C.toGroupSchemeOver hx hy hm
  mul_comm := atPrimeNativeGroup_mul_comm R q x y C hx hy hm

theorem atPrimeNativeCommGroupExtension_toGroupSchemeOver :
    (atPrimeNativeCommGroupExtension R q x y hx hy hm C).toGroupSchemeOver =
      atPrimeNativeGroupExtension R q x y C.toGroupSchemeOver hx hy hm := rfl

end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroupExtension
#print axioms VasiuICM.atPrimeNativeCommGroupExtension
