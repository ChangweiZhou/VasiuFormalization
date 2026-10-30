import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! Literal coefficient transport between equal natural moduli. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM

def equalModulusCoefficientMap {n m : ℕ} (h : n = m) :
    (ZMod m × ZMod m) →+ (ZMod n × ZMod n) where
  toFun z := (ZMod.castHom (dvd_of_eq h) (ZMod n) z.1,
    ZMod.castHom (dvd_of_eq h) (ZMod n) z.2)
  map_zero' := by simp
  map_add' x y := Prod.ext
    ((ZMod.castHom (dvd_of_eq h) (ZMod n)).map_add x.1 y.1)
    ((ZMod.castHom (dvd_of_eq h) (ZMod n)).map_add x.2 y.2)

@[simp] theorem equalModulusCoefficientMap_refl (n : ℕ) (z : ZMod n × ZMod n) :
    equalModulusCoefficientMap (rfl : n = n) z = z := by
  simp [equalModulusCoefficientMap]

namespace CommGroupSchemeOver
variable {R : Type} [CommRing R] (G : CommGroupSchemeOver (Spec (.of R)))
variable {T : Scheme} (t : T ⟶ Spec (.of R))
variable {n m : ℕ} [NeZero n] [NeZero m]
variable (P Q : SchemeHomOver t G.hom)

theorem drinfeldIndexHom_equalModulus (h : n = m)
    (hnP : (schemeHomOverToOverHom P)^n = 1)
    (hnQ : (schemeHomOverToOverHom Q)^n = 1)
    (hmP : (schemeHomOverToOverHom P)^m = 1)
    (hmQ : (schemeHomOverToOverHom Q)^m = 1)
    (z : ZMod m × ZMod m) :
    G.drinfeldIndexHom t P Q hnP hnQ
      (Multiplicative.ofAdd (equalModulusCoefficientMap h z)) =
    G.drinfeldIndexHom t P Q hmP hmQ (Multiplicative.ofAdd z) := by
  subst m
  simp only [equalModulusCoefficientMap_refl]

end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.CommGroupSchemeOver.drinfeldIndexHom_equalModulus
