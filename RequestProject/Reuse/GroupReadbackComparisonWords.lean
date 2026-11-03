import RequestProject.Reuse.GroupReadbackChain
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection
variable {S T : Scheme.{u}} {A : CommGroupSchemeOver S} {H B : CommGroupSchemeOver T}
  {b : S ⟶ T} {k : A.carrier ⟶ H.carrier} {d : A.carrier ⟶ B.carrier}
theorem readbackComparison_one (rH : Readback A H b k) (rB : Readback A B b d)
    (f : H.carrier ⟶ B.carrier) (h : k ≫ f = d) :
    b ≫ (H.one ≫ f) = b ≫ B.one := by
  rw [← Category.assoc, rH.one, Category.assoc, h, rB.one]
theorem readbackComparison_inv (rH : Readback A H b k) (rB : Readback A B b d)
    (f : H.carrier ⟶ B.carrier) (h : k ≫ f = d) :
    k ≫ (H.inv ≫ f) = k ≫ (f ≫ B.inv) := by
  rw [← Category.assoc k H.inv f, rH.inv, Category.assoc, h,
    ← Category.assoc k f B.inv, h, rB.inv]
end VasiuICM.TwoPatchGroupReflection
