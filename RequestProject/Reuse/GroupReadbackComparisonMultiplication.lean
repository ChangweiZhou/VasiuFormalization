import RequestProject.Reuse.GroupReadbackChain
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection
variable {S T : Scheme.{u}} {A : CommGroupSchemeOver S} {H B : CommGroupSchemeOver T}
  {b : S ⟶ T} {k : A.carrier ⟶ H.carrier} {d : A.carrier ⟶ B.carrier}
theorem readbackComparison_mul (rH : Readback A H b k) (rB : Readback A B b d)
    (f : H.carrier ⟶ B.carrier) (h : k ≫ f = d) (hf : f ≫ B.hom = H.hom) :
    pullback.map A.hom A.hom H.hom H.hom k k b rH.over.symm rH.over.symm ≫
      (H.mul ≫ f) =
    pullback.map A.hom A.hom H.hom H.hom k k b rH.over.symm rH.over.symm ≫
      (pullback.map H.hom H.hom B.hom B.hom f f (𝟙 T)
        (by simpa using! hf.symm) (by simpa using! hf.symm) ≫ B.mul) := by
  rw [← Category.assoc, rH.mul, Category.assoc, h,
    ← Category.assoc, pair_readback rH rB f h hf, rB.mul]
end VasiuICM.TwoPatchGroupReflection
