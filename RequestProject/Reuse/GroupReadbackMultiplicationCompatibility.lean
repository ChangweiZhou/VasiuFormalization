import RequestProject.Reuse.GroupReadbackChain
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open TwoPatchGroupReflection
variable {S T U Z : Scheme} {H : CommGroupSchemeOver S}
  {A : CommGroupSchemeOver T} {B : CommGroupSchemeOver U}
  {b : S ⟶ T} {c : S ⟶ U} {q : H.carrier ⟶ A.carrier} {v : H.carrier ⟶ B.carrier}
  (r : Readback H A b q) (t : Readback H B c v)
  (ia : A.carrier ⟶ Z) (ib : B.carrier ⟶ Z) (h : q ≫ ia = v ≫ ib)
include r t h
 theorem readbackMultiplicationCompatibility :
    pullback.map H.hom H.hom A.hom A.hom q q b r.over.symm r.over.symm ≫ A.mul ≫ ia =
      pullback.map H.hom H.hom B.hom B.hom v v c t.over.symm t.over.symm ≫ B.mul ≫ ib := by
  calc
    _ = H.mul ≫ q ≫ ia := by rw [← Category.assoc, r.mul, Category.assoc]
    _ = H.mul ≫ v ≫ ib := congrArg (H.mul ≫ ·) h
    _ = _ := by rw [← Category.assoc, ← t.mul, Category.assoc]
end VasiuICM
