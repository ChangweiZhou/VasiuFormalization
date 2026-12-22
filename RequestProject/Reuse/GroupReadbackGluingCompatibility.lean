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
 theorem readbackUnitCompatibility : b ≫ A.one ≫ ia = c ≫ B.one ≫ ib := by
  calc
    b ≫ A.one ≫ ia = H.one ≫ q ≫ ia := by rw [← Category.assoc, r.one, Category.assoc]
    _ = H.one ≫ v ≫ ib := congrArg (H.one ≫ ·) h
    _ = c ≫ B.one ≫ ib := by rw [← Category.assoc, ← t.one, Category.assoc]
 theorem readbackInverseCompatibility : q ≫ A.inv ≫ ia = v ≫ B.inv ≫ ib := by
  calc
    q ≫ A.inv ≫ ia = H.inv ≫ q ≫ ia := by rw [← Category.assoc, r.inv, Category.assoc]
    _ = H.inv ≫ v ≫ ib := congrArg (H.inv ≫ ·) h
    _ = v ≫ B.inv ≫ ib := by rw [← Category.assoc, ← t.inv, Category.assoc]

omit r t h in
 theorem pullbackCompatibility_of_isPullback {N X Y S Z : Scheme}
    {f : N ⟶ X} {g : N ⟶ Y} {i : X ⟶ S} {j : Y ⟶ S}
    (H : IsPullback f g i j) (a : X ⟶ Z) (b : Y ⟶ Z)
    (h : f ≫ a = g ≫ b) : pullback.fst i j ≫ a = pullback.snd i j ≫ b := by
  apply (cancel_epi H.isoPullback.hom).mp
  simpa only [← Category.assoc, H.isoPullback_hom_fst, H.isoPullback_hom_snd] using! h
end VasiuICM
