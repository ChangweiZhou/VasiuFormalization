import RequestProject.Crystalline.GroupSchemeOver

/-! Canonical pullback of the SAME operation maps along an actual Cartesian
square. No group laws or flatness are needed to construct these maps. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X X' S S' : Scheme.{u}}
  {p : X ⟶ S} {p' : X' ⟶ S'} {q : X' ⟶ X} {b : S' ⟶ S}
  (H : IsPullback q p' p b)

def cartesianOperationOne (one : S ⟶ X) (h1 : one ≫ p = 𝟙 _) : S' ⟶ X' :=
  H.lift (b ≫ one) (𝟙 _) (by simp only [Category.assoc,h1,Category.comp_id,Category.id_comp])

def cartesianOperationInv (inv : X ⟶ X) (hi : inv ≫ p = p) : X' ⟶ X' :=
  H.lift (q ≫ inv) p' (by rw [Category.assoc,hi]; exact H.w)

def cartesianOperationMul (mul : pullback p p ⟶ X)
    (hm : mul ≫ p = pullback.fst p p ≫ p) : pullback p' p' ⟶ X' :=
  H.lift (pullback.map p' p' p p q q b H.w.symm H.w.symm ≫ mul)
    (pullback.fst p' p' ≫ p') (by
      simp only [Category.assoc,hm,pullback.map,pullback.lift_fst_assoc,
        pullback.lift_fst]
      rw [H.w,← Category.assoc])

@[reassoc (attr := simp)]
theorem cartesianOperationOne_fst (one : S ⟶ X) (h1 : one ≫ p = 𝟙 _) :
    cartesianOperationOne H one h1 ≫ q = b ≫ one := H.lift_fst ..
@[reassoc (attr := simp)]
theorem cartesianOperationOne_snd (one : S ⟶ X) (h1 : one ≫ p = 𝟙 _) :
    cartesianOperationOne H one h1 ≫ p' = 𝟙 _ := H.lift_snd ..
@[reassoc (attr := simp)]
theorem cartesianOperationInv_fst (inv : X ⟶ X) (hi : inv ≫ p = p) :
    cartesianOperationInv H inv hi ≫ q = q ≫ inv := H.lift_fst ..
@[reassoc (attr := simp)]
theorem cartesianOperationInv_snd (inv : X ⟶ X) (hi : inv ≫ p = p) :
    cartesianOperationInv H inv hi ≫ p' = p' := H.lift_snd ..
@[reassoc (attr := simp)]
theorem cartesianOperationMul_fst (mul : pullback p p ⟶ X)
    (hm : mul ≫ p = pullback.fst p p ≫ p) :
    cartesianOperationMul H mul hm ≫ q =
      pullback.map p' p' p p q q b H.w.symm H.w.symm ≫ mul := H.lift_fst ..
@[reassoc (attr := simp)]
theorem cartesianOperationMul_snd (mul : pullback p p ⟶ X)
    (hm : mul ≫ p = pullback.fst p p ≫ p) :
    cartesianOperationMul H mul hm ≫ p' = pullback.fst p' p' ≫ p' := H.lift_snd ..

end VasiuICM
#print axioms VasiuICM.cartesianOperationOne
#print axioms VasiuICM.cartesianOperationInv
#print axioms VasiuICM.cartesianOperationMul
