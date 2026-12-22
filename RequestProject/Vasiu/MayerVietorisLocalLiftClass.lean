import RequestProject.Vasiu.ShortExactClassNaturality
import RequestProject.Vasiu.FreeAbelianOpenNaturality
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris

/-! Literal native Mayer--Vietoris class of the first-minus-second local
lift difference equals the native SES connecting class. No acyclicity,
quotient replacement, or equality-of-kernels assumption. -/
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type v)] [HasSheafify J AddCommGrpCat.{v}]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

theorem mayerVietoris_localLift_class
    (M : J.MayerVietorisSquare)
    {S : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact)
    (z : S.X₃.val.obj (op M.X₄))
    (a : S.X₂.val.obj (op M.X₂)) (b : S.X₂.val.obj (op M.X₃))
    (c : S.X₁.val.obj (op M.X₁))
    (ha : S.g.val.app (op M.X₂) a = S.X₃.val.map M.f₂₄.op z)
    (hb : S.g.val.app (op M.X₃) b = S.X₃.val.map M.f₃₄.op z)
    (hc : S.f.val.app (op M.X₁) c =
      S.X₂.val.map M.f₁₂.op a - S.X₂.val.map M.f₁₃.op b) :
    M.δ S.X₁ 0 1 (by omega)
        (Ext.mk₀ ((freeAbelianOpenHomEquiv M.X₁ S.X₁).symm c)) =
      (Ext.mk₀ ((freeAbelianOpenHomEquiv M.X₄ S.X₃).symm z)).comp
        hS.extClass (zero_add 1) := by
  let ca := (freeAbelianOpenHomEquiv M.X₂ S.X₂).symm a
  let cb := (freeAbelianOpenHomEquiv M.X₃ S.X₂).symm b
  let cc := (freeAbelianOpenHomEquiv M.X₁ S.X₁).symm c
  let cz := (freeAbelianOpenHomEquiv M.X₄ S.X₃).symm z
  have hleft : M.shortComplex.f ≫ biprod.desc ca cb = cc ≫ S.f := by
    change biprod.lift (freeAbelianOpenMap M.f₁₂)
      (-freeAbelianOpenMap M.f₁₃) ≫ biprod.desc ca cb = _
    rw [biprod.lift_desc, Preadditive.neg_comp]
    apply (freeAbelianOpenHomAddEquiv M.X₁ S.X₂).injective
    rw [map_add, map_neg]
    rw [← sub_eq_add_neg]
    change freeAbelianOpenHomEquiv _ _ (freeAbelianOpenMap M.f₁₂ ≫ ca) -
      freeAbelianOpenHomEquiv _ _ (freeAbelianOpenMap M.f₁₃ ≫ cb) =
      freeAbelianOpenHomEquiv _ _ (cc ≫ S.f)
    rw [freeAbelianOpenHomEquiv_precomp, freeAbelianOpenHomEquiv_precomp,
      freeAbelianOpenHomEquiv_postcomp]
    simpa only [ca, cb, cc, Equiv.apply_symm_apply] using! hc.symm
  have hright : M.shortComplex.g ≫ cz = biprod.desc ca cb ≫ S.g := by
    apply biprod.hom_ext'
    · simp only [Category.assoc, GrothendieckTopology.MayerVietorisSquare.shortComplex_g,
        biprod.inl_desc_assoc, biprod.inl_desc]
      apply (freeAbelianOpenHomEquiv M.X₂ S.X₃).injective
      rw [freeAbelianOpenHomEquiv_precomp, freeAbelianOpenHomEquiv_postcomp]
      simpa only [cz, ca, Equiv.apply_symm_apply] using! ha.symm
    · simp only [Category.assoc, GrothendieckTopology.MayerVietorisSquare.shortComplex_g,
        biprod.inr_desc_assoc, biprod.inr_desc]
      apply (freeAbelianOpenHomEquiv M.X₃ S.X₃).injective
      rw [freeAbelianOpenHomEquiv_precomp, freeAbelianOpenHomEquiv_postcomp]
      simpa only [cz, cb, Equiv.apply_symm_apply] using! hb.symm
  let φ : M.shortComplex ⟶ S :=
    { τ₁ := cc, τ₂ := biprod.desc ca cb, τ₃ := cz
      comm₁₂ := hleft.symm, comm₂₃ := hright.symm }
  exact extClass_naturality M.shortComplex_shortExact hS φ

end VasiuICM


#print axioms VasiuICM.mayerVietoris_localLift_class
