import RequestProject.Vasiu.MayerVietorisLocalLiftClass

/-! The overlap representative is produced by the actual kernel universal
property, not assumed. No acyclicity or surjectivity on sections is used. -/
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}]

lemma shortExact_sections_kernel
    {S : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact)
    (U : C) (d : S.X₂.val.obj (op U)) (hd : S.g.val.app (op U) d = 0) :
    ∃ c : S.X₁.val.obj (op U), S.f.val.app (op U) c = d := by
  let k := (freeAbelianOpenHomEquiv U S.X₂).symm d
  have hk : k ≫ S.g = 0 := by
    apply (freeAbelianOpenHomAddEquiv U S.X₃).injective
    rw [map_zero]
    change freeAbelianOpenHomEquiv U S.X₃ (k ≫ S.g) = 0
    rw [freeAbelianOpenHomEquiv_postcomp]
    simpa only [k, Equiv.apply_symm_apply] using! hd
  letI : Mono S.f := hS.mono_f
  obtain ⟨l, hl⟩ := hS.exact.lift' k hk
  refine ⟨freeAbelianOpenHomEquiv U S.X₁ l, ?_⟩
  rw [← freeAbelianOpenHomEquiv_postcomp, hl]
  exact (freeAbelianOpenHomEquiv U S.X₂).apply_symm_apply d

variable [HasWeakSheafify J (Type v)] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

theorem mayerVietoris_exists_localLift_class
    (M : J.MayerVietorisSquare)
    {S : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact)
    (z : S.X₃.val.obj (op M.X₄))
    (a : S.X₂.val.obj (op M.X₂)) (b : S.X₂.val.obj (op M.X₃))
    (ha : S.g.val.app (op M.X₂) a = S.X₃.val.map M.f₂₄.op z)
    (hb : S.g.val.app (op M.X₃) b = S.X₃.val.map M.f₃₄.op z) :
    ∃ c : S.X₁.val.obj (op M.X₁),
      S.f.val.app (op M.X₁) c =
        S.X₂.val.map M.f₁₂.op a - S.X₂.val.map M.f₁₃.op b ∧
      M.δ S.X₁ 0 1 (by omega)
          (Ext.mk₀ ((freeAbelianOpenHomEquiv M.X₁ S.X₁).symm c)) =
        (Ext.mk₀ ((freeAbelianOpenHomEquiv M.X₄ S.X₃).symm z)).comp
          hS.extClass (zero_add 1) := by
  have hd : S.g.val.app (op M.X₁)
      (S.X₂.val.map M.f₁₂.op a - S.X₂.val.map M.f₁₃.op b) = 0 := by
    rw [map_sub]
    have hleft := ConcreteCategory.congr_hom (S.g.val.naturality M.f₁₂.op) a
    have hright := ConcreteCategory.congr_hom (S.g.val.naturality M.f₁₃.op) b
    simp only [ConcreteCategory.comp_apply] at hleft hright
    rw [hleft, hright, ha, hb]
    change (S.X₃.val.map M.f₂₄.op ≫ S.X₃.val.map M.f₁₂.op) z -
      (S.X₃.val.map M.f₃₄.op ≫ S.X₃.val.map M.f₁₃.op) z = 0
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp only [← op_comp, M.fac, sub_self]
  obtain ⟨c, hc⟩ := shortExact_sections_kernel hS M.X₁ _ hd
  exact ⟨c, hc, mayerVietoris_localLift_class M hS z a b c ha hb hc⟩

end VasiuICM


#print axioms VasiuICM.shortExact_sections_kernel
#print axioms VasiuICM.mayerVietoris_exists_localLift_class
