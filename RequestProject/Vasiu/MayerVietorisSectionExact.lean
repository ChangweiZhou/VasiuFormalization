import RequestProject.Vasiu.AffineH1SectionsCore
import RequestProject.Vasiu.FreeAbelianOpenSections
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! Elementwise native Mayer--Vietoris exactness, with literal first-minus-second
sections and no numerical functional. -/
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ArithCoh.SheafCoh
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type v)] [HasSheafify J AddCommGrpCat.{v}]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
  (S : J.MayerVietorisSquare) (F : Sheaf J AddCommGrpCat.{v})

def mayerVietorisSectionClass (c : F.obj.obj (op S.X₁)) : F.H' 1 S.X₄ :=
  S.δ F 0 1 rfl ((H0AddEquiv F S.X₁).symm c)

theorem mayerVietorisSectionClass_eq_mk₀ (c : F.obj.obj (op S.X₁)) :
    mayerVietorisSectionClass S F c =
      S.δ F 0 1 rfl (Ext.mk₀ ((freeAbelianOpenHomEquiv S.X₁ F).symm c)) := rfl

theorem mayerVietorisSectionClass_surjective
    [Subsingleton (F.H' 1 S.X₂)] [Subsingleton (F.H' 1 S.X₃)] :
    Function.Surjective (mayerVietorisSectionClass S F) := by
  intro z
  have hz : S.toBiprod F 1 z = 0 := by
    rw [S.toBiprod_apply]
    rw [show (F.cohomologyPresheaf 1).map S.f₂₄.op z = 0 from Subsingleton.elim _ _,
      show (F.cohomologyPresheaf 1).map S.f₃₄.op z = 0 from Subsingleton.elim _ _]
    exact map_zero _
  have he := (S.sequence_exact F 0 1 rfl).exact 2
  obtain ⟨c,hc⟩ := (ShortComplex.ab_exact_iff _).mp he z hz
  exact ⟨H0AddEquiv F S.X₁ c, by
    simpa only [mayerVietorisSectionClass, AddEquiv.symm_apply_apply] using! hc⟩

theorem mayerVietorisSectionClass_eq_zero_iff (c : F.obj.obj (op S.X₁)) :
    mayerVietorisSectionClass S F c = 0 ↔
      ∃ (a : F.obj.obj (op S.X₂)) (b : F.obj.obj (op S.X₃)),
        F.obj.map S.f₁₂.op a - F.obj.map S.f₁₃.op b = c := by
  constructor
  · intro hc
    have he := (S.sequence_exact F 0 1 rfl).exact 1
    obtain ⟨z,hz⟩ := (ShortComplex.ab_exact_iff _).mp he
      ((H0AddEquiv F S.X₁).symm c) hc
    obtain ⟨⟨a,b⟩,rfl⟩ :=
      (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.symm.surjective z
    refine ⟨H0AddEquiv F S.X₂ a,H0AddEquiv F S.X₃ b,?_⟩
    change S.fromBiprod F 0
      ((AddCommGrpCat.biprodIsoProd _ _).inv (a,b)) =
        (H0AddEquiv F S.X₁).symm c at hz
    have hh := congrArg (H0AddEquiv F S.X₁) hz
    simpa only [Iso.addCommGroupIsoToAddEquiv_symm_apply,
      S.fromBiprod_biprodIsoProd_inv_apply, map_sub, H0AddEquiv_naturality,
      AddEquiv.apply_symm_apply] using hh
  · rintro ⟨a,b,rfl⟩
    let z := (AddCommGrpCat.biprodIsoProd _ _).inv
      ⟨(H0AddEquiv F S.X₂).symm a,(H0AddEquiv F S.X₃).symm b⟩
    have hz : S.fromBiprod F 0 z =
        (H0AddEquiv F S.X₁).symm (F.obj.map S.f₁₂.op a - F.obj.map S.f₁₃.op b) := by
      apply (H0AddEquiv F S.X₁).injective
      simp only [z,S.fromBiprod_biprodIsoProd_inv_apply,map_sub,H0AddEquiv_naturality,
        AddEquiv.apply_symm_apply]
    have hh := ConcreteCategory.congr_hom (S.fromBiprod_δ F 0 1 rfl) z
    change S.δ F 0 1 rfl (S.fromBiprod F 0 z) = 0 at hh
    rw [hz] at hh
    exact hh
end VasiuICM
#print axioms VasiuICM.mayerVietorisSectionClass_surjective
#print axioms VasiuICM.mayerVietorisSectionClass_eq_zero_iff
