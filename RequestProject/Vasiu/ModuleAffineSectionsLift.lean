import RequestProject.Vasiu.AffineH1SectionsCore
import RequestProject.Vasiu.ModuleExtToAbelianNaturality
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! Actual sections lifting from vanishing of the actual abelian H1 of
the kernel. This uses native Ext exactness, not an inverse forget map. -/
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite
namespace VasiuICM

theorem abelianSections_surjective_of_H1
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact)
    (U : C) [hH : Subsingleton (S.X₁.H' 1 U)] :
    Function.Surjective (S.g.hom.app (op U)) := by
  intro z
  let x := (ArithCoh.SheafCoh.H0AddEquiv S.X₃ U).symm z
  have hx : x.comp hS.extClass (zero_add 1) = 0 := @Subsingleton.elim (S.X₁.H' 1 U) hH _ _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS x (zero_add 1) hx
  refine ⟨ArithCoh.SheafCoh.H0AddEquiv S.X₂ U y, ?_⟩
  rw [← ArithCoh.SheafCoh.H0AddEquiv_comp_mk₀, hy]
  exact (ArithCoh.SheafCoh.H0AddEquiv S.X₃ U).apply_symm_apply z

theorem moduleSections_surjective_of_abelianH1
    {X : Scheme.{u}} {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (U : X.Opens)
    [hH : Subsingleton (((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj S.X₁).H' 1 U)] :
    Function.Surjective (Scheme.Modules.Hom.app S.g U) := by
  let T : ShortComplex
      (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    @ShortComplex.map X.Modules
      (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) _ _ _ _ S
      (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
      (moduleForget_preservesZeroMorphisms (X := X))
  letI : Subsingleton (T.X₁.H' 1 U) := hH
  exact abelianSections_surjective_of_H1 (S := T) (moduleAbelianShortExact hS) U

end VasiuICM


#print axioms VasiuICM.abelianSections_surjective_of_H1
#print axioms VasiuICM.moduleSections_surjective_of_abelianH1
