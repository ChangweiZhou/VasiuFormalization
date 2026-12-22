import RequestProject.Vasiu.RegularFrameGlobalCancellation
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules

/-- Two actual unit maps jointly cancel whenever one is a frame on each
member of a covering family. The arbitrary target module need not be a line
bundle or satisfy any regularity condition. -/
theorem moduleHom_eq_of_two_sections_frame_cover
    {X : Scheme.{u}} {M N : X.Modules}
    (μ ν : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    {ι : Type v} (U : ι → X.Opens) (hcover : iSup U = ⊤)
    (hframe : ∀ i,
      IsFrameOn (Hom.app μ (U i) (1 : Γ(X,U i))) (U i) ∨
      IsFrameOn (Hom.app ν (U i) (1 : Γ(X,U i))) (U i))
    (φ ψ : M ⟶ N) (hμ : μ ≫ φ = μ ≫ ψ) (hν : ν ≫ φ = ν ≫ ψ) : φ = ψ := by
  have hlocal (i : ι) (W : X.Opens) (hW : W ≤ U i) :
      Hom.app φ W = Hom.app ψ W := by
    have hθ (θ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
        (hh : θ ≫ φ = θ ≫ ψ)
        (hf : IsFrameOn (Hom.app θ (U i) (1 : Γ(X,U i))) (U i)) :
        Hom.app φ W = Hom.app ψ W := by
      apply moduleHom_app_eq_on_subopen_of_frame φ ψ (U i)
        (Hom.app θ (U i) (1 : Γ(X,U i))) hf _ W hW
      exact congrArg (fun k : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ N =>
        Hom.app k (U i) (1 : Γ(X,U i))) hh
    rcases hframe i with hf | hf
    · exact hθ μ hμ hf
    · exact hθ ν hν hf
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  ext s
  apply ModuleCoverGlue.section_ext U hcover W.unop
  intro i
  have hφ := ConcreteCategory.congr_hom
    (φ.mapPresheaf.naturality (homOfLE (show W.unop ⊓ U i ≤ W.unop from inf_le_left)).op) s
  have hψ := ConcreteCategory.congr_hom
    (ψ.mapPresheaf.naturality (homOfLE (show W.unop ⊓ U i ≤ W.unop from inf_le_left)).op) s
  exact hφ.symm.trans ((ConcreteCategory.congr_hom
    (hlocal i (W.unop ⊓ U i) inf_le_right)
    (M.presheaf.map (homOfLE inf_le_left).op s)).trans hψ)

/-- The literal two-section evaluation morphism is epi. This is global
generation, not a projective embedding or a statement about global H0 rank. -/
theorem epi_coprod_desc_of_two_sections_frame_cover
    {X : Scheme.{u}} {M : X.Modules}
    (μ ν : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    {ι : Type v} (U : ι → X.Opens) (hcover : iSup U = ⊤)
    (hframe : ∀ i,
      IsFrameOn (Hom.app μ (U i) (1 : Γ(X,U i))) (U i) ∨
      IsFrameOn (Hom.app ν (U i) (1 : Γ(X,U i))) (U i)) :
    Epi (coprod.desc μ ν) := by
  constructor
  intro N φ ψ h
  apply moduleHom_eq_of_two_sections_frame_cover μ ν U hcover hframe φ ψ
  · have hh := congrArg (fun k => coprod.inl ≫ k) h
    simpa only [← Category.assoc,coprod.inl_desc] using! hh
  · have hh := congrArg (fun k => coprod.inr ≫ k) h
    simpa only [← Category.assoc,coprod.inr_desc] using! hh

end VasiuICM
#print axioms VasiuICM.epi_coprod_desc_of_two_sections_frame_cover
