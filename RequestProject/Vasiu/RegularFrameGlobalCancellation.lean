-- Global cancellation from a cover of actual
-- regular effective frames. Regularity is only tested on the chosen charts;
-- smaller opens use frame generation and naturality, not fresh regularity.
import RequestProject.Vasiu.RegularFrameHomCancellation
import RequestProject.Vasiu.ModuleCoverHomGluing

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules

theorem moduleHom_app_eq_on_subopen_of_frame
    {X : Scheme.{u}} {M N : X.Modules} (φ ψ : M ⟶ N)
    (U : X.Opens) (η : Γ(M,U)) (hη : IsFrameOn η U)
    (he : Hom.app φ U η = Hom.app ψ U η)
    (W : X.Opens) (hW : W ≤ U) : Hom.app φ W = Hom.app ψ W := by
  ext s
  obtain ⟨r,hr⟩ := (hη.bijective hW hW).2 s
  change r • M.presheaf.map (homOfLE hW).op η = s at hr
  rw [← hr,Hom.app_smul,Hom.app_smul]
  congr 1
  have hφ := ConcreteCategory.congr_hom
    (φ.mapPresheaf.naturality (homOfLE hW).op) η
  have hψ := ConcreteCategory.congr_hom
    (ψ.mapPresheaf.naturality (homOfLE hW).op) η
  exact hφ.trans ((congrArg (N.presheaf.map (homOfLE hW).op) he).trans hψ.symm)

/-- Maps between line sheaves agreeing after the actual effective unit agree
on the entire scheme, when the effective coefficient is regular on a cover. -/
theorem moduleHom_eq_of_effective_unit_comp_of_regular_frame_cover
    {X : Scheme.{u}} {M N : X.Modules}
    (uM : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (φ ψ : M ⟶ N) (he : uM ≫ φ = uM ≫ ψ)
    {ι : Type v} (U : ι → X.Opens) (hcover : iSup U = ⊤)
    (η : ∀ i, Γ(M,U i)) (hη : ∀ i, IsFrameOn (η i) (U i))
    (ζ : ∀ i, Γ(N,U i)) (hζ : ∀ i, IsFrameOn (ζ i) (U i))
    (t : ∀ i, Γ(X,U i)) (ht : ∀ i, t i ∈ nonZeroDivisors Γ(X,U i))
    (hu : ∀ i, Hom.app uM (U i) (1 : Γ(X,U i)) = t i • η i) : φ = ψ := by
  have happ (i : ι) : Hom.app φ (U i) = Hom.app ψ (U i) :=
    moduleHom_app_eq_of_effective_unit_comp uM φ ψ he (U i)
      (η i) (hη i) (ζ i) (hζ i) (t i) (ht i) (hu i)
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
  have hlocal := moduleHom_app_eq_on_subopen_of_frame φ ψ (U i) (η i) (hη i)
    (ConcreteCategory.congr_hom (happ i) (η i)) (W.unop ⊓ U i) inf_le_right
  exact hφ.symm.trans ((ConcreteCategory.congr_hom hlocal
    (M.presheaf.map (homOfLE inf_le_left).op s)).trans hψ)

end VasiuICM
#print axioms VasiuICM.moduleHom_eq_of_effective_unit_comp_of_regular_frame_cover
