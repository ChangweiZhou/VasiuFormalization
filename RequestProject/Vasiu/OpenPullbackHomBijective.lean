import RequestProject.Vasiu.OriginalPrincipalPartsOpenSections

/-! Scalar-correct all-open reflection of bijectivity
under native open pullback. No base-change morphism is assumed invertible. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules

/-- The native restrict/pullback comparison conjugates the ACTUAL map on
sections; its components retain their native coefficient module actions. -/
theorem openPullback_app_bijective_iff_restrict
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {M N : Y.Modules} (φ : M ⟶ N) (U : X.Opens) :
    Function.Bijective (Hom.app ((Scheme.Modules.pullback j).map φ) U) ↔
      Function.Bijective (Hom.app ((restrictFunctor j).map φ) U) := by
  let eM := ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso
    ((restrictFunctorIsoPullback j).app M)).toLinearEquiv
  let eN := ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso
    ((restrictFunctorIsoPullback j).app N)).toLinearEquiv
  let a := Hom.app ((restrictFunctor j).map φ) U
  let b := Hom.app ((Scheme.Modules.pullback j).map φ) U
  have h : (fun x => eN (a x)) = (fun x => b (eM x)) := by
    funext x
    exact ConcreteCategory.congr_hom
      (congrArg (fun k => Hom.app k U) ((restrictFunctorIsoPullback j).hom.naturality φ)) x
  calc
    Function.Bijective b ↔ Function.Bijective (b ∘ eM) :=
      (Function.Bijective.of_comp_iff b eM.bijective).symm
    _ ↔ Function.Bijective (eN ∘ a) := by
      change Function.Bijective (fun x => b (eM x)) ↔ Function.Bijective (fun x => eN (a x))
      rw [← h]
    _ ↔ Function.Bijective a := Function.Bijective.of_comp_iff' eN.bijective a

/-- On an actual open immersion, restriction evaluates the original map on
its literal image open. This is an underlying function equality, not a false
identification of the two coefficient rings. -/
theorem openPullback_app_bijective_iff_image
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {M N : Y.Modules} (φ : M ⟶ N) (U : X.Opens) :
    Function.Bijective (Hom.app ((Scheme.Modules.pullback j).map φ) U) ↔
      Function.Bijective (Hom.app φ (j ''ᵁ U)) := by
  rw [openPullback_app_bijective_iff_restrict j φ U]
  rfl

/-- Required target-open bridge: native pulled-map top sections are bijective
exactly when the original map is bijective on that open. No affineness needed. -/
theorem openPullback_top_bijective_iff
    {S : Scheme.{u}} {M N : S.Modules} (φ : M ⟶ N) (V : S.Opens) :
    Function.Bijective (Hom.app ((Scheme.Modules.pullback V.ι).map φ) ⊤) ↔
      Function.Bijective (Hom.app φ V) := by
  rw [openPullback_app_bijective_iff_image V.ι φ ⊤,V.ι_image_top]

end VasiuICM
#print axioms VasiuICM.openPullback_top_bijective_iff
