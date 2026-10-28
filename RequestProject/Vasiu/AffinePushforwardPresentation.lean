import RequestProject.Vasiu.FiniteFramedAffinePushforwardQuasicoherent

/-! Exposes an infinite presentation only.
Pass from Spec to an arbitrary affine base
by composing p with the canonical affine scheme isomorphism. The original
finite framed cover is unchanged. No family basechange identification needed.
We restrict an actual global presentation, avoiding any unproved general
quasicoherent pushforward or pullback theorem. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
variable {X S : Scheme.{u}} [IsAffine S] {ι : Type v} [Fintype ι]

def finite_framed_affine_pushforward_presentation
    (p : X ⟶ S) (M : X.Modules)
    (U : ι → X.affineOpens) (hcover : (⨆ i, (U i).1) = ⊤)
    (η : ∀ i, Γ(M,(U i).1)) (hη : ∀ i, IsFrameOn (η i) (U i).1)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) :
    ((Scheme.Modules.pushforward p).obj M).Presentation := by
  let e := S.isoSpec
  let P := (Scheme.Modules.pushforward p).obj M
  let N := (Scheme.Modules.pushforward (p ≫ e.hom)).obj M
  have hloc : IsLocalizing (modulesSpecToSheaf.obj N) :=
    pushforwardSpec_isLocalizing_of_sections_localize (p ≫ e.hom) M
      (fun r => ActualCech.finite_framed_basicOpen_isLocalizedModule
        (p ≫ e.hom) M U hcover η hη haff r)
  letI : IsIso N.fromTildeΓ := (isIso_fromTildeΓ_iff_isLocalizing N).mpr hloc
  let presN : N.Presentation :=
    SheafOfModules.Presentation.of_isIso.{u,u,u} N.fromTildeΓ
      (presentationTilde.{u} (moduleSpecΓFunctor.obj N) .univ (by simp) _ (Submodule.span_eq _))
  let J : N.restrict e.hom ≅ P :=
    (Scheme.Modules.restrictFunctor e.hom).mapIso
        ((Scheme.Modules.pushforwardComp p e.hom).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorAdjCounitIso e.hom).app P
  exact (SheafOfModules.Presentation.of_isIso.{u,u,u} J.hom
    (Scheme.Modules.presentationRestrict e.hom presN))

end VasiuICM
#print axioms VasiuICM.finite_framed_affine_pushforward_presentation
