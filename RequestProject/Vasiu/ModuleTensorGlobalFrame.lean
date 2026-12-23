import RequestProject.Vasiu.ModuleGlobalFrameIso
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! # Tensoring the actual module presheaf with a global line frame

When the second factor has a genuine global frame, the pointwise tensor
presheaf is already a sheaf. This constructs that actual tensor sheaf and
its frame-induced isomorphism to the first factor. In particular, sections
are genuine tensor-sheaf sections, not a replacement vector space.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M N : X.Modules)

local instance : MonoidalCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

/-- The actual pointwise tensor presheaf is trivialized by the given frame. -/
def tensorGlobalFramePresheafIso (ω : Γ(N, ⊤)) (hω : IsFrameOn ω ⊤) :
    M.val ⊗ N.val ≅ M.val :=
  (Iso.refl M.val ⊗ᵢ
    ((toPresheafOfModules X).mapIso (unitIsoOfGlobalFrame ω hω)).symm) ≪≫
    ρ_ M.val

/-- The tensor presheaf is already a sheaf because the second factor is free. -/
def tensorWithGlobalFrame (ω : Γ(N, ⊤)) (hω : IsFrameOn ω ⊤) : X.Modules where
  val := M.val ⊗ N.val
  isSheaf := (CategoryTheory.Presheaf.isSheaf_of_iso_iff
    ((_root_.PresheafOfModules.toPresheaf X.ringCatSheaf.val).mapIso
      (tensorGlobalFramePresheafIso M N ω hω))).2 M.isSheaf

/-- The resulting isomorphism is an isomorphism of actual module sheaves. -/
def tensorGlobalFrameIso (ω : Γ(N, ⊤)) (hω : IsFrameOn ω ⊤) :
    tensorWithGlobalFrame M N ω hω ≅ M :=
  (fullyFaithfulToPresheafOfModules).preimageIso
    (tensorGlobalFramePresheafIso M N ω hω)

/-- On every original open, the tensor-sheaf sections identify with sections
of the first factor by the produced frame. -/
def tensorGlobalFrameSectionsEquiv (ω : Γ(N, ⊤)) (hω : IsFrameOn ω ⊤)
    (U : X.Opens) :
    Γ(tensorWithGlobalFrame M N ω hω, U) ≃ₗ[Γ(X, U)] Γ(M, U) :=
  ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso
    (tensorGlobalFrameIso M N ω hω)).toLinearEquiv

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.tensorWithGlobalFrame
#print axioms AlgebraicGeometry.Scheme.Modules.tensorGlobalFrameSectionsEquiv
