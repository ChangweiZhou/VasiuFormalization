-- Genuine bilinear products on all subopens
-- of a framed chart. No linear-Hom gluing is applied to bilinear domains.
import RequestProject.Vasiu.ModuleLocalHomFrame
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Bilinear

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules
variable {X : Scheme.{u}} {M N P : X.Modules} {U : X.Opens}

/-- Coordinate multiplication in three actual line frames is bilinear over
Γ(X,V), for every V lying over the SAME framed open U. -/
def framedLocalBilinearProduct
    (ξ : Γ(M,U)) (hξ : IsFrameOn ξ U)
    (ζ : Γ(N,U)) (hζ : IsFrameOn ζ U)
    (ω : Γ(P,U)) (hω : IsFrameOn ω U) (V : Over U) :
    Γ(M,V.left) →ₗ[Γ(X,V.left)] Γ(N,V.left) →ₗ[Γ(X,V.left)] Γ(P,V.left) :=
  ((LinearMap.mul Γ(X,V.left) Γ(X,V.left)).compl₁₂
    (frameSectionsEquiv ξ hξ V).symm.toLinearMap
    (frameSectionsEquiv ζ hζ V).symm.toLinearMap).compr₂
      (frameSectionsEquiv ω hω V).toLinearMap

@[simp] theorem framedLocalBilinearProduct_apply
    (ξ : Γ(M,U)) (hξ : IsFrameOn ξ U)
    (ζ : Γ(N,U)) (hζ : IsFrameOn ζ U)
    (ω : Γ(P,U)) (hω : IsFrameOn ω U) (V : Over U)
    (s : Γ(M,V.left)) (t : Γ(N,V.left)) :
    framedLocalBilinearProduct ξ hξ ζ hζ ω hω V s t =
      frameSectionsEquiv ω hω V
        ((frameSectionsEquiv ξ hξ V).symm s *
          (frameSectionsEquiv ζ hζ V).symm t) := rfl

/-- Literal coefficient readback, including multiplication of restricted
frames (take a=b=1). -/
theorem framedLocalBilinearProduct_frame_multiples
    (ξ : Γ(M,U)) (hξ : IsFrameOn ξ U)
    (ζ : Γ(N,U)) (hζ : IsFrameOn ζ U)
    (ω : Γ(P,U)) (hω : IsFrameOn ω U) (V : Over U)
    (a b : Γ(X,V.left)) :
    framedLocalBilinearProduct ξ hξ ζ hζ ω hω V
      (frameSectionsEquiv ξ hξ V a) (frameSectionsEquiv ζ hζ V b) =
        frameSectionsEquiv ω hω V (a*b) := by
  simp only [framedLocalBilinearProduct_apply,LinearEquiv.symm_apply_apply]

/-- Actual restriction naturality follows by target frame coordinates,
source frame-coordinate naturality, and multiplication of restricted scalars. -/
theorem framedLocalBilinearProduct_naturality
    (ξ : Γ(M,U)) (hξ : IsFrameOn ξ U)
    (ζ : Γ(N,U)) (hζ : IsFrameOn ζ U)
    (ω : Γ(P,U)) (hω : IsFrameOn ω U)
    {V W : Over U} (i : W ⟶ V) (s : Γ(M,V.left)) (t : Γ(N,V.left)) :
    P.presheaf.map i.left.op (framedLocalBilinearProduct ξ hξ ζ hζ ω hω V s t) =
      framedLocalBilinearProduct ξ hξ ζ hζ ω hω W
        (M.presheaf.map i.left.op s) (N.presheaf.map i.left.op t) := by
  apply (frameSectionsEquiv ω hω W).symm.injective
  rw [frameCoordinates_naturality ω hω i]
  simp only [framedLocalBilinearProduct_apply,LinearEquiv.symm_apply_apply,
    frameCoordinates_naturality,map_mul]

/-- The same equality on literal subordinate opens, without Over-carrier
identifications in downstream section gluing. -/
theorem framedLocalBilinearProduct_restrict
    (ξ : Γ(M,U)) (hξ : IsFrameOn ξ U)
    (ζ : Γ(N,U)) (hζ : IsFrameOn ζ U)
    (ω : Γ(P,U)) (hω : IsFrameOn ω U)
    {V W : X.Opens} (hWV : W ≤ V) (hVU : V ≤ U)
    (s : Γ(M,V)) (t : Γ(N,V)) :
    P.presheaf.map (homOfLE hWV).op
      (framedLocalBilinearProduct ξ hξ ζ hζ ω hω (Over.mk (homOfLE hVU)) s t) =
    framedLocalBilinearProduct ξ hξ ζ hζ ω hω
      (Over.mk (homOfLE (hWV.trans hVU)))
      (M.presheaf.map (homOfLE hWV).op s) (N.presheaf.map (homOfLE hWV).op t) :=
  framedLocalBilinearProduct_naturality ξ hξ ζ hζ ω hω
    (V := Over.mk (homOfLE hVU)) (W := Over.mk (homOfLE (hWV.trans hVU)))
    (Over.homMk (homOfLE hWV) (Subsingleton.elim _ _)) s t

end VasiuICM
#print axioms VasiuICM.framedLocalBilinearProduct_naturality
