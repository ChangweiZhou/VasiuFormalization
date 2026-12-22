-- Cancellation after a regular effective
-- section, through actual source and target frame coordinates.
import RequestProject.Vasiu.ModuleFramePrincipalParts
import Mathlib.Algebra.Ring.NonZeroDivisors

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

/-- A map between rank-one modules is determined by its value on a regular
multiple of a frame. No pullback of a monomorphism is presumed. -/
theorem linearMap_eq_of_regular_frame_value
    {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    (eM : R ≃ₗ[R] M) (eN : R ≃ₗ[R] N)
    (t : R) (ht : t ∈ nonZeroDivisors R) (f g : M →ₗ[R] N)
    (h : f (t • eM 1) = g (t • eM 1)) : f = g := by
  have hgen : f (eM 1) = g (eM 1) := by
    apply eN.symm.injective
    apply (isRegular_iff_mem_nonZeroDivisors.mpr ht).left
    have hh := congrArg eN.symm h
    simpa only [map_smul,smul_eq_mul] using! hh
  apply LinearMap.ext
  intro x
  obtain ⟨r,rfl⟩ := eM.surjective x
  have he : eM r = r • eM 1 := by
    simpa only [smul_eq_mul,mul_one] using! eM.map_smul r (1 : R)
  rw [he,map_smul,map_smul,hgen]

open Scheme.Modules
/-- Literal affine/open-section cancellation using existing IsFrameOn data.
The coefficient ring is Γ(X,U), not an silently substituted base ring. -/
theorem moduleHom_app_eq_of_regular_frame_value
    {X : Scheme.{u}} {M N : X.Modules} (φ ψ : M ⟶ N)
    (U : X.Opens) (η : Γ(M,U)) (hη : IsFrameOn η U)
    (ζ : Γ(N,U)) (hζ : IsFrameOn ζ U)
    (t : Γ(X,U)) (ht : t ∈ nonZeroDivisors Γ(X,U))
    (h : Hom.app φ U (t • η) = Hom.app ψ U (t • η)) :
    Hom.app φ U = Hom.app ψ U := by
  have hlin := linearMap_eq_of_regular_frame_value
    (frameSelfEquiv η hη) (frameSelfEquiv ζ hζ) t ht
    (φ.val.app (op U)).hom (ψ.val.app (op U)).hom
    (by
      change Hom.app φ U (t • ((1 : Γ(X,U)) • η)) =
        Hom.app ψ U (t • ((1 : Γ(X,U)) • η))
      simpa only [one_smul] using! h)
  ext x
  exact LinearMap.congr_fun hlin x

/-- A common effective unit square supplies exactly the section equality
needed by regular-frame cancellation. -/
theorem moduleHom_app_eq_of_effective_unit_comp
    {X : Scheme.{u}} {M N : X.Modules}
    (uM : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (φ ψ : M ⟶ N) (he : uM ≫ φ = uM ≫ ψ)
    (U : X.Opens) (η : Γ(M,U)) (hη : IsFrameOn η U)
    (ζ : Γ(N,U)) (hζ : IsFrameOn ζ U)
    (t : Γ(X,U)) (ht : t ∈ nonZeroDivisors Γ(X,U))
    (hu : Hom.app uM U (1 : Γ(X,U)) = t • η) :
    Hom.app φ U = Hom.app ψ U := by
  apply moduleHom_app_eq_of_regular_frame_value φ ψ U η hη ζ hζ t ht
  have hh := congrArg (fun k : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ N => Hom.app k U (1 : Γ(X,U))) he
  change Hom.app φ U (Hom.app uM U (1 : Γ(X,U))) =
    Hom.app ψ U (Hom.app uM U (1 : Γ(X,U))) at hh
  simpa only [hu] using! hh

end VasiuICM
#print axioms VasiuICM.moduleHom_app_eq_of_effective_unit_comp
