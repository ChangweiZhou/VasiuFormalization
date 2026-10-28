-- UNCOMPILED SOURCE-ONLY DRAFT. Effective-unit readback for the genuine
-- framed bilinear product on EVERY subordinate open, not only its chart.
import RequestProject.Vasiu.FramedLocalBilinearProduct
import RequestProject.Vasiu.RegularEquationPositiveFrame

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules
variable {X : Scheme.{u}} {M N P : X.Modules} {U : X.Opens}

theorem frameCoordinates_effective_unit_on_subopen
    (μ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (η : Γ(M,U)) (hη : IsFrameOn η U) (a : Γ(X,U))
    (hμ : Hom.app μ U (1 : Γ(X,U)) = a • η) (V : Over U) :
    (frameSectionsEquiv η hη V).symm (Hom.app μ V.left (1 : Γ(X,V.left))) =
      X.presheaf.map (homOfLE V.hom.le).op a := by
  let i : V.left ⟶ U := homOfLE V.hom.le
  have hres : (Scheme.Modules.presheaf
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)).map i.op
        (1 : Γ(X,U)) = (1 : Γ(X,V.left)) := by
    change X.presheaf.map i.op (1 : Γ(X,U)) = 1
    exact map_one _
  have hn := ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf μ).naturality i.op) (1 : Γ(X,U))
  change Hom.app μ V.left
      ((Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf : X.Modules)).map i.op
        (1 : Γ(X,U))) = M.presheaf.map i.op (Hom.app μ U (1 : Γ(X,U))) at hn
  rw [hres,hμ,M.map_smul] at hn
  have he : Hom.app μ V.left (1 : Γ(X,V.left)) =
      frameSectionsEquiv η hη V (X.presheaf.map i.op a) := hn
  rw [he,LinearEquiv.symm_apply_apply]
  rfl

/-- Multiplicative effective coefficients force the actual unit law on each
subopen. This uses no regularity and makes no tensor/sheaf Hom identification. -/
theorem framedLocalBilinearProduct_effective_unit
    (μ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (ν : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ N)
    (ρ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ P)
    (ξ : Γ(M,U)) (hξ : IsFrameOn ξ U)
    (ζ : Γ(N,U)) (hζ : IsFrameOn ζ U)
    (ω : Γ(P,U)) (hω : IsFrameOn ω U)
    (a b c : Γ(X,U))
    (hμ : Hom.app μ U (1 : Γ(X,U)) = a • ξ)
    (hν : Hom.app ν U (1 : Γ(X,U)) = b • ζ)
    (hρ : Hom.app ρ U (1 : Γ(X,U)) = c • ω)
    (hab : a*b=c) (V : Over U) :
    framedLocalBilinearProduct ξ hξ ζ hζ ω hω V
      (Hom.app μ V.left (1 : Γ(X,V.left)))
      (Hom.app ν V.left (1 : Γ(X,V.left))) =
        Hom.app ρ V.left (1 : Γ(X,V.left)) := by
  apply (frameSectionsEquiv ω hω V).symm.injective
  rw [framedLocalBilinearProduct_apply,LinearEquiv.symm_apply_apply]
  rw [frameCoordinates_effective_unit_on_subopen μ ξ hξ a hμ,
    frameCoordinates_effective_unit_on_subopen ν ζ hζ b hν,
    frameCoordinates_effective_unit_on_subopen ρ ω hω c hρ]
  exact ((X.presheaf.map (homOfLE V.hom.le).op).hom.map_mul a b).symm.trans
    (congrArg (X.presheaf.map (homOfLE V.hom.le).op) hab)

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Actual original divisor unit multiplication in chosen SAME-equation
frames, on every subopen of the Cartier chart. -/
theorem identityDivisor_framed_product_unit_on_subopen
    (m n : ℕ) (U : A.carrier.Opens) (t : Γ(A.carrier,U))
    (ξ : Γ(A.identityDivisorModule m,U)) (hξ : IsFrameOn ξ U)
    (ζ : Γ(A.identityDivisorModule n,U)) (hζ : IsFrameOn ζ U)
    (ω : Γ(A.identityDivisorModule (m+n),U)) (hω : IsFrameOn ω U)
    (hm : Hom.app (A.unitToIdentityDivisor m) U (1 : Γ(A.carrier,U)) = (t^m) • ξ)
    (hn : Hom.app (A.unitToIdentityDivisor n) U (1 : Γ(A.carrier,U)) = (t^n) • ζ)
    (hmn : Hom.app (A.unitToIdentityDivisor (m+n)) U (1 : Γ(A.carrier,U)) =
      (t^(m+n)) • ω) (V : Over U) :
    framedLocalBilinearProduct ξ hξ ζ hζ ω hω V
      (Hom.app (A.unitToIdentityDivisor m) V.left (1 : Γ(A.carrier,V.left)))
      (Hom.app (A.unitToIdentityDivisor n) V.left (1 : Γ(A.carrier,V.left))) =
    Hom.app (A.unitToIdentityDivisor (m+n)) V.left (1 : Γ(A.carrier,V.left)) :=
  framedLocalBilinearProduct_effective_unit
    (A.unitToIdentityDivisor m) (A.unitToIdentityDivisor n) (A.unitToIdentityDivisor (m+n))
    ξ hξ ζ hζ ω hω (t^m) (t^n) (t^(m+n)) hm hn hmn (pow_add t m n).symm V

/-- SAME-equation frames and their all-subopen unit law are produced, rather
than assumed, from the original affine Cartier equation. -/
theorem exists_identityDivisor_framed_product_unit
    (m n : ℕ) (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) :
    ∃ (ξ : Γ(A.identityDivisorModule m,U.1)) (hξ : IsFrameOn ξ U.1)
      (ζ : Γ(A.identityDivisorModule n,U.1)) (hζ : IsFrameOn ζ U.1)
      (ω : Γ(A.identityDivisorModule (m+n),U.1)) (hω : IsFrameOn ω U.1),
      ∀ V : Over U.1,
        framedLocalBilinearProduct ξ hξ ζ hζ ω hω V
          (Hom.app (A.unitToIdentityDivisor m) V.left (1 : Γ(A.carrier,V.left)))
          (Hom.app (A.unitToIdentityDivisor n) V.left (1 : Γ(A.carrier,V.left))) =
        Hom.app (A.unitToIdentityDivisor (m+n)) V.left (1 : Γ(A.carrier,V.left)) := by
  obtain ⟨ξ,hξ,hm⟩ := regularEquation_positiveFrame A.one.ker U t ht hI m
  obtain ⟨ζ,hζ,hn⟩ := regularEquation_positiveFrame A.one.ker U t ht hI n
  obtain ⟨ω,hω,hmn⟩ := regularEquation_positiveFrame A.one.ker U t ht hI (m+n)
  exact ⟨ξ,hξ,ζ,hζ,ω,hω,A.identityDivisor_framed_product_unit_on_subopen
    m n U.1 t ξ hξ ζ hζ ω hω hm hn hmn⟩

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_framed_product_unit
