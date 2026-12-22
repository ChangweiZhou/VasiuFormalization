import RequestProject.Vasiu.ModuleBilinearSectionGluing
import RequestProject.Vasiu.FramedBilinearEffectiveUnit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- Package the proven all-subopen coordinate product and its restriction
law as precisely the local bilinear data needed by section gluing. -/
def framedLocalBilinearMap {X : Scheme.{u}} {M N P : X.Modules} {U : X.Opens}
    (ξ : Γ(M,U)) (hξ : IsFrameOn ξ U)
    (ζ : Γ(N,U)) (hζ : IsFrameOn ζ U)
    (ω : Γ(P,U)) (hω : IsFrameOn ω U) : LocalBilinearMap M N P U where
  app W hW := framedLocalBilinearProduct ξ hξ ζ hζ ω hω (Over.mk (homOfLE hW))
  naturality hAB hBU s t :=
    framedLocalBilinearProduct_restrict ξ hξ ζ hζ ω hω hAB hBU s t

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem exists_identityDivisor_bilinear_chart
    (m n : ℕ) (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) :
    ∃ F : LocalBilinearMap (A.identityDivisorModule m) (A.identityDivisorModule n)
        (A.identityDivisorModule (m+n)) U.1,
      ∀ (W : A.carrier.Opens) (hW : W ≤ U.1),
        F.app W hW
          (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W)))
          (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))) =
        Hom.app (A.unitToIdentityDivisor (m+n)) W (1 : Γ(A.carrier,W)) := by
  obtain ⟨ξ,hξ,ζ,hζ,ω,hω,hunit⟩ :=
    A.exists_identityDivisor_framed_product_unit m n U t ht hI
  exact ⟨framedLocalBilinearMap ξ hξ ζ hζ ω hω,
    fun W hW => hunit (Over.mk (homOfLE hW))⟩

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_bilinear_chart
