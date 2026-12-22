-- Actual framed products package as local
-- bilinear data, and unit normalization forces equality on ARBITRARY overlaps
-- by affine Cartier refinement and target sheaf separatedness.
import RequestProject.Vasiu.ModuleBilinearSectionGluing
import RequestProject.Vasiu.OriginalDivisorBilinearChart
import RequestProject.Vasiu.OriginalDivisorLocalMultiplicationUnique
import RequestProject.Vasiu.OriginalDivisorOrderMapInjective

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Actual normalized products agree on every overlap open, even when that
open is not affine. No relation between their chosen equations is assumed. -/
theorem identityDivisor_localBilinearMaps_compatible
    [SmoothOfRelativeDimension 1 A.hom] (m n : ℕ) {U V : A.carrier.Opens}
    (μ : LocalBilinearMap (A.identityDivisorModule m) (A.identityDivisorModule n)
      (A.identityDivisorModule (m+n)) U)
    (ν : LocalBilinearMap (A.identityDivisorModule m) (A.identityDivisorModule n)
      (A.identityDivisorModule (m+n)) V)
    (hμ : ∀ (W : A.carrier.Opens) (hW : W ≤ U),
      μ.app W hW (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W)))
        (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))) =
      Hom.app (A.unitToIdentityDivisor (m+n)) W (1 : Γ(A.carrier,W)))
    (hν : ∀ (W : A.carrier.Opens) (hW : W ≤ V),
      ν.app W hW (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W)))
        (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))) =
      Hom.app (A.unitToIdentityDivisor (m+n)) W (1 : Γ(A.carrier,W)))
    (W : A.carrier.Opens) (hWU : W ≤ U) (hWV : W ≤ V)
    (s : Γ(A.identityDivisorModule m,W)) (z : Γ(A.identityDivisorModule n,W)) :
    μ.app W hWU s z = ν.app W hWV s z := by
  apply TopCat.Presheaf.IsSheaf.section_ext (A.identityDivisorModule (m+n)).isSheaf
  intro x hx
  obtain ⟨O,hxO,t,ht,hIO,ξ,hξ,hξim⟩ := A.identity_ideal_power_module_localFrame 1 x
  obtain ⟨_,⟨Z,hZ,rfl⟩,hxZ,hsub⟩ :=
    A.carrier.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ W ⊓ O.1 from ⟨hx,hxO⟩) (W ⊓ O.1).isOpen
  have hZW : Z ≤ W := hsub.trans inf_le_left
  have hZO : Z ≤ O.1 := hsub.trans inf_le_right
  let Z' : A.carrier.affineOpens := ⟨Z,hZ⟩
  let ρ := (A.carrier.presheaf.map (homOfLE hZO).op).hom
  have htZ : ρ t ∈ nonZeroDivisors Γ(A.carrier,Z) :=
    affineRestriction_mem_nonZeroDivisors O Z' hZO ht
  have hIZ : A.one.ker.ideal Z' = Ideal.span {ρ t} := by
    rw [← A.one.ker.map_ideal (U := Z') (V := O) hZO,hIO,
      Ideal.map_span,Set.image_singleton]
    rfl
  have he := A.identityDivisor_local_bilinear_product_unique m n Z' (ρ t) htZ hIZ
    (μ.app Z (hZW.trans hWU)) (ν.app Z (hZW.trans hWV))
    (hμ Z (hZW.trans hWU)) (hν Z (hZW.trans hWV))
  refine ⟨Z,hZW,hxZ,?_⟩
  rw [μ.naturality,ν.naturality,he]

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_localBilinearMaps_compatible
