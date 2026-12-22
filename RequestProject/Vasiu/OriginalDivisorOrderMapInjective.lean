import RequestProject.Vasiu.DualPrecomposeRegularInjective
import RequestProject.Vasiu.OriginalDivisorFiltrationFrameReadback
import RequestProject.Vasiu.IdentityIdealModuleFrames

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite nonZeroDivisors
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identityDivisorOrderMap_affine_injective {m n : ℕ} (h : m ≤ n)
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) :
    Function.Injective (Hom.app (A.identityDivisorOrderMap h) U.1) := by
  have hp (k : ℕ) : (A.one.ker ^ k).ideal U = Ideal.span {t^k} := by
    change (A.one.ker.ideal U)^k = _
    rw [hI,Ideal.span_singleton_pow]
  let ξ (k : ℕ) := (A.one.ker ^ k).regularEquationSection U (t^k) (hp k)
  have hξ (k : ℕ) : IsFrameOn (ξ k) U.1 :=
    (A.one.ker ^ k).isFrameOn_regularEquationSection U
      ((nonZeroDivisors Γ(A.carrier,U.1)).pow_mem ht k) (hp k)
  have hξimage (k : ℕ) : Hom.app (A.one.ker ^ k).toModulesι U.1 (ξ k) = t^k :=
    (A.one.ker ^ k).toModulesι_regularEquationSection U (t^k) (hp k)
  exact dual_precompose_app_injective_of_regular_frame
    (A.identityIdealPowerOrderMap h) U.1 (ξ m) (hξ m) (ξ n) (t^(n-m))
    ((nonZeroDivisors Γ(A.carrier,U.1)).pow_mem ht (n-m))
    (A.identityIdealPowerOrderMap_frame h U t (ξ m) (ξ n) (hξimage m) (hξimage n))

variable [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisorOrderMap_app_injective {m n : ℕ} (h : m ≤ n)
    (U : A.carrier.Opens) : Function.Injective (Hom.app (A.identityDivisorOrderMap h) U) := by
  apply moduleHom_app_injective_of_affine_neighborhoods
  intro Z x hx
  obtain ⟨W,hxW,t,ht,hIW,ξ,hξ,hξim⟩ := A.identity_ideal_power_module_localFrame 1 x
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,hsub⟩ :=
    A.carrier.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ Z ⊓ W.1 from ⟨hx,hxW⟩) (Z ⊓ W.1).isOpen
  have hVZ : V ≤ Z := hsub.trans inf_le_left
  have hVW : V ≤ W.1 := hsub.trans inf_le_right
  let V' : A.carrier.affineOpens := ⟨V,hV⟩
  let ρ := (A.carrier.presheaf.map (homOfLE hVW).op).hom
  have htV : ρ t ∈ nonZeroDivisors Γ(A.carrier,V) :=
    affineRestriction_mem_nonZeroDivisors W V' hVW ht
  have hIV : A.one.ker.ideal V' = Ideal.span {ρ t} := by
    rw [← A.one.ker.map_ideal (U := V') (V := W) hVW,hIW,
      Ideal.map_span,Set.image_singleton]
    rfl
  exact ⟨V',hxV,hVZ,A.identityDivisorOrderMap_affine_injective h V' (ρ t) htV hIV⟩

/-- Monicity of the actual all-order pole-filtration map on the original family. -/
theorem identityDivisorOrderMap_mono {m n : ℕ} (h : m ≤ n) :
    Mono (A.identityDivisorOrderMap h) :=
  moduleHom_mono_of_app_injective _ (A.identityDivisorOrderMap_app_injective h)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOrderMap_affine_injective
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOrderMap_mono
