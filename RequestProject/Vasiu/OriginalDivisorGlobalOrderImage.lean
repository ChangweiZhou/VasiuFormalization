import RequestProject.Vasiu.ModuleSectionImageGluing
import RequestProject.Vasiu.OriginalDivisorOrderOffIdentity

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- A lower-order lift on an identity neighborhood extends over the entire
base preimage: off the identity the actual order map is invertible, and
injectivity makes the two lifts glue. No H1 vanishing is needed. -/
theorem identityDivisor_order_image_iff_identity_chart
    {m n : ℕ} (h : m ≤ n) (V : S.Opens) (U : A.carrier.Opens)
    (hUV : U ≤ A.hom ⁻¹ᵁ V) (hpre : A.one ⁻¹ᵁ U = V)
    (s : Γ(A.identityDivisorModule n,A.hom ⁻¹ᵁ V)) :
    (∃ a : Γ(A.identityDivisorModule m,A.hom ⁻¹ᵁ V),
      Hom.app (A.identityDivisorOrderMap h) (A.hom ⁻¹ᵁ V) a = s) ↔
    (∃ a : Γ(A.identityDivisorModule m,U),
      Hom.app (A.identityDivisorOrderMap h) U a =
        (A.identityDivisorModule n).presheaf.map (homOfLE hUV).op s) := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨(A.identityDivisorModule m).presheaf.map (homOfLE hUV).op a,?_⟩
    exact ConcreteCategory.congr_hom
      ((Hom.mapPresheaf (A.identityDivisorOrderMap h)).naturality (homOfLE hUV).op) a
  · intro hlocal
    letI : IsClosedImmersion (A.one ≫ A.hom) := by
      rw [A.toCommGroupSchemeOver.one_hom]
      infer_instance
    letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
    let C : A.carrier.Opens :=
      ⟨(Set.range A.one.base)ᶜ,A.one.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    let W : A.carrier.Opens := (A.hom ⁻¹ᵁ V) ⊓ C
    have hcover : A.hom ⁻¹ᵁ V ≤ U ⊔ W := by
      intro x hx
      by_cases he : x ∈ Set.range A.one.base
      · obtain ⟨z,rfl⟩ := he
        left
        have hz : z ∈ A.one ⁻¹ᵁ (A.hom ⁻¹ᵁ V) := hx
        rw [← Scheme.Hom.comp_preimage,A.toCommGroupSchemeOver.one_hom,
          Scheme.Hom.id_preimage] at hz
        have hu : z ∈ A.one ⁻¹ᵁ U := by rwa [hpre]
        exact hu
      · exact Or.inr ⟨hx,he⟩
    let cover : Bool → A.carrier.Opens := fun b => if b then W else U
    have hle : ∀ b, cover b ≤ A.hom ⁻¹ᵁ V := by
      intro b
      cases b
      · exact hUV
      · exact inf_le_left
    have hcov : A.hom ⁻¹ᵁ V ≤ ⨆ b, cover b := by
      intro x hx
      rcases hcover hx with hu | hw
      · exact Opens.mem_iSup.mpr ⟨false,hu⟩
      · exact Opens.mem_iSup.mpr ⟨true,hw⟩
    apply section_mem_range_of_cover (A.identityDivisorOrderMap h)
      (A.identityDivisorOrderMap_app_injective h) cover (A.hom ⁻¹ᵁ V) hle hcov s
    intro b
    cases b
    · exact hlocal
    · exact (A.identityDivisorOrderMap_app_bijective_off_identity h W
        (fun x hx => hx.2)).2 _


end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_order_image_iff_identity_chart
