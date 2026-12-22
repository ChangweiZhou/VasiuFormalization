import RequestProject.Vasiu.OriginalDivisorNativeLeadingCoefficient
import RequestProject.Vasiu.IdentityDivisorOffIdentityFrame
import RequestProject.Vasiu.FramedSectionBasis
import RequestProject.Vasiu.ModuleLocalHomGluing

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual two-section frame cover, not a projective embedding theorem.
A leading-one section frames near the whole identity; the actual effective
unit frames on its complement. The leading coefficient uses the original
identity augmentation and original ideal-dual evaluation. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identityDivisor_two_section_frame_cover
    (n : ℕ) (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (ξ : Γ((A.one.ker ^ n).toModules,U.1)) (hξ : IsFrameOn ξ U.1)
    (y : Γ(A.identityDivisorModule n,⊤))
    (hy : IdentityChart.augmentationRingHom A.one U ⟨⊤,isAffineOpen_top S⟩ hpre
      (A.identityDivisorFrameCoefficient n U.1 ξ
        ((A.identityDivisorModule n).presheaf.map (homOfLE le_top).op y)) = 1) :
    ∃ (D : A.carrier.affineOpens) (C : A.carrier.Opens),
      D.1 ≤ U.1 ∧ A.one ⁻¹ᵁ D.1 = ⊤ ∧ D.1 ⊔ C = ⊤ ∧
      (∀ x ∈ C, x ∉ Set.range A.one.base) ∧
      IsFrameOn ((A.identityDivisorModule n).presheaf.map
        (homOfLE (show D.1 ≤ ⊤ from le_top)).op y) D.1 ∧
      IsFrameOn (Hom.app (A.unitToIdentityDivisor n) C (1 : Γ(A.carrier,C))) C := by
  classical
  let M := A.identityDivisorModule n
  let yU : Γ(M,U.1) := M.presheaf.map (homOfLE le_top).op y
  let c : Γ(A.carrier,U.1) := A.identityDivisorFrameCoefficient n U.1 ξ yU
  let η := dualFrame ξ hξ
  have hη : IsFrameOn η U.1 := isFrameOn_dualFrame ξ hξ
  have hyU : yU = c • η := by
    apply dual_eval_frame_injective ξ hξ
    change c = (show Γ(A.carrier,U.1) from localHomEval (c • η) ξ)
    symm
    calc
      _ = c * (show Γ(A.carrier,U.1) from localHomEval η ξ) :=
        localHomEval_smul c η ξ
      _ = c * 1 := congrArg (fun v : Γ(A.carrier,U.1) => c*v)
        (dualFrame_eval_frame ξ hξ)
      _ = c := mul_one c
  let D : A.carrier.affineOpens := ⟨A.carrier.basicOpen c,U.2.basicOpen c⟩
  have hDU : D.1 ≤ U.1 := A.carrier.basicOpen_le c
  have he : A.one.app U.1 c = (1 : Γ(S,A.one ⁻¹ᵁ U.1)) := by
    apply (ConcreteCategory.bijective_of_isIso
      (S.presheaf.map (eqToHom hpre.symm).op)).1
    change IdentityChart.augmentationRingHom A.one U ⟨⊤,isAffineOpen_top S⟩ hpre c =
      S.presheaf.map (eqToHom hpre.symm).op (1 : Γ(S,A.one ⁻¹ᵁ U.1))
    rw [map_one]
    exact hy
  have hDpre : A.one ⁻¹ᵁ D.1 = ⊤ := by
    change A.one ⁻¹ᵁ A.carrier.basicOpen c = ⊤
    rw [Scheme.Hom.preimage_basicOpen,he,Scheme.basicOpen_one,hpre]
  have hyD : IsFrameOn (M.presheaf.map (homOfLE (show D.1 ≤ ⊤ from le_top)).op y) D.1 := by
    have hres : M.presheaf.map (homOfLE hDU).op yU =
        M.presheaf.map (homOfLE (show D.1 ≤ ⊤ from le_top)).op y :=
      ModuleLocalGlue.res_comp M hDU le_top y
    rw [← hres,hyU,M.map_smul]
    exact isFrameOn_smul_of_isUnit ((hη.map (homOfLE hDU)).mono hDU)
      (RingedSpace.isUnit_res_basicOpen _ c)
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  let C : A.carrier.Opens :=
    ⟨(Set.range A.one.base)ᶜ,A.one.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hC : ∀ x ∈ C, x ∉ Set.range A.one.base := fun _ hx => hx
  have hcov : D.1 ⊔ C = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ Set.range A.one.base
    · obtain ⟨s,rfl⟩ := hx
      left
      have hs : s ∈ A.one ⁻¹ᵁ D.1 := by rw [hDpre]; trivial
      exact hs
    · exact Or.inr hx
  exact ⟨D,C,hDU,hDpre,hcov,hC,hyD,
    A.identityDivisor_unit_section_frame_off_identity n C hC⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_two_section_frame_cover
