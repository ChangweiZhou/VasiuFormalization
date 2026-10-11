import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodGlobalDifferential
import RequestProject.Vasiu.GroupIdentityDifferentialLocalFrame

/-! # Differential frames on the whole family after shrinking the base

The identity frame is first produced from smoothness, then transported by
the constructed global comparison. Thus the trivialization is obtained on
the full inverse image of an affine base neighbourhood.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g) [SmoothOfRelativeDimension 1 g]

include LG

theorem exists_differentialFrame_over_affineBaseOpen (s : Spec (CommRingCat.of R)) :
    ∃ U : (Spec (CommRingCat.of R)).Opens, IsAffineOpen U ∧ s ∈ U ∧
      ∃ η : Γ(g.kaehler, g ⁻¹ᵁ U), Scheme.Modules.IsFrameOn η (g ⁻¹ᵁ U) := by
  obtain ⟨V, hsV, ξ, hξ⟩ := LG.exists_identityDifferentialLocalFrame s
  obtain ⟨_, ⟨U, hU, rfl⟩, hsU, hUV⟩ :=
    (Spec (CommRingCat.of R)).isBasis_affineOpens.exists_subset_of_mem_open hsV V.2
  let ξU := LG.identityDifferentials.presheaf.map (homOfLE hUV).op ξ
  have hξU : Scheme.Modules.IsFrameOn ξU U :=
    (hξ.map (homOfLE hUV)).mono hUV
  let η := LG.globalIdentityDifferentialComparisonIso.inv.app (g ⁻¹ᵁ U)
    (Scheme.Modules.pullbackLocalSection g ξU)
  refine ⟨U, hU, hsU, η, ?_⟩
  exact (hξU.pullbackLocalSection g).map_iso
    LG.globalIdentityDifferentialComparisonIso.symm

/-- The actual differential sheaf of the original family becomes the unit
module on the full inverse image of an affine base neighbourhood. -/
theorem exists_differentialTrivialization_over_affineBaseOpen
    (s : Spec (CommRingCat.of R)) :
    ∃ U : (Spec (CommRingCat.of R)).Opens, IsAffineOpen U ∧ s ∈ U ∧
      Nonempty ((SheafOfModules.unit ((g ⁻¹ᵁ U : G.Opens) : Scheme.{u}).ringCatSheaf :
        ((g ⁻¹ᵁ U : G.Opens) : Scheme.{u}).Modules) ≅
          (Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj g.kaehler) := by
  obtain ⟨U, hU, hsU, η, hη⟩ := LG.exists_differentialFrame_over_affineBaseOpen s
  obtain ⟨e, _⟩ :=
    AnthropicModuleFramePullback.exists_iso_of_isFrameOn_self (g ⁻¹ᵁ U) η hη
  exact ⟨U, hU, hsU, ⟨e⟩⟩

end GoodReductionJacobian.RelativeGroupLaw

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_differentialFrame_over_affineBaseOpen (s : Spec (CommRingCat.of R)) :
    ∃ U : (Spec (CommRingCat.of R)).Opens, IsAffineOpen U ∧ s ∈ U ∧
      ∃ η : Γ(A.hom.kaehler, A.hom ⁻¹ᵁ U),
        Scheme.Modules.IsFrameOn η (A.hom ⁻¹ᵁ U) :=
  A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.exists_differentialFrame_over_affineBaseOpen s

theorem exists_differentialTrivialization_over_affineBaseOpen
    (s : Spec (CommRingCat.of R)) :
    ∃ U : (Spec (CommRingCat.of R)).Opens, IsAffineOpen U ∧ s ∈ U ∧
      Nonempty ((SheafOfModules.unit ((A.hom ⁻¹ᵁ U : A.carrier.Opens) : Scheme.{u}).ringCatSheaf :
        ((A.hom ⁻¹ᵁ U : A.carrier.Opens) : Scheme.{u}).Modules) ≅
          (Scheme.Modules.pullback (A.hom ⁻¹ᵁ U).ι).obj A.hom.kaehler) :=
  A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.exists_differentialTrivialization_over_affineBaseOpen s

end VasiuICM.AbelianSchemeCore

#print axioms GoodReductionJacobian.RelativeGroupLaw.exists_differentialFrame_over_affineBaseOpen
#print axioms VasiuICM.AbelianSchemeCore.exists_differentialTrivialization_over_affineBaseOpen
