import RequestProject.Vasiu.OriginalBaseChangeIdentitySquare
import RequestProject.Vasiu.OriginalIdentityComplementFractions
import Mathlib.AlgebraicGeometry.PullbackCarrier

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S) (g : T ⟶ S)

/-- The actual identity-section square, for the original base-changed family. -/
theorem baseChange_identity_isPullback :
    IsPullback (A.baseChange g).one g (pullback.fst A.hom g) A.one := by
  refine ⟨⟨A.baseChange_one_comp_fst g⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ pullback.snd A.hom g) ?_ ?_ ?_⟩⟩
  · intro s
    apply pullback.hom_ext
    · simp only [Category.assoc,A.baseChange_one_comp_fst]
      have hc := congrArg (fun k => k ≫ A.hom) s.condition
      have hh : s.fst ≫ pullback.snd A.hom g ≫ g = s.snd := by
        simpa only [Category.assoc,pullback.condition,
          A.toCommGroupSchemeOver.one_hom,Category.comp_id] using hc
      have hh' := congrArg (fun k => k ≫ A.one) hh
      calc
        s.fst ≫ pullback.snd A.hom g ≫ g ≫ A.one = s.snd ≫ A.one := by
          simpa only [Category.assoc] using! hh'
        _ = s.fst ≫ pullback.fst A.hom g := s.condition.symm
    · simp only [Category.assoc,A.baseChange_one_comp_snd,Category.comp_id]
  · intro s
    have hc := congrArg (fun k => k ≫ A.hom) s.condition
    simpa only [Category.assoc,pullback.condition,
      A.toCommGroupSchemeOver.one_hom,Category.comp_id] using hc
  · intro s m h₁ h₂
    have hh := congrArg (fun k => k ≫ pullback.snd A.hom g) h₁
    simpa only [Category.assoc,A.baseChange_one_comp_snd,Category.comp_id] using! hh

/-- Literal inverse image of the original identity complement, with no
identification of independently chosen model curves. -/
theorem identityComplement_baseChange :
    (pullback.fst A.hom g) ⁻¹ᵁ A.identityComplement =
      (A.baseChange g).identityComplement := by
  have hr : Set.range (A.baseChange g).one.base =
      (pullback.fst A.hom g).base ⁻¹' Set.range A.one.base := by
    simpa only [Set.preimage_univ,Set.image_univ] using!
      (Scheme.image_preimage_eq_of_isPullback (A.baseChange_identity_isPullback g).flip Set.univ)
  ext x
  change (¬ (pullback.fst A.hom g).base x ∈ Set.range A.one.base) ↔
    x ∉ Set.range (A.baseChange g).one.base
  rw [hr]
  rfl

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_baseChange
