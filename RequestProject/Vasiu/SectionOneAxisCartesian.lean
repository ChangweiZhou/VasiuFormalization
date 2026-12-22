import RequestProject.Crystalline.GroupSchemeOver
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The actual right identity axis is the cartesian inverse image of the
identity section under the second projection. Range equality is derived
from the scheme pullback, not from naive product-coordinate point equality. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S : Scheme.{u}} (p : X ⟶ S) (e : S ⟶ X) (he : e ≫ p = 𝟙 S)

theorem sectionOneLift_isPullback :
    IsPullback (sectionOneLift p e he) p (pullback.snd p p) e := by
  have hfst : sectionOneLift p e he ≫ pullback.fst p p = 𝟙 X :=
    pullback.lift_fst _ _ _
  have hsnd : sectionOneLift p e he ≫ pullback.snd p p = p ≫ e :=
    pullback.lift_snd _ _ _
  have hcone (s : PullbackCone (pullback.snd p p) e) :
      s.fst ≫ pullback.fst p p ≫ p = s.snd := by
    have hc := congrArg (fun k => k ≫ p) s.condition
    calc
      _ = s.fst ≫ pullback.snd p p ≫ p := by rw [pullback.condition]
      _ = s.snd := by simpa only [Category.assoc,he,Category.comp_id] using! hc
  refine ⟨⟨hsnd⟩,⟨PullbackCone.IsLimit.mk _
    (fun s => s.fst ≫ pullback.fst p p) ?_ ?_ ?_⟩⟩
  · intro s
    apply pullback.hom_ext
    · simp only [Category.assoc,hfst,Category.comp_id]
    · simp only [Category.assoc,hsnd]
      calc
        _ = s.snd ≫ e := by simpa only [Category.assoc] using! congrArg (fun k => k ≫ e) (hcone s)
        _ = s.fst ≫ pullback.snd p p := s.condition.symm
  · intro s
    simpa only [Category.assoc] using! hcone s
  · intro s m h₁ h₂
    have hh := congrArg (fun k => k ≫ pullback.fst p p) h₁
    simpa only [Category.assoc,hfst,Category.comp_id] using! hh

theorem sectionOneLift_range :
    Set.range (sectionOneLift p e he) = (pullback.snd p p) ⁻¹' Set.range e := by
  simpa only [Set.preimage_univ,Set.image_univ] using!
    (Scheme.image_preimage_eq_of_isPullback (sectionOneLift_isPullback p e he).flip Set.univ)

end VasiuICM
#print axioms VasiuICM.sectionOneLift_isPullback
#print axioms VasiuICM.sectionOneLift_range
