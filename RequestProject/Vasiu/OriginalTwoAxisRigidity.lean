import RequestProject.Vasiu.OriginalIdentityGoodParameterOpen
import RequestProject.Vasiu.OriginalAllFibreConstantRigidity
import RequestProject.Vasiu.ConnectedFibreClopenSectionCoverage
import RequestProject.Vasiu.SectionOneAxisCartesian

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual two-axis rigidity for an original abelian curve. Both axes are
literal scheme morphisms. The good locus is clopen via the original family;
connected parameter fibres cover it, and local scheme rigidity glues the
final equality. No group law is assigned to a replacement carrier. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem twoAxis_eq_base_identity
    {Z : Scheme.{u}} (q : Z ⟶ S) (e : S ⟶ Z) [IsClosedImmersion e]
    (he : e ≫ q = 𝟙 S) (f : pullback A.hom A.hom ⟶ Z)
    (hf : f ≫ q = pullback.snd A.hom A.hom ≫ A.hom)
    (hleft : oneSectionLift A.hom A.one A.one_hom ≫ f = A.hom ≫ e)
    (hright : sectionOneLift A.hom A.one A.one_hom ≫ f = A.hom ≫ e) :
    f = pullback.snd A.hom A.hom ≫ A.hom ≫ e := by
  let B := A.baseChange A.hom
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom A.hom)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom A.hom inferInstance
  have hone : B.one = oneSectionLift A.hom A.one A.one_hom := by
    apply pullback.hom_ext
    · exact (A.baseChange_one_comp_fst A.hom).trans (pullback.lift_fst _ _ _).symm
    · exact (A.baseChange_one_comp_snd A.hom).trans (pullback.lift_snd _ _ _).symm
  have haxis : B.one ≫ f = A.hom ≫ e := by rw [hone]; exact hleft
  let E := relativeIdentityGoodParameterLocus B.hom f e
  have hEclosed : IsClosed E := relativeIdentityGoodParameterLocus_isClosed B.hom f e
  have hEopen : IsOpen E :=
    B.relativeIdentityGoodParameterLocus_isOpen f e q A.hom he hf haxis
  have hEone : Set.range A.one ⊆ E := by
    rintro y ⟨s,rfl⟩ x hx
    have hxrange : x ∈ Set.range (sectionOneLift A.hom A.one A.one_hom) := by
      rw [sectionOneLift_range]
      exact ⟨s,hx.symm⟩
    obtain ⟨a,ha⟩ := hxrange
    have hv : f (sectionOneLift A.hom A.one A.one_hom a) = e (A.hom a) :=
      congrArg (fun k : A.carrier ⟶ Z => k a) hright
    exact ⟨A.hom a,hv.symm.trans (congrArg f ha)⟩
  have hEall : E = Set.univ := A.clopen_eq_univ_of_contains_identity E ⟨hEclosed,hEopen⟩ hEone
  exact B.eq_base_identity_of_all_good_parameters f e q A.hom he hf haxis hEall

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.twoAxis_eq_base_identity
