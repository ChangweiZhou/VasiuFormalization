import RequestProject.Vasiu.ProperTargetCurveExtension

/-! The actual generic stalk map factors through every nonempty open
immersion of an integral scheme. No chosen rational point is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension
variable {X U : Scheme.{u}} [IsIntegral X]
  (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U]

 theorem genericPoint_mem_openImmersion_range : genericPoint X ∈ Set.range j := by
  apply Scheme.Hom.mem_opensRange.mp
  apply ((genericPoint_spec X).mem_open_set_iff j.opensRange.isOpen).mpr
  obtain ⟨z⟩ := ‹Nonempty U›
  exact ⟨j z, Set.mem_univ _, Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩⟩

def genericPointLiftToNonemptyOpen : Spec X.functionField ⟶ U :=
  IsOpenImmersion.lift j (X.fromSpecStalk (genericPoint X)) (by
    rintro _ ⟨z,rfl⟩
    have hz : X.fromSpecStalk (genericPoint X) z ⤳ genericPoint X := by
      change X.fromSpecStalk (genericPoint X) z ∈ {y | y ⤳ genericPoint X}
      rw [← Scheme.range_fromSpecStalk]
      exact ⟨z,rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    exact hz.mem_open j.opensRange.isOpen
      (Scheme.Hom.mem_opensRange.mpr (genericPoint_mem_openImmersion_range j)))

@[reassoc] theorem genericPointLiftToNonemptyOpen_fac :
    genericPointLiftToNonemptyOpen j ≫ j = X.fromSpecStalk (genericPoint X) :=
  IsOpenImmersion.lift_fac _ _ _

end VasiuICM.RationalExtension
#print axioms VasiuICM.RationalExtension.genericPoint_mem_openImmersion_range
#print axioms VasiuICM.RationalExtension.genericPointLiftToNonemptyOpen_fac
