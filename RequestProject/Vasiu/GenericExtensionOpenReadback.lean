import RequestProject.Vasiu.GenericPointLiftToNonemptyOpen

/-! A global generic extension agrees with a genuine local formula whenever
the two actual generic restrictions agree. The local map is not defined by
the extension; its compatibility remains an explicit algebraic obligation. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension
variable {X U Y : Scheme.{u}} [IsIntegral X] [Y.IsSeparated]
  (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U]

 theorem genericPointLiftToNonemptyOpen_isDominant :
    IsDominant (genericPointLiftToNonemptyOpen j) := by
  letI : IsDominant (genericPointLiftToNonemptyOpen j ≫ j) := by
    rw [genericPointLiftToNonemptyOpen_fac]
    exact isDominant_fromSpecStalk_generic X
  exact IsDominant.of_comp_of_isOpenImmersion (genericPointLiftToNonemptyOpen j) j

theorem global_extension_open_readback
    (g : X ⟶ Y) (l : U ⟶ Y)
    (h : X.fromSpecStalk (genericPoint X) ≫ g = genericPointLiftToNonemptyOpen j ≫ l) :
    j ≫ g = l := by
  letI : IsIntegral U := isIntegral_of_isOpenImmersion j
  letI := genericPointLiftToNonemptyOpen_isDominant j
  apply ext_of_isDominant (genericPointLiftToNonemptyOpen j)
  rw [← Category.assoc, genericPointLiftToNonemptyOpen_fac]
  exact h

theorem global_extension_section_readback
    (g : X ⟶ Y) (l : U ⟶ Y)
    (h : X.fromSpecStalk (genericPoint X) ≫ g = genericPointLiftToNonemptyOpen j ≫ l)
    {T : Scheme.{u}} (s : T ⟶ U) (a : T ⟶ X) (b : T ⟶ Y)
    (ha : s ≫ j = a) (hb : s ≫ l = b) : a ≫ g = b := by
  rw [← ha, Category.assoc, global_extension_open_readback j g l h, hb]

end VasiuICM.RationalExtension
#print axioms VasiuICM.RationalExtension.genericPointLiftToNonemptyOpen_isDominant
#print axioms VasiuICM.RationalExtension.global_extension_open_readback
#print axioms VasiuICM.RationalExtension.global_extension_section_readback
