import RequestProject.Vasiu.DirectIteratedCartesianSectionComparison
import RequestProject.Vasiu.OriginalLocalMarkedPresentation
import RequestProject.Vasiu.OriginalNativeCoefficientRestrictionSections

/-! The direct-to-iterated Cartesian identification preserves the actual
zero section. This is proved before specializing any original stage family. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM.AbelianSchemeCore
variable {S T U : Scheme.{u}} (A : AbelianSchemeCore S)
  (a : T ⟶ S) (b : U ⟶ T) (c : U ⟶ S) (h : c = b ≫ a)

theorem directIteratedBaseChangeIso_origin :
    (A.baseChange c).one ≫ (directIteratedCartesianIso A.hom a b c h).hom =
      ((A.baseChange a).baseChange b).one := by
  have hp : (A.baseChange c).one ≫ pullback.fst A.hom c =
      b ≫ (A.baseChange a).one ≫ pullback.fst A.hom a := by
    rw [A.baseChange_one_comp_fst,A.baseChange_one_comp_fst,h,Category.assoc]
  exact (directIteratedCartesianIso_section A.hom a b c h
    (A.baseChange c).one (A.baseChange c).one_hom
    (A.baseChange a).one (A.baseChange a).one_hom hp).trans
      (sectionBaseChangeLift_originalOne (A.baseChange a) b)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.directIteratedBaseChangeIso_origin
