import RequestProject.Vasiu.StalkParameterScalarCompatibility
import RequestProject.Vasiu.ProjectiveParameterNaturality
import RequestProject.Vasiu.GenericRestrictionExt

/-! Equality on the ORIGINAL stalk, retaining its supplied parameter. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem specMap_isDominant_of_injective
    {R S : CommRingCat.{u}} (j : R ⟶ S) (hj : Function.Injective j.hom) :
    IsDominant (Spec.map j) := by
  constructor
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical j.hom).mpr
  rw [(RingHom.injective_iff_ker_eq_bot j.hom).mp hj]
  exact bot_le

theorem stalk_projectiveParameter_alignment
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (x : X) (t : X.presheaf.stalk x)
    (g : X ⟶ ProjectiveLine.P1Proj K) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    X.fromSpecStalk (genericPoint X) ≫ g =
      ProjectiveLine.genericParameterMap K X.functionField
        (algebraMap (X.presheaf.stalk x) X.functionField t) →
    X.fromSpecStalk x ≫ g =
      ProjectiveLine.genericParameterMap K (X.presheaf.stalk x) t := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  intro hg
  let j := X.presheaf.stalkSpecializes (genericPoint_specializes x)
  letI : IsDominant (Spec.map j) := specMap_isDominant_of_injective j
    (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)
  letI : (ProjectiveLine.P1Proj K).IsSeparated := by
    constructor
    have h : IsSeparated (ProjectiveLine.p1Struct K ≫
      Limits.terminal.from (Spec (.of K))) := inferInstance
    simpa only [Limits.terminal.comp_from] using! h
  apply ext_of_isDominant (Spec.map j)
  rw [← Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hg]
  exact (ProjectiveLine.genericParameterMap_naturality K (X.presheaf.stalk x)
    X.functionField (stalkToFunctionFieldAlgHom K sX x) t).symm

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.stalk_projectiveParameter_alignment
