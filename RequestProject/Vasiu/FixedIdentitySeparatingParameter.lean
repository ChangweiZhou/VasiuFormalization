import RequestProject.Vasiu.AbelianIdentityFiniteParameter
import RequestProject.Vasiu.AbelianIdentityParameterSeparable
import RequestProject.Vasiu.DominantFunctionFieldFinite

/-! Strengthened fixed-parameter producer. The SAME supplied identity stalk t
is retained in both the generic and full-stalk equations, and the identity's
actual image at the rational origin is retained. Nonunit is derived from the
SAME maximal-ideal generator equation; no parameter/map is substituted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (ProjectiveLine.P1Proj K) := ProjectiveLine.p1_isIntegral K

theorem exists_fixed_identity_separating_parameter
    (s : Spec (.of K)) (t : A.carrier.presheaf.stalk (A.one s)) (ht : t ≠ 0)
    (htmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t}) :
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    letI : Algebra K A.carrier.functionField :=
      (Spec.preimage (A.carrier.fromSpecStalk (genericPoint A.carrier) ≫ A.hom)).hom.toAlgebra
    ∃ (g : A.carrier ⟶ ProjectiveLine.P1Proj K) (hf : IsFinite g) (hs : Surjective g),
      letI := hf
      letI := hs
      letI : Algebra (ProjectiveLine.P1Proj K).functionField A.carrier.functionField :=
        (dominantFunctionFieldMap g).hom.toAlgebra
      g ≫ ProjectiveLine.p1Struct K = A.hom ∧
      A.carrier.fromSpecStalk (genericPoint A.carrier) ≫ g =
        ProjectiveLine.genericParameterMap K A.carrier.functionField
          (algebraMap (A.carrier.presheaf.stalk (A.one s)) A.carrier.functionField t) ∧
      A.carrier.fromSpecStalk (A.one s) ≫ g =
        ProjectiveLine.genericParameterMap K (A.carrier.presheaf.stalk (A.one s)) t ∧
      g (A.one s) = ProjectiveLine.origin K ∧
      Module.Finite (ProjectiveLine.P1Proj K).functionField A.carrier.functionField ∧
      Algebra.IsSeparable (ProjectiveLine.P1Proj K).functionField A.carrier.functionField := by
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  letI : Algebra K A.carrier.functionField :=
    (Spec.preimage (A.carrier.fromSpecStalk (genericPoint A.carrier) ≫ A.hom)).hom.toAlgebra
  have hnu : ¬ IsUnit t := by
    apply (IsLocalRing.mem_maximalIdeal _).mp
    rw [htmax]
    exact Ideal.subset_span (Set.mem_singleton t)
  obtain ⟨g,hf,hs,hbase,hgeneric,halign,horigin⟩ :=
    A.exists_finite_surjective_identity_parameter s t ht hnu
  letI := hf
  letI := hs
  refine ⟨g,hf,hs,hbase,hgeneric,halign,horigin,
    finite_dominantFunctionFieldMap_finite g,?_⟩
  exact A.identity_parameter_generic_isSeparable s t htmax g hbase halign

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_fixed_identity_separating_parameter
