import RequestProject.Vasiu.PrincipalMapCertificateCoefficientStage
import RequestProject.Vasiu.CoefficientStageExtensionBijective
import RequestProject.Vasiu.FiniteCoefficientStageUpperBound

/-! One common stage retains all SAME piece maps and all already chosen
principal denominators, without fresh lifts during enlargement. -/
noncomputable section
universe u v
open scoped TensorProduct
namespace VasiuICM
variable {R0 R : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]

theorem coefficientStageMap_comp_apply
    {B : Type u} [CommRing B] [Algebra R0 B]
    {A D E : Subalgebra R0 R} (hAD : A ≤ D) (hDE : D ≤ E) (b : A ⊗[R0] B) :
    coefficientStageMap hDE (coefficientStageMap hAD b) =
      coefficientStageMap (hAD.trans hDE) b := by
  have hc : (coefficientStageMap (B := B) hDE).comp (coefficientStageMap hAD) =
      coefficientStageMap (hAD.trans hDE) := by
    apply Algebra.TensorProduct.ext'
    intro a x
    rfl
  exact DFunLike.congr_fun hc b

 theorem finite_family_principalCertificates_common_stage
    {ι : Type v} [Fintype ι] (B C : ι → Type u)
    [∀ i, CommRing (B i)] [∀ i, CommRing (C i)]
    [∀ i, Algebra R0 (B i)] [∀ i, Algebra R0 (C i)]
    (A : Subalgebra R0 R) (hA : A.FG)
    (f : ∀ i, A ⊗[R0] B i →ₐ[A] A ⊗[R0] C i)
    (b : ∀ i, A ⊗[R0] B i)
    (hi : ∀ i, ∃ (D : Subalgebra R0 R) (hAD : A ≤ D), D.FG ∧
      PrincipalMapCertificate (coefficientStageScalarMapExtension hAD (f i)).toRingHom
        (coefficientStageMap hAD (b i))) :
    ∃ (E : Subalgebra R0 R) (hAE : A ≤ E), E.FG ∧
      ∀ i, PrincipalMapCertificate (coefficientStageScalarMapExtension hAE (f i)).toRingHom
        (coefficientStageMap hAE (b i)) := by
  classical
  choose D hAD hD hc using hi
  obtain ⟨E,hAE,hE,hDE⟩ := finite_coefficient_stages_common_upper_bound A hA D hD
  refine ⟨E,hAE,hE,?_⟩
  intro i
  have hh := coefficientStageScalarMapExtension_principalCertificate (hDE i)
    (coefficientStageScalarMapExtension (hAD i) (f i))
    (coefficientStageMap (hAD i) (b i)) (hc i)
  rw [coefficientStageScalarMapExtension_trans,coefficientStageMap_comp_apply] at hh
  exact hh

end VasiuICM
#print axioms VasiuICM.coefficientStageMap_comp_apply
#print axioms VasiuICM.finite_family_principalCertificates_common_stage
