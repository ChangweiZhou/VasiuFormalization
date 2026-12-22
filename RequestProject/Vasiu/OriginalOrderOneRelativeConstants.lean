import RequestProject.Vasiu.ActualFieldCokernelZero
import RequestProject.Vasiu.OriginalOrderOneTensorUnitReadback
import RequestProject.Vasiu.AbelianSchemeNoetherianGlobalSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The literal tensor of the actual constants map is bijective on every
field fibre; the source tensor is normalized by native rid. -/
theorem identityDivisor_orderOne_field_baseChange_constants_bijective
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)
    (hc : PositiveNativeH0Comparison A g 0) :
    letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
      (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Function.Bijective ((A.identityDivisorBaseConstants 1 ⊤).baseChange
      Γ(Spec (.of K),⊤)) := by
  let R := Γ(S,⊤)
  let D := Γ(Spec (.of K),⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  let f := A.identityDivisorBaseConstants 1 ⊤
  let E := TensorProduct.AlgebraTensorModule.rid R D D
  have hb := A.identityDivisor_orderOne_field_tensor_unit_bijective g hc
  have hh (d : D) : f.baseChange D (E.symm d) = d ⊗ₜ[R] f 1 := by
    rw [TensorProduct.AlgebraTensorModule.rid_symm_apply,LinearMap.baseChange_tmul]
  constructor
  · intro x y hxy
    apply E.injective
    apply hb.1
    change E x ⊗ₜ[R] f 1 = E y ⊗ₜ[R] f 1
    rw [← hh,← hh,E.symm_apply_apply,E.symm_apply_apply]
    exact hxy
  · intro z
    obtain ⟨d,hd⟩ := hb.2 z
    exact ⟨E.symm d,(hh d).trans hd⟩

/-- The actual section 1, not an arbitrary basis element, trivializes H0(O(e))
on the original affine noetherian family once its produced finite/projective
sections and actual field comparisons are supplied. -/
theorem identityDivisor_orderOne_relative_constants_bijective
    [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
    [Module.Finite Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule 1),⊤)]
    [Module.Projective Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule 1),⊤)]
    (hc : ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S),
      PositiveNativeH0Comparison A g 0) :
    Function.Bijective (A.identityDivisorBaseConstants 1 ⊤) := by
  let R := Γ(S,⊤)
  let M := Γ((pushforward A.hom).obj (A.identityDivisorModule 1),⊤)
  let f := A.identityDivisorBaseConstants 1 ⊤
  have hfield := fun (K : Type u) [Field K] (g : Spec (.of K) ⟶ S) =>
    A.identityDivisor_orderOne_field_baseChange_constants_bijective g (hc K g)
  letI : Module.Flat R (M ⧸ LinearMap.range f) := by
    apply flat_cokernel_of_actual_field_maps S f
    intro K _ g
    let D := Γ(Spec (.of K),⊤)
    letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    intro x y hxy
    apply (TensorProduct.comm R R D).injective
    apply (hfield K g).1
    change f.lTensor D ((TensorProduct.comm R R D) x) =
      f.lTensor D ((TensorProduct.comm R R D) y)
    rw [LinearMap.lTensor_comm,LinearMap.lTensor_comm,hxy]
  have hs : Function.Surjective f :=
    surjective_of_actual_field_baseChange_surjective S f
      (fun K _ g => (hfield K g).2)
  refine ⟨?_,hs⟩
  intro x y hxy
  apply A.appTop_bijective_of_noetherian_affine_base.1
  apply A.unitToIdentityDivisor_app_injective 1 ⊤
  exact hxy

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderOne_relative_constants_bijective
