import RequestProject.Vasiu.OriginalDivisorBaseOrderTensorSquare
import RequestProject.Vasiu.OriginalOrderOneFieldConstants

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The actual constant 1 is preserved by the SAME H0 comparison retained
in PositiveNativeH0Comparison, not by an independently chosen rank-one basis. -/
theorem exists_orderOne_nativeH0Comparison_unit_readback
    (g : T ⟶ S) (hc : PositiveNativeH0Comparison A g 0) :
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)]
        Γ((pushforward A.hom).obj (A.identityDivisorModule 1),⊤) ≃ₗ[Γ(T,⊤)]
        Γ((pushforward (A.baseChange g).hom).obj
          ((A.baseChange g).identityDivisorModule 1),⊤),
      ∀ d : Γ(T,⊤), E (d ⊗ₜ[Γ(S,⊤)] (A.identityDivisorBaseConstants 1 ⊤ 1)) =
        (A.baseChange g).identityDivisorBaseConstants 1 ⊤ d := by
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨J,hJ,E,hE⟩ := hc
  have hsource : (A.identityDivisorBaseConstants 1 ⊤ 1 :
      Γ(A.identityDivisorModule 1,⊤)) =
      Hom.app (A.unitToIdentityDivisor 1) ⊤ (1 : Γ(A.carrier,⊤)) := by
    change Hom.app (A.unitToIdentityDivisor 1) ⊤ (A.hom.app ⊤ 1) = _
    rw [map_one]
  have hpb : pullbackLocalSection f
      (Hom.app (A.unitToIdentityDivisor 1) ⊤ (1 : Γ(A.carrier,⊤))) =
      Hom.app (pullbackEffectiveMap f (A.identityDivisorModule 1)
        (A.unitToIdentityDivisor 1)) ⊤ (1 : Γ(B.carrier,⊤)) := by
    have hh := pullbackEffectiveMap_app_one f (A.identityDivisorModule 1)
      (A.unitToIdentityDivisor 1) ⊤ ⊤ (by simp)
    simpa only [Scheme.Hom.preimage_top,homOfLE_refl,op_id,
      ((Scheme.Modules.pullback f).obj (A.identityDivisorModule 1)).presheaf.map_id,
      ConcreteCategory.id_apply] using hh.symm
  refine ⟨E,?_⟩
  intro d
  rw [hE]
  change B.hom.appTop.hom d • Hom.app J.hom ⊤
      (pullbackLocalSection f (A.identityDivisorBaseConstants 1 ⊤ 1 :
        Γ(A.identityDivisorModule 1,⊤))) = _
  rw [hsource,hpb,hJ]
  change B.hom.appTop.hom d • Hom.app (B.unitToIdentityDivisor 1) ⊤ (1 : Γ(B.carrier,⊤)) =
    Hom.app (B.unitToIdentityDivisor 1) ⊤ (B.hom.app ⊤ d)
  rw [← Hom.app_smul]
  congr 1
  change B.hom.appTop.hom d * 1 = B.hom.app ⊤ d
  simp only [mul_one]
  rfl

/-- On an actual field fibre the pure actual unit gives a bijection from the
literal structural coefficient field, by the produced comparison and the
checked original order-one constants theorem. -/
theorem identityDivisor_orderOne_field_tensor_unit_bijective
    [SmoothOfRelativeDimension 1 A.hom]
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)
    (hc : PositiveNativeH0Comparison A g 0) :
    letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
      (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Function.Bijective (fun d : Γ(Spec (.of K),⊤) =>
      d ⊗ₜ[Γ(S,⊤)] (A.identityDivisorBaseConstants 1 ⊤ 1)) := by
  let B := A.baseChange g
  letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
    (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom g inferInstance
  obtain ⟨E,hE⟩ := A.exists_orderOne_nativeH0Comparison_unit_readback g hc
  have he : (fun d : Γ(Spec (.of K),⊤) =>
      E (d ⊗ₜ[Γ(S,⊤)] (A.identityDivisorBaseConstants 1 ⊤ 1))) =
      B.identityDivisorBaseConstants 1 ⊤ := funext hE
  have hb := B.identityDivisor_orderOne_field_constants_bijective
  rw [← he] at hb
  exact ⟨fun x y hxy => hb.1 (congrArg E hxy), fun z => by
    obtain ⟨d,hd⟩ := hb.2 (E z)
    exact ⟨d,E.injective hd⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_orderOne_nativeH0Comparison_unit_readback
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderOne_field_tensor_unit_bijective
