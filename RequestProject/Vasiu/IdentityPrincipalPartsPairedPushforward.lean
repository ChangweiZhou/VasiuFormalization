import RequestProject.Vasiu.IdentityPrincipalPartsPairedReadback
import RequestProject.Vasiu.IdentityPrincipalPartsWholePreimage
import RequestProject.Vasiu.ModulePushforwardChartRestriction
import RequestProject.Vasiu.PrincipalAugmentationWeightedResidue

/-! Actual pushforward principal-parts readback with the paired ideal/divisor
frames retained. The named weighted jet residue is applied to this actual
quotient image; no whole-chart generator or replacement coefficient ring. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem identityPrincipalParts_paired_pushforward_readback
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (τ : Γ(A.carrier,U.1)) (hτ : τ ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hIdeal : A.one.ker.ideal U = Ideal.span {τ}) (n : ℕ) :
    letI := IdentityChart.coefficientAlgebra A.hom U V hUV
    let σ := IdentityChart.augmentation A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre
    ∃ ξ : Γ((A.one.ker ^ n).toModules,U.1),
      Scheme.Modules.IsFrameOn ξ U.1 ∧
      Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι U.1 ξ = τ ^ n ∧
      ∃ η : Γ(A.identityDivisorModule n,U.1),
        Scheme.Modules.IsFrameOn η U.1 ∧
        Scheme.Modules.localHomEval η ξ = (1 : Γ(A.carrier,U.1)) ∧
        Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1
          (1 : Γ(A.carrier,U.1)) = (τ ^ n) • η ∧
        ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
            (A.identityPrincipalPartsModule n),V.1) ≃ₗ[Γ(S,V.1)]
            (Γ(A.carrier,U.1) ⧸ (RingHom.ker σ.toRingHom) ^ n),
          ∀ z : Γ((Scheme.Modules.pushforward A.hom).obj
              (A.identityPrincipalPartsModule n),V.1),
            ∀ a : Γ(A.identityDivisorModule n,U.1),
              Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 a =
                (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hUV).op z →
              E z = Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n)
                (Scheme.Modules.localHomEval a ξ) := by
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  letI : Module Γ(S,V.1) Γ(A.identityPrincipalPartsModule n,U.1) :=
    Module.compHom _ (algebraMap Γ(S,V.1) Γ(A.carrier,U.1))
  letI : IsScalarTower Γ(S,V.1) Γ(A.carrier,U.1)
      Γ(A.identityPrincipalPartsModule n,U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hker : RingHom.ker σ.toRingHom = Ideal.span {τ} :=
    (IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre).trans hIdeal
  have hp : (RingHom.ker σ.toRingHom) ^ n = Ideal.span {τ ^ n} := by
    rw [hker, Ideal.span_singleton_pow]
  obtain ⟨ξ,hξ,hinc,η,hη,hpair,hcan,E0,hE0⟩ :=
    A.identityPrincipalParts_paired_local_readback U τ hτ hIdeal n
  let E2 := (Submodule.quotEquivOfEq (Ideal.span {τ ^ n})
    ((RingHom.ker σ.toRingHom) ^ n) hp.symm).restrictScalars Γ(S,V.1)
  let F := (E0.restrictScalars Γ(S,V.1)).trans E2
  let r := IdentityChart.pushforwardChartRestriction A.hom
    (A.identityPrincipalPartsModule n) U V hUV
  have hr : Function.Bijective r :=
    A.identityPrincipalParts_restriction_bijective V.1 U.1 hUV hpre n
  let E := (LinearEquiv.ofBijective r hr).trans F
  refine ⟨ξ,hξ,hinc,η,hη,hpair,hcan,E,?_⟩
  intro z a ha
  change E2 (E0 ((A.identityPrincipalPartsModule n).presheaf.map
    (homOfLE hUV).op z)) = _
  rw [← ha, hE0]
  rfl

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_paired_pushforward_readback
