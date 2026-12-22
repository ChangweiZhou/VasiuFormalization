import RequestProject.Vasiu.IdentityChartPushforwardCoefficients
import RequestProject.Vasiu.ModuleGlobalPrincipalPartResidue

/-! # Global principal parts with the original normalized Cartier frame

On a specified regular original identity chart, the positive-divisor frame
is produced from the actual ideal equation. Its literal quotient identifies
sections of the original principal-parts pushforward with the original
augmentation-ideal quotient. Representatives retain the actual sheaf
projection of r times that produced divisor frame.

This additive strengthening retains the canonical-section equation proved
inside the existing producer, then applies actual sheaf naturality to
sections on the whole original carrier. The existing producer and its
public API are unchanged. No global residue vanishing is asserted.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Exact original pushforward/jet comparison, without a supplied divisor frame. -/
theorem identity_principal_parts_normalized_pushforward_quotient_on_chart
    (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier, U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) (n : ℕ) :
    letI := IdentityChart.coefficientAlgebra A.hom U V hUV
    let σ := IdentityChart.augmentation A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre
    ∃ η : Γ(A.identityDivisorModule n, U.1),
      Scheme.Modules.IsFrameOn η U.1 ∧
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1
        (1 : Γ(A.carrier, U.1)) =
          HSMul.hSMul (α := Γ(A.carrier, U.1))
            (β := Γ(A.identityDivisorModule n, U.1)) (t ^ n) η ∧
      ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
          (A.identityPrincipalPartsModule n), V.1) ≃ₗ[Γ(S, V.1)]
          Γ(A.carrier, U.1) ⧸ (RingHom.ker σ.toRingHom) ^ n,
        ∀ r : Γ(A.carrier, U.1),
          (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hUV).op
            (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n) r)) =
              Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1
                (HSMul.hSMul (α := Γ(A.carrier, U.1))
                  (β := Γ(A.identityDivisorModule n, U.1)) r η) := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI : Module Γ(S, V.1) Γ(A.identityPrincipalPartsModule n, U.1) :=
    Module.compHom _ (algebraMap Γ(S, V.1) Γ(A.carrier, U.1))
  letI : IsScalarTower Γ(S, V.1) Γ(A.carrier, U.1)
      Γ(A.identityPrincipalPartsModule n, U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hker : RingHom.ker σ.toRingHom = Ideal.span {t} :=
    (IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre).trans hI
  have hpow : (A.one.ker ^ n).ideal U = Ideal.span {t ^ n} := by
    change (A.one.ker.ideal U) ^ n = Ideal.span {t ^ n}
    rw [hI, Ideal.span_singleton_pow]
  let ξ := (A.one.ker ^ n).regularEquationSection U (t ^ n) hpow
  have hξ : Scheme.Modules.IsFrameOn ξ U.1 :=
    (A.one.ker ^ n).isFrameOn_regularEquationSection U
      ((nonZeroDivisors Γ(A.carrier, U.1)).pow_mem ht n) hpow
  let η : Γ(A.identityDivisorModule n, U.1) := Scheme.Modules.dualFrame ξ hξ
  have hη : Scheme.Modules.IsFrameOn η U.1 := Scheme.Modules.isFrameOn_dualFrame ξ hξ
  have hcan : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1
      (1 : Γ(A.carrier, U.1)) =
      HSMul.hSMul (α := Γ(A.carrier, U.1))
        (β := Γ(A.identityDivisorModule n, U.1)) (t ^ n) η := by
    change Scheme.Modules.Hom.app (A.one.ker ^ n).unitToDualModules U.1
      (1 : Γ(A.carrier, U.1)) = _
    rw [(A.one.ker ^ n).unitToDualModules_app_one_dualFrame ξ hξ,
      (A.one.ker ^ n).toModulesι_regularEquationSection U (t ^ n) hpow]
  let E₀ : Γ(A.identityPrincipalPartsModule n, U.1) ≃ₗ[Γ(A.carrier, U.1)]
      A.identityLocalPrincipalParts n U.1 :=
    originalAffineFrameCokernelSectionsEquiv (A.unitToIdentityDivisor n) U η hη
  let E₁ : A.identityLocalPrincipalParts n U.1 ≃ₗ[Γ(A.carrier, U.1)]
      Γ(A.carrier, U.1) ⧸ Ideal.span {t ^ n} :=
    Scheme.Modules.unitMapPrincipalPartsEquiv (A.unitToIdentityDivisor n) η hη (t ^ n) hcan
  have hp : (RingHom.ker σ.toRingHom) ^ n = Ideal.span {t ^ n} := by
    rw [hker, Ideal.span_singleton_pow]
  let E₂ := (Submodule.quotEquivOfEq (Ideal.span {t ^ n})
    ((RingHom.ker σ.toRingHom) ^ n) hp.symm).restrictScalars Γ(S, V.1)
  let F := ((E₀.trans E₁).restrictScalars Γ(S, V.1)).trans E₂
  have hF (r : Γ(A.carrier, U.1)) :
      F (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1
        (HSMul.hSMul (α := Γ(A.carrier, U.1))
          (β := Γ(A.identityDivisorModule n, U.1)) r η)) =
        Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n) r := by
    change E₂ (E₁ (E₀ _)) = _
    have he₀ (v : Γ(A.identityDivisorModule n, U.1)) :
        E₀ (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 v) =
          Submodule.Quotient.mk v :=
      originalAffineFrameCokernelSectionsEquiv_projection
        (A.unitToIdentityDivisor n) U η hη v
    have he₁ (c : Γ(A.carrier, U.1)) :
        E₁ (Submodule.Quotient.mk
          (HSMul.hSMul (α := Γ(A.carrier, U.1))
            (β := Γ(A.identityDivisorModule n, U.1)) c η)) =
          Ideal.Quotient.mk (Ideal.span {t ^ n}) c :=
      Scheme.Modules.unitMapPrincipalPartsEquiv_mk_smul
        (A.unitToIdentityDivisor n) η hη (t ^ n) hcan c
    rw [he₀, he₁]
    rfl
  let r := IdentityChart.pushforwardChartRestriction A.hom
    (A.identityPrincipalPartsModule n) U V hUV
  have hr : Function.Bijective r :=
    A.identityPrincipalParts_restriction_bijective V.1 U.1 hUV hpre n
  let e := LinearEquiv.ofBijective r hr
  let E := e.trans F
  refine ⟨η, hη, hcan, E, ?_⟩
  intro c
  apply F.injective
  change F (e (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n) c))) = _
  change E (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n) c)) = _
  rw [E.apply_symm_apply, hF]


/-- Global positive-divisor sections retain their actual local coefficient
under the original sheaf projection and original pushforward quotient.
The SAME produced frame is normalized by the original Cartier equation. -/
theorem identity_global_section_principal_parts_on_chart
    (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier, U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) (n : ℕ) :
    letI := IdentityChart.coefficientAlgebra A.hom U V hUV
    let σ := IdentityChart.augmentation A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre
    ∃ η : Γ(A.identityDivisorModule n, U.1),
      ∃ hη : Scheme.Modules.IsFrameOn η U.1,
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1
        (1 : Γ(A.carrier, U.1)) =
          HSMul.hSMul (α := Γ(A.carrier, U.1))
            (β := Γ(A.identityDivisorModule n, U.1)) (t ^ n) η ∧
      ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
          (A.identityPrincipalPartsModule n), V.1) ≃ₗ[Γ(S, V.1)]
          Γ(A.carrier, U.1) ⧸ (RingHom.ker σ.toRingHom) ^ n,
        (∀ c : Γ(A.carrier, U.1),
          (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hUV).op
            (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n) c)) =
              Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1
                (HSMul.hSMul (α := Γ(A.carrier, U.1))
                  (β := Γ(A.identityDivisorModule n, U.1)) c η)) ∧
        ∀ w : Γ(A.identityDivisorModule n, ⊤),
          E (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n)
            (A.hom ⁻¹ᵁ V.1)
            ((A.identityDivisorModule n).presheaf.map
              (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op w)) =
          Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n)
            ((Scheme.Modules.frameSelfEquiv η hη).symm
              ((A.identityDivisorModule n).presheaf.map
                (homOfLE (show U.1 ≤ ⊤ from le_top)).op w)) := by
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  dsimp only
  obtain ⟨η, hη, hcan, E, hE⟩ :=
    A.identity_principal_parts_normalized_pushforward_quotient_on_chart
      U V hUV hpre t ht hI n
  refine ⟨η, hη, hcan, E, hE, ?_⟩
  intro w
  have hr := (A.identityPrincipalParts_restriction_bijective V.1 U.1 hUV hpre n).injective
  have hw :
      (A.identityDivisorModule n).presheaf.map (homOfLE hUV).op
        ((A.identityDivisorModule n).presheaf.map
          (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op w) =
      (A.identityDivisorModule n).presheaf.map
        (homOfLE (show U.1 ≤ ⊤ from le_top)).op w := by
    have hh :
        (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op ≫
          (homOfLE hUV).op = (homOfLE (show U.1 ≤ ⊤ from le_top)).op :=
      Subsingleton.elim _ _
    have hc := (A.identityDivisorModule n).presheaf.map_comp
      (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op (homOfLE hUV).op
    rw [hh] at hc
    exact (ConcreteCategory.congr_hom hc w).symm
  letI : Module Γ(S, V.1) Γ(A.identityPrincipalPartsModule n, A.hom ⁻¹ᵁ V.1) :=
    inferInstanceAs (Module Γ(S, V.1)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V.1))
  have H := globalSection_principalPart_frame_quotient
    (B := Γ(S, V.1)) (A.identityPrincipalPartsProjection n) hUV η hη
    _ E hr hE
    ((A.identityDivisorModule n).presheaf.map
      (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op w)
  simpa only [hw] using! H

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identity_principal_parts_normalized_pushforward_quotient_on_chart

#print axioms VasiuICM.AbelianSchemeCore.identity_global_section_principal_parts_on_chart
