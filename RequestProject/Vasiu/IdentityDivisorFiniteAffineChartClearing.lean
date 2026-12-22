import RequestProject.Vasiu.IdentityDivisorFiniteSections
import RequestProject.Vasiu.IdentityDivisorTwoFrameCover
import RequestProject.Vasiu.ModulePairFrameBasicOpenClearing
import RequestProject.Vasiu.ModulePushforwardBasicOpenClearing
import RequestProject.Vasiu.ModuleClearingOfLocalization
import RequestProject.Vasiu.ModuleAffineRestrictionFinite

/-! # One original affine neighborhood with finite sections and clearing

One application of the original principal-parts coefficient theorem supplies
`V`, `U`, and, for each `n`, both the positive-divisor frame and the actual
principal-parts section equivalence. Those same data establish finite original
sections and denominator clearing. No separately produced neighborhoods are
identified. The final chart is the canonical `V.2.fromSpec`.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R))]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

/-- A single produced original affine neighborhood works for every `n`:
its original positive-divisor pushforward sections are finite, its actual
canonical-chart section module is finite, and the original restricted sheaf
has actual basic-open numerator extension and power-torsion kernel. -/
theorem exists_identityDivisor_finite_affine_chart_clearing
    (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧ ∀ n : ℕ,
      Module.Finite Γ(Spec (CommRingCat.of R), V.1)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), V.1) ∧
      Module.Finite Γ(Spec (CommRingCat.of R), V.1)
        ((moduleSpecΓFunctor (R := Γ(Spec (CommRingCat.of R), V.1))).obj
          (((Scheme.Modules.pushforward A.hom).obj
            (A.identityDivisorModule n)).restrict V.2.fromSpec)) ∧
      Scheme.Modules.HasBasicOpenClearing
        (((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)).restrict
          V.2.fromSpec) ⊤ := by
  letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
  letI : CompactSpace A.carrier := QuasiCompact.compactSpace_of_compactSpace A.hom
  letI : IsNoetherian A.carrier := ⟨⟩
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hI, H⟩ :=
    A.exists_identity_principal_parts_pushforward_coefficients s
  refine ⟨V, hs, ?_⟩
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  intro n
  letI : Module Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.identityPrincipalPartsModule n, U.1) :=
    Module.compHom _ (algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1))
  letI : IsScalarTower Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.carrier, U.1) Γ(A.identityPrincipalPartsModule n, U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨η, hη, E, hE⟩ := H n
  letI : Module.Finite Γ(Spec (CommRingCat.of R), V.1)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V.1) :=
    Module.Finite.of_basis
      ((Pi.basisFun Γ(Spec (CommRingCat.of R), V.1) (Fin n)).map E.symm)
  have hfinite : Module.Finite Γ(Spec (CommRingCat.of R), V.1)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), V.1) :=
    A.identityDivisor_finite_sections_of_principalParts n V
  obtain ⟨W, hWV, hWoff, hcover, _⟩ :=
    A.identityPrincipalParts_global_lifting_criterion V.1 U hUV hpre n η hη
  have hunit : Scheme.Modules.IsFrameOn
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W))) W :=
    A.identityDivisor_unit_section_frame_off_identity n W hWoff
  have hclear : Scheme.Modules.HasBasicOpenClearing
      ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)) V.1 := by
    apply Scheme.Modules.HasBasicOpenClearing.of_localized_restrictions
    intro b
    apply Scheme.Modules.pushforward_basicOpenRestriction_isLocalizedModule
      A.hom (A.identityDivisorModule n) V.1 b
    · intro x
      exact Scheme.Modules.pair_frame_exists_eq_pow_smul (A.identityDivisorModule n)
        (A.hom ⁻¹ᵁ V.1) U.1 W hUV hWV hcover η hη
        (NoetherianSpace.isCompact _) (IsQuasiSeparated.of_quasiSeparatedSpace _)
        (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W)))
        hunit (NoetherianSpace.isCompact _) (IsQuasiSeparated.of_quasiSeparatedSpace _)
        (NoetherianSpace.isCompact _) (A.hom.app V.1 b) x
    · intro x hx
      exact Scheme.Modules.pair_frame_exists_pow_smul_eq_zero_of_basicOpen
        (A.identityDivisorModule n) (A.hom ⁻¹ᵁ V.1) U.1 W hUV hWV hcover
        η hη (NoetherianSpace.isCompact _)
        (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W)))
        hunit (NoetherianSpace.isCompact _) (A.hom.app V.1 b) x hx
  refine ⟨hfinite, ?_, ?_⟩
  · letI : Module.Finite
        Γ(Spec (CommRingCat.of R), V.2.fromSpec ''ᵁ ⊤)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n),
          V.2.fromSpec ''ᵁ ⊤) := by
      have he : V.2.fromSpec ''ᵁ ⊤ = V.1 :=
        (Scheme.Hom.image_top_eq_opensRange V.2.fromSpec).trans V.2.opensRange_fromSpec
      exact (congrArg (fun W : (Spec (CommRingCat.of R)).Opens =>
        Module.Finite Γ(Spec (CommRingCat.of R), W)
          Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), W))
        he.symm).mp hfinite
    exact Scheme.Modules.moduleSpecΓ_restrict_finite V.2.fromSpec
      ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n))
  · apply Scheme.Modules.HasBasicOpenClearing.restrict
    simpa only [Scheme.Hom.image_top_eq_opensRange, V.2.opensRange_fromSpec] using! hclear

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_finite_affine_chart_clearing
