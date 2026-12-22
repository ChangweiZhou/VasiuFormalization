import RequestProject.Vasiu.AbelianSchemeNoetherianAffineSectionMaps
import RequestProject.Vasiu.IdentityDivisorBaseSectionComplex
import RequestProject.Vasiu.IdentityPrincipalPartsPushforwardBasis
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Algebra.Module.FinitePresentation

/-!  Actual structural kernel, finite generation,
and finite presentation of original divisor sections on produced base opens,
without reducedness. No local freeness or arbitrary basechange asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] [IsLocallyNoetherian S]

theorem identityPrincipalPartsProjection_noetherian_structural_kernel
    (n : ℕ) (V : S.affineOpens)
    (z : Γ(A.identityDivisorModule n,A.hom ⁻¹ᵁ V.1))
    (hz : Hom.app (A.identityPrincipalPartsProjection n) (A.hom ⁻¹ᵁ V.1) z = 0) :
    ∃! b : Γ(S,V.1), Hom.app (A.unitToIdentityDivisor n)
      (A.hom ⁻¹ᵁ V.1) ((A.hom.app V.1).hom b) = z := by
  obtain ⟨a,ha⟩ := A.identityPrincipalPartsProjection_section_kernel n (A.hom ⁻¹ᵁ V.1) z hz
  obtain ⟨b,hb⟩ := (A.app_bijective_of_locallyNoetherian_affineOpen V).2 a
  refine ⟨b,?_,?_⟩
  · simpa only [hb] using! ha
  · intro c hc
    apply (A.app_bijective_of_locallyNoetherian_affineOpen V).1
    apply A.unitToIdentityDivisor_app_injective n (A.hom ⁻¹ᵁ V.1)
    exact hc.trans (by simpa only [hb] using! ha.symm)

theorem identityDivisorBaseSectionComplex_noetherian_exact (n : ℕ) (V : S.affineOpens) :
    Function.Exact (A.identityDivisorBaseConstants n V.1)
      (A.identityPrincipalPartsBaseProjection n V.1) := by
  intro z
  constructor
  · intro hz
    obtain ⟨b,hb,_⟩ := A.identityPrincipalPartsProjection_noetherian_structural_kernel n V z hz
    exact ⟨b,hb⟩
  · rintro ⟨b,rfl⟩
    exact ConcreteCategory.congr_hom
      (congrArg (fun f : (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) ⟶
          A.identityPrincipalPartsModule n => Scheme.Modules.Hom.app f (A.hom ⁻¹ᵁ V.1))
        (A.identityDivisorShortComplex n).zero) (A.hom.app V.1 b)

theorem identityDivisor_noetherian_finite_sections_of_principalParts
    (n : ℕ) (V : S.affineOpens)
    [Module.Finite Γ(S,V.1)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n),V.1)] :
    Module.Finite Γ(S,V.1)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n),V.1) := by
  letI : IsNoetherianRing Γ(S,V.1) := IsLocallyNoetherian.component_noetherian V
  let g := A.identityPrincipalPartsBaseProjection n V.1
  letI : Module.Finite Γ(S,V.1) g.range := inferInstance
  apply Module.Finite.of_exact (f := A.identityDivisorBaseConstants n V.1)
    (g := g.rangeRestrict) ?_ g.surjective_rangeRestrict
  intro z
  exact (show g.rangeRestrict z = 0 ↔ g z = 0 from Subtype.ext_iff).trans
    (A.identityDivisorBaseSectionComplex_noetherian_exact n V z)

variable {R : Type u} [CommRing R]
    (B : AbelianSchemeCore (Spec (CommRingCat.of R)))
    [SmoothOfRelativeDimension 1 B.hom] [IsLocallyNoetherian (Spec (CommRingCat.of R))]

theorem exists_identityDivisor_noetherian_finite_sections (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      ∀ n : ℕ, Module.Finite Γ(Spec (CommRingCat.of R),V.1)
        Γ((Scheme.Modules.pushforward B.hom).obj (B.identityDivisorModule n),V.1) := by
  obtain ⟨V,hs,H⟩ := B.exists_identity_principal_parts_pushforward_basis s
  refine ⟨V,hs,?_⟩
  intro n
  obtain ⟨b⟩ := H n
  letI := Module.Finite.of_basis b
  exact B.identityDivisor_noetherian_finite_sections_of_principalParts n V

theorem exists_identityDivisor_noetherian_finitelyPresented_sections
    (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      ∀ n : ℕ, Module.FinitePresentation Γ(Spec (CommRingCat.of R),V.1)
        Γ((Scheme.Modules.pushforward B.hom).obj (B.identityDivisorModule n),V.1) := by
  obtain ⟨V,hs,hV⟩ := B.exists_identityDivisor_noetherian_finite_sections s
  refine ⟨V,hs,fun n => ?_⟩
  letI : IsNoetherianRing Γ(Spec (CommRingCat.of R),V.1) :=
    IsLocallyNoetherian.component_noetherian V
  letI := hV n
  exact Module.finitePresentation_of_finite _ _

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsProjection_noetherian_structural_kernel
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorBaseSectionComplex_noetherian_exact
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_noetherian_finite_sections_of_principalParts
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_noetherian_finite_sections
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_noetherian_finitelyPresented_sections
