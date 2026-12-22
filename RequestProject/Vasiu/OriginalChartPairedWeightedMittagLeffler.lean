import RequestProject.Vasiu.SuppliedChartPairedWeightedMittagLeffler
import RequestProject.Vasiu.AbelianIdentityCartierChart

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A-only production of one actual Cartier chart and its literal parameter,
then one finite separating map before all supplied differential frames and
all positive orders. No global frame is selected or assumed to exist here. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (P1Proj K) := p1_isIntegral K

theorem exists_original_paired_weighted_MittagLeffler :
    let s : Spec (.of K) := IsLocalRing.closedPoint K
    ∃ (V : (Spec (.of K)).affineOpens) (U : A.carrier.affineOpens),
      ∃ (hs : s ∈ V.1) (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1)
        (hpre : A.one ⁻¹ᵁ U.1 = V.1)
        (τ : Γ(A.carrier,U.1)) (hτ : τ ∈ nonZeroDivisors Γ(A.carrier,U.1))
        (hIdeal : A.one.ker.ideal U = Ideal.span {τ}),
    let hx : A.one s ∈ U.1 := by
      change s ∈ A.one ⁻¹ᵁ U.1
      rw [hpre]
      exact hs
    let t := A.carrier.presheaf.germ U.1 (A.one s) hx τ
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    letI : Algebra K A.carrier.functionField :=
      (Spec.preimage (A.carrier.fromSpecStalk (genericPoint A.carrier) ≫ A.hom)).hom.toAlgebra
    ∃ (g : A.carrier ⟶ P1Proj K) (hf : IsFinite g) (hsurj : Surjective g),
      letI := hf
      letI := hsurj
      letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
        (dominantFunctionFieldMap g).hom.toAlgebra
      ∃ hbase : g ≫ p1Struct K = A.hom,
        A.carrier.fromSpecStalk (genericPoint A.carrier) ≫ g =
          genericParameterMap K A.carrier.functionField
            (algebraMap (A.carrier.presheaf.stalk (A.one s)) A.carrier.functionField t) ∧
        A.carrier.fromSpecStalk (A.one s) ≫ g =
          genericParameterMap K (A.carrier.presheaf.stalk (A.one s)) t ∧
        g (A.one s) = origin K ∧
        Module.Finite (P1Proj K).functionField A.carrier.functionField ∧
        ∃ hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField,
        ∀ (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤),
    let hV := fieldBaseOpen_eq_top_of_mem K V.1 s hs
    let β := fieldBaseOpenCoefficientEquiv K V.1 hV
    letI := IdentityChart.coefficientAlgebra A.hom U V hUV
    let σV := IdentityChart.augmentation A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre
    ∃ hker : RingHom.ker σV.toRingHom = Ideal.span {τ},
      letI : Algebra Γ(A.carrier,U.1) (PowerSeries Γ(Spec (.of K),V.1)) :=
        (principalAugmentationTaylor σV hτ hker).toRingHom.toAlgebra
      ∃ wB : Ω[Γ(A.carrier,U.1)⁄Γ(Spec (.of K),V.1)],
        let G := principalAugmentationTaylorDifferential σV hτ hker wB
        IsUnit G ∧
        ∀ n : ℕ, ∃ ξ : Γ((A.one.ker^(n+1)).toModules,U.1),
          Scheme.Modules.IsFrameOn ξ U.1 ∧
          Scheme.Modules.Hom.app (A.one.ker^(n+1)).toModulesι U.1 ξ = τ^(n+1) ∧
          ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
              (A.identityPrincipalPartsModule (n+1)),V.1) ≃ₗ[Γ(Spec (.of K),V.1)]
              (Γ(A.carrier,U.1) ⧸ (RingHom.ker σV.toRingHom)^(n+1)),
            ∀ z : Γ(A.identityPrincipalPartsModule (n+1),⊤),
              (parameterMapDifferentialExtTrace K A.hom g hbase hsep
                (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω (n+1) z) =
              β (principalAugmentationWeightedJetResidue σV hτ hker n G
                (E ((A.identityPrincipalPartsModule (n+1)).presheaf.map
                  (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op z)))) ∧
              ((∃ w : Γ(A.identityDivisorModule (n+1),⊤),
                Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection (n+1)) ⊤ w = z) ↔
                principalAugmentationWeightedJetResidue σV hτ hker n G
                (E ((A.identityPrincipalPartsModule (n+1)).presheaf.map
                  (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op z)) = 0) := by
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨V,U,hs,hUV,hpre,τ,hτ,hIdeal⟩ := A.exists_identity_cartier_affineChart s
  refine ⟨V,U,hs,hUV,hpre,τ,hτ,hIdeal,?_⟩
  exact A.exists_suppliedChart_paired_weighted_MittagLeffler
    s U V hUV hpre hs τ hτ hIdeal

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_original_paired_weighted_MittagLeffler
