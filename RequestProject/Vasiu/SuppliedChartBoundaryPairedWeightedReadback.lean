import RequestProject.Vasiu.OriginalBoundaryPairedWeightedReadback
import RequestProject.Vasiu.FixedIdentitySeparatingParameter

/-! The original separating map is PRODUCED for the literal germ of the
SUPPLIED Cartier parameter. It is chosen once before all supplied global
frames and all positive orders. All readback coefficients, paired ξ/E, and
the explicit original Γ(V)→K coefficient equivalence remain unchanged. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (P1Proj K) := p1_isIntegral K

theorem exists_suppliedChart_boundary_paired_weighted_readback
    (s : Spec (.of K)) (U : A.carrier.affineOpens) (V : (Spec (.of K)).affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1) (hs : s ∈ V.1)
    (τ : Γ(A.carrier,U.1)) (hτ : τ ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hIdeal : A.one.ker.ideal U = Ideal.span {τ}) :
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
              parameterMapDifferentialExtTrace K A.hom g hbase hsep
                (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω (n+1) z) =
              β (principalAugmentationWeightedJetResidue σV hτ hker n G
                (E ((A.identityPrincipalPartsModule (n+1)).presheaf.map
                  (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op z))) := by
  let hx : A.one s ∈ U.1 := by
    change s ∈ A.one ⁻¹ᵁ U.1
    rw [hpre]
    exact hs
  let t := A.carrier.presheaf.germ U.1 (A.one s) hx τ
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  letI : Algebra K A.carrier.functionField :=
    (Spec.preimage (A.carrier.fromSpecStalk (genericPoint A.carrier) ≫ A.hom)).hom.toAlgebra
  obtain ⟨hx',ht',hmax'⟩ := A.identity_stalk_regular_parameter_of_chart s V U hs hpre τ hτ hIdeal
  have ht : t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) := ht'
  have hmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t} := hmax'
  obtain ⟨g,hf,hsurj,hbase,hgeneric,halign,horigin,hfin,hsep⟩ :=
    A.exists_fixed_identity_separating_parameter s t (nonZeroDivisors.ne_zero ht) hmax
  letI := hf
  letI := hsurj
  letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  refine ⟨g,hf,hsurj,hbase,hgeneric,halign,horigin,hfin,hsep,?_⟩
  intro ω hω
  exact A.originalBoundary_paired_weighted_readback
    s U V hUV hpre hs τ hτ hIdeal ω hω g hbase halign hsep

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_suppliedChart_boundary_paired_weighted_readback
