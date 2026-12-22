import RequestProject.Vasiu.OriginalBoundaryTraceWeightedResidue
import RequestProject.Vasiu.IdentityPrincipalPartsPairedWeightedStalkReadback
import RequestProject.Vasiu.PairedNumeratorWeightedResidueComparison
import RequestProject.Vasiu.IdentityStalkRegularParameter
import RequestProject.Vasiu.OriginalGlobalTaylorDifferentialUnit
import RequestProject.Vasiu.PowerSeriesUnitReflect
import RequestProject.Vasiu.FiniteMapPrincipalPartsMayerVietoris

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ORIGINAL global differential boundary read back on the SUPPLIED Cartier
chart. The actual base-open coefficient equivalence is explicit. The supplied
parameter, global frame, paired ξ/E, and positive orders are retained; all
local lifts and MV witnesses are produced internally, with first-minus-second.
The Taylor differential G is chosen once before all orders and is a unit. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (P1Proj K) := p1_isIntegral K

theorem originalBoundary_paired_weighted_readback
    (s : Spec (.of K)) (U : A.carrier.affineOpens) (V : (Spec (.of K)).affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1) (hs : s ∈ V.1)
    (τ : Γ(A.carrier,U.1)) (hτ : τ ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hIdeal : A.one.ker.ideal U = Ideal.span {τ})
    (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hbase : g ≫ p1Struct K = A.hom) :
    let hx : A.one s ∈ U.1 := by
      change s ∈ A.one ⁻¹ᵁ U.1
      rw [hpre]
      exact hs
    let t := A.carrier.presheaf.germ U.1 (A.one s) hx τ
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    A.carrier.fromSpecStalk (A.one s) ≫ g =
      genericParameterMap K (A.carrier.presheaf.stalk (A.one s)) t →
    letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField,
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
  dsimp only
  intro halign
  letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep
  obtain ⟨hx',ht',hmax'⟩ := A.identity_stalk_regular_parameter_of_chart s V U hs hpre τ hτ hIdeal
  have ht : t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) := ht'
  have hmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t} := hmax'
  have htne : t ≠ 0 := nonZeroDivisors.ne_zero ht
  obtain ⟨σK,hJ,hboundary⟩ := A.exists_identity_boundary_trace_weightedResidue
    s t htne hmax g hbase halign hsep
  have hσK : RingHom.ker σK.toRingHom =
      IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) := hJ.trans hmax.symm
  let hV := fieldBaseOpen_eq_top_of_mem K V.1 s hs
  let β := fieldBaseOpenCoefficientEquiv K V.1 hV
  letI : Algebra Γ(Spec (.of K),V.1) K := β.toRingHom.toAlgebra
  letI := A.hom.sectionsAlgebra U.1
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI : IsScalarTower Γ(Spec (.of K),V.1) K Γ(A.carrier,U.1) :=
    IsScalarTower.of_algebraMap_eq
      (fun b => (fieldBaseOpenCoefficientEquiv_scalar K A.hom U.1 V.1 hV hUV b).symm)
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s,hx⟩
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  letI := originalSection_stalk_tower A.hom U.1 U.2 (A.one s) hx
  letI : Algebra Γ(Spec (.of K),V.1) (A.carrier.presheaf.stalk (A.one s)) :=
    ((A.carrier.presheaf.germ U.1 (A.one s) hx).hom.comp
      (A.hom.appLE V.1 U.1 hUV).hom).toAlgebra
  letI : IsScalarTower Γ(Spec (.of K),V.1) Γ(A.carrier,U.1)
      (A.carrier.presheaf.stalk (A.one s)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower Γ(Spec (.of K),V.1) K (A.carrier.presheaf.stalk (A.one s)) :=
    IsScalarTower.of_algebraMap_eq (fun b => by
      change A.carrier.presheaf.germ U.1 (A.one s) hx
        ((A.hom.appLE V.1 U.1 hUV).hom b) =
          algebraMap K (A.carrier.presheaf.stalk (A.one s)) (β b)
      rw [← fieldBaseOpenCoefficientEquiv_scalar K A.hom U.1 V.1 hV hUV]
      exact (IsScalarTower.algebraMap_apply K Γ(A.carrier,U.1)
        (A.carrier.presheaf.stalk (A.one s)) _).symm)
  let σV := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  obtain ⟨hker,wB,hwB,hG,hread⟩ := A.identityPrincipalParts_paired_weighted_stalk_readback
    s U V hUV hpre hs hx τ hτ hIdeal ht hmax σK hσK ω
  letI : Algebra Γ(A.carrier,U.1) (PowerSeries Γ(Spec (.of K),V.1)) :=
    (principalAugmentationTaylor σV hτ hker).toRingHom.toAlgebra
  letI : Algebra (A.carrier.presheaf.stalk (A.one s)) (PowerSeries K) :=
    (principalAugmentationTaylor σK ht hJ).toRingHom.toAlgebra
  have hunit : IsUnit (principalAugmentationTaylorDifferential σV hτ hker wB) := by
    apply powerSeries_isUnit_of_map_equiv β
    rw [hG]
    exact originalGlobalTaylorDifferential_isUnit A.hom ω hω U.1 U.2 (A.one s) hx σK t ht hJ
  refine ⟨hker,wB,hunit,?_⟩
  intro n
  obtain ⟨ξ,hξ,hinc,E,hE⟩ := hread n
  refine ⟨ξ,hξ,hinc,E,?_⟩
  intro z
  let zV : Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule (n+1)),V.1) :=
    (A.identityPrincipalPartsModule (n+1)).presheaf.map
      (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op z
  obtain ⟨aU,haU⟩ := A.identityPrincipalPartsProjection_affine_surjective (n+1) U.2
    ((A.identityPrincipalPartsModule (n+1)).presheaf.map (homOfLE le_top).op z)
  have haUV : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection (n+1)) U.1 aU =
      (A.identityPrincipalPartsModule (n+1)).presheaf.map (homOfLE hUV).op zV := by
    rw [haU]
    exact (moduleRestriction_comp (A.identityPrincipalPartsModule (n+1)) le_top hUV z).symm
  have hreadU := hE zV aU haUV
  obtain ⟨w⟩ := A.finiteMap_exists_principalPartsMVWitness K g (n+1) z
  obtain ⟨hxW,hb,hbound⟩ := hboundary (n+1) (Nat.succ_pos n)
  let W := g ⁻¹ᵁ U₀ K
  let hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
  let b := chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X
  obtain ⟨hxW',hcoord⟩ := RationalExtension.pullback_coordinate_of_stalk_alignment K
    (A.one s) t g halign
  have hbτ : A.carrier.presheaf.germ W (A.one s) hxW b = t := by
    change A.carrier.presheaf.germ W (A.one s) hxW
      (g.app (U₀ K) (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 Polynomial.X)) = t
    rw [chartPolynomialRingEquiv_X]
    exact hcoord
  have hcompare := A.pairedNumerator_weightedResidue_eq (n+1) (Nat.succ_pos n)
    U ⟨W,hW⟩ (A.one s) hx hxW τ b hb t rfl hbτ ξ hinc z aU w.left haU
    w.left_projection ω σK ht hJ
  have hboundaryZ := hbound ω hω z w
  simpa only [Nat.add_sub_cancel] using!
    hboundaryZ.trans (hcompare.symm.trans hreadU.symm)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalBoundary_paired_weighted_readback
