import RequestProject.Vasiu.OriginalBoundaryPairedWeightedReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual unit-weight readback makes the ORIGINAL numerical boundary
functional surjective. This is not injectivity/detection of the boundary. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

private theorem moduleRestriction_top_surjective {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (hU : U = ⊤) :
    Function.Surjective (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  subst U
  have he : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 (op ⊤) :=
    Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id]
  exact Function.surjective_id

namespace AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (P1Proj K) := p1_isIntegral K

theorem originalBoundary_numerical_surjective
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
      ∀ n : ℕ, Function.Surjective (fun z : Γ(A.identityPrincipalPartsModule (n+1),⊤) =>
        parameterMapDifferentialExtTrace K A.hom g hbase hsep
          (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω (n+1) z)) := by
  dsimp only
  intro halign
  letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep n
  let hV := fieldBaseOpen_eq_top_of_mem K V.1 s hs
  let β := fieldBaseOpenCoefficientEquiv K V.1 hV
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  let σV := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  obtain ⟨hker,wB,hunit,hread⟩ := A.originalBoundary_paired_weighted_readback
    s U V hUV hpre hs τ hτ hIdeal ω hω g hbase halign hsep
  letI : Algebra Γ(A.carrier,U.1) (PowerSeries Γ(Spec (.of K),V.1)) :=
    (principalAugmentationTaylor σV hτ hker).toRingHom.toAlgebra
  let G := principalAugmentationTaylorDifferential σV hτ hker wB
  obtain ⟨ξ,hξ,hinc,E,hE⟩ := hread n
  have htop : A.hom ⁻¹ᵁ V.1 = ⊤ := by rw [hV]; exact A.hom.preimage_top
  intro k
  obtain ⟨q,hq⟩ := principalAugmentationWeightedJetResidue_surjective σV hτ hker n G hunit (β.symm k)
  obtain ⟨z,hz⟩ := moduleRestriction_top_surjective (A.identityPrincipalPartsModule (n+1))
    (A.hom ⁻¹ᵁ V.1) htop (E.symm q)
  refine ⟨z, ?_⟩
  dsimp only
  rw [hE, hz, E.apply_symm_apply, hq]
  exact β.apply_symm_apply k

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.originalBoundary_numerical_surjective
