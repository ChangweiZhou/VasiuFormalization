import RequestProject.Vasiu.SuppliedChartPairedWeightedMittagLeffler
import RequestProject.Vasiu.IdentityPrincipalPartsBaseDerivedLinear
import RequestProject.Vasiu.RangeEquivFieldOfSameKernel
import Mathlib.Algebra.Field.IsField
import Mathlib.AlgebraicGeometry.Properties

/-! The actual base-linear obstruction has one-dimensional image, from the
retained paired weighted residue and the actual lift criterion. No linearity
of the numerical Ext trace is asserted or used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

private theorem restrictionTop_surjective {X : Scheme.{u}} (M : X.Modules)
    (W : X.Opens) (hW : W = ⊤) :
    Function.Surjective (M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op) := by
  subst W
  have he : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 (op ⊤) :=
    Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id]
  exact Function.surjective_id

private theorem originalLift_restriction_top_iff {X : Scheme.{u}}
    (M N : X.Modules) (f : M ⟶ N) (W : X.Opens) (hW : W = ⊤)
    (z : Γ(N,⊤)) :
    (∃ w : Γ(M,W), Scheme.Modules.Hom.app f W w =
      N.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op z) ↔
    ∃ w : Γ(M,⊤), Scheme.Modules.Hom.app f ⊤ w = z := by
  subst W
  have he : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 (op ⊤) :=
    Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id]
  rfl

namespace AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (P1Proj K) := p1_isIntegral K

 theorem identityPrincipalParts_suppliedChart_range_finrank_one
    (s : Spec (.of K)) (U : A.carrier.affineOpens) (V : (Spec (.of K)).affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1) (hs : s ∈ V.1)
    (τ : Γ(A.carrier,U.1)) (hτ : τ ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hIdeal : A.one.ker.ideal U = Ideal.span {τ})
    (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤) :
    ∀ n : ℕ, Module.finrank Γ(Spec (.of K),⊤)
      (A.identityPrincipalPartsBaseDerivedLinear (n+1) ⊤).range = 1 := by
  obtain ⟨g,hf,hsurj,hbase,hgeneric,halign,horigin,hfin,hsep,hall⟩ :=
    A.exists_suppliedChart_paired_weighted_MittagLeffler s U V hUV hpre hs τ hτ hIdeal
  letI := hf
  letI := hsurj
  letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  let hV := fieldBaseOpen_eq_top_of_mem K V.1 s hs
  let β := fieldBaseOpenCoefficientEquiv K V.1 hV
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  let σV := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  obtain ⟨hker,hr⟩ := hall ω hω
  letI : Algebra Γ(A.carrier,U.1) (PowerSeries Γ(Spec (.of K),V.1)) :=
    (principalAugmentationTaylor σV hτ hker).toRingHom.toAlgebra
  obtain ⟨wB,hG,horders⟩ := hr
  let G := principalAugmentationTaylorDifferential σV hτ hker wB
  have hpreTop : A.hom ⁻¹ᵁ V.1 = ⊤ := by rw [hV]; exact A.hom.preimage_top
  have hfield : IsField Γ(Spec (.of K),V.1) := by
    rw [hV]
    exact isField_of_isIntegral_of_subsingleton (Spec (.of K))
  letI := hfield.toField
  intro n
  obtain ⟨ξ,hξ,hξval,E,hE⟩ := horders n
  let ρ := (principalAugmentationWeightedJetResidue σV hτ hker n G).comp E.toLinearMap
  have hρ : Function.Surjective ρ :=
    (principalAugmentationWeightedJetResidue_surjective σV hτ hker n G hG).comp E.surjective
  have hkerρ : ∀ z, A.identityPrincipalPartsBaseDerivedLinear (n+1) V.1 z = 0 ↔ ρ z = 0 := by
    intro zV
    obtain ⟨z,hz⟩ := restrictionTop_surjective (A.identityPrincipalPartsModule (n+1))
      (A.hom ⁻¹ᵁ V.1) hpreTop zV
    subst zV
    rw [A.identityPrincipalPartsBaseDerivedLinear_eq_zero_iff]
    exact (originalLift_restriction_top_iff (A.identityDivisorModule (n+1))
      (A.identityPrincipalPartsModule (n+1)) (A.identityPrincipalPartsProjection (n+1))
      (A.hom ⁻¹ᵁ V.1) hpreTop z).trans (hE z).2
  have hRank := finrank_range_eq_one_of_sameKernel
    (A.identityPrincipalPartsBaseDerivedLinear (n+1) V.1) ρ hρ hkerρ
  let P : (Spec (.of K)).Opens → Prop := fun W =>
    Module.finrank Γ(Spec (.of K),W)
      (A.identityPrincipalPartsBaseDerivedLinear (n+1) W).range = 1
  change P V.1 at hRank
  exact hV ▸ hRank

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_suppliedChart_range_finrank_one
