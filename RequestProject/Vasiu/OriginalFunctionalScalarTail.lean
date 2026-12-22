import RequestProject.Vasiu.OriginalTwoChartConstants
import RequestProject.Vasiu.OriginalOverlapTraceResidue
import RequestProject.Vasiu.ModuleGlobalFrameIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Final scalar normalization for actual compatible inverse-adjoint
functions. Compatibility and the evaluation formula are intermediate inputs;
the final dual-lattice assembly derives both for the SAME functions. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM

theorem original_constant_restrictLE
    {K : Type u} [CommRing K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) {U V : X.Opens} (h : V ≤ U) (k : K) :
    (f.constToPresheaf.app (op V)).hom k =
      X.presheaf.map (homOfLE h).op ((f.constToPresheaf.app (op U)).hom k) :=
  congrArg (fun φ => φ.hom k) (f.constToPresheaf.naturality (homOfLE h).op)

theorem pair_compatible_of_preimage_inf
    {X Y : Scheme.{u}} (g : X ⟶ Y) (U V : Y.Opens)
    (a : Γ(X,g ⁻¹ᵁ U)) (b : Γ(X,g ⁻¹ᵁ V))
    (hab : X.presheaf.map (homOfLE (g.preimage_mono inf_le_left)).op a =
      X.presheaf.map (homOfLE (g.preimage_mono inf_le_right)).op b) :
    X.presheaf.map (homOfLE inf_le_left).op a =
      X.presheaf.map (homOfLE inf_le_right).op b := by
  have h := congrArg (X.presheaf.map
    (eqToHom (g.preimage_inf (U := U) (V := V)).symm).op) hab
  simp only [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp] at h
  exact h

namespace AbelianSchemeCore
open ProjectiveLine

theorem originalFunctional_scalar_of_compatible_functions
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : A.carrier ⟶ P1Proj K) [IsFinite g]
    (hg : g ≫ p1Struct K = A.hom)
    (T : (Scheme.Modules.pushforward g).obj A.hom.kaehler ⟶ (p1Struct K).kaehler) :
    let W := g ⁻¹ᵁ targetOverlap K
    letI := A.hom.sectionsAlgebra W
    letI : Module K Γ(A.hom.kaehler,W) := Module.compHom _ (algebraMap K Γ(A.carrier,W))
    ∀ (L : Γ(A.hom.kaehler,W) →ₗ[K] K)
      (f₀ : Γ(A.carrier,g ⁻¹ᵁ U₀ K)) (f₁ : Γ(A.carrier,g ⁻¹ᵁ U₁ K)),
    (resO (g.preimage_mono inf_le_left) f₀ = resO (g.preimage_mono inf_le_right) f₁) →
    (∀ c : Γ(A.carrier,W),
      L (c • A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω) =
      originalPreimageOverlapTraceResidue K A.hom g hg T
        ((resO (g.preimage_mono inf_le_left) f₀*c) •
          A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω)) →
    ∃ k : K, L = k • originalPreimageOverlapTraceResidue K A.hom g hg T := by
  let W := g ⁻¹ᵁ targetOverlap K
  letI := A.hom.sectionsAlgebra W
  letI : Module K Γ(A.hom.kaehler,W) := Module.compHom _ (algebraMap K Γ(A.carrier,W))
  dsimp only
  intro L f₀ f₁ hcompat hformula
  have hpair := pair_compatible_of_preimage_inf g (U₀ K) (U₁ K) f₀ f₁ hcompat
  obtain ⟨k,hk₀,hk₁⟩ := A.exists_original_constant_on_finite_chart_pair g f₀ f₁ hpair
  have hkW : resO (g.preimage_mono inf_le_left) f₀ =
      algebraMap K Γ(A.carrier,W) k := by
    change A.carrier.presheaf.map (homOfLE (g.preimage_mono inf_le_left)).op f₀ =
      (A.hom.constToPresheaf.app (op W)).hom k
    rw [original_constant_restrictLE A.hom (g.preimage_mono inf_le_left),hk₀]
  refine ⟨k,?_⟩
  apply LinearMap.ext
  intro s
  obtain ⟨c,hc⟩ := (hω.bijective
    (show W ≤ ⊤ from le_top) (show W ≤ ⊤ from le_top)).surjective s
  rw [← hc,hformula,hkW]
  change originalPreimageOverlapTraceResidue K A.hom g hg T
      ((algebraMap K Γ(A.carrier,W) k*c) •
        A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω) =
    k * originalPreimageOverlapTraceResidue K A.hom g hg T
      (c • A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω)
  rw [mul_smul]
  exact (originalPreimageOverlapTraceResidue K A.hom g hg T).map_smul k _

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.pair_compatible_of_preimage_inf
#print axioms VasiuICM.AbelianSchemeCore.originalFunctional_scalar_of_compatible_functions

