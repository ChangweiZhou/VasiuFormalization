-- Actual positive-order H0 quotient flatness
-- and finite projectivity from genuine native H0 comparisons and field maps.
import RequestProject.Vasiu.OriginalDivisorBaseOrderTensorSquare
import RequestProject.Vasiu.ActualFieldCoefficientInjection
import Mathlib.RingTheory.Flat.EquationalCriterion

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S]
  (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

/-- Actual geometric field comparisons give injection for the literal
right tensor of the native Γ(S,top)-linear H0 order map. -/
theorem identityDivisorBaseOrderMap_rTensor_actual_field_injective
    {m n : ℕ} (h : m ≤ n) {K : Type u} [Field K]
    (g : Spec (.of K) ⟶ S)
    (hm : PositiveNativeH0Comparison A g m)
    (hn : PositiveNativeH0Comparison A g n) :
    letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
      (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Function.Injective ((A.identityDivisorBaseOrderMap
      (Nat.add_le_add_right h 1)).rTensor Γ(Spec (.of K),⊤)) := by
  let D := Γ(Spec (.of K),⊤)
  letI : Algebra Γ(S,⊤) D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  let B := A.baseChange g
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom g inferInstance
  let f := A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)
  obtain ⟨Em,En,hs⟩ := A.exists_identityDivisorBaseOrderMap_tensor_square g h hm hn
  have hL : Function.Injective (f.lTensor D) := by
    intro x y hxy
    apply Em.injective
    apply B.identityDivisorBaseOrderMap_injective (Nat.add_le_add_right h 1)
    rw [← hs x,← hs y]
    exact congrArg En hxy
  intro x y hxy
  apply (TensorProduct.comm Γ(S,⊤) _ D).injective
  apply hL
  rw [LinearMap.lTensor_comm,LinearMap.lTensor_comm,hxy]

/-- Supplied actual H0 comparisons produce the field square; the checked
ΓSpec/K coefficient bridge then gives flatness by noetherian dévissage. -/
theorem identityDivisorBaseOrderMap_quotient_flat
    [IsNoetherianRing Γ(S,⊤)] {m n : ℕ} (h : m ≤ n)
    [Module.Projective Γ(S,⊤)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (m+1)),⊤)]
    [Module.Projective Γ(S,⊤)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)]
    (hcmp : ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S),
      PositiveNativeH0Comparison A g m ∧ PositiveNativeH0Comparison A g n) :
    Module.Flat Γ(S,⊤)
      (Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1))) := by
  apply flat_cokernel_of_actual_field_maps S
  intro K _ g
  exact A.identityDivisorBaseOrderMap_rTensor_actual_field_injective h g
    (hcmp K g).1 (hcmp K g).2

/-- Over the actual noetherian coefficient ring, finite target sections make
the proved flat quotient finitely presented, hence projective. -/
theorem identityDivisorBaseOrderMap_quotient_finite_projective
    [IsNoetherianRing Γ(S,⊤)] {m n : ℕ} (h : m ≤ n)
    [Module.Projective Γ(S,⊤)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (m+1)),⊤)]
    [Module.Projective Γ(S,⊤)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)]
    [Module.Finite Γ(S,⊤)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)]
    (hcmp : ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S),
      PositiveNativeH0Comparison A g m ∧ PositiveNativeH0Comparison A g n) :
    let Q := Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
      LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1))
    Module.Finite Γ(S,⊤) Q ∧ Module.FinitePresentation Γ(S,⊤) Q ∧
      Module.Projective Γ(S,⊤) Q := by
  let Q := Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
    LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1))
  letI : Module.Flat Γ(S,⊤) Q := A.identityDivisorBaseOrderMap_quotient_flat h hcmp
  letI : Module.Finite Γ(S,⊤) Q := inferInstance
  letI : Module.FinitePresentation Γ(S,⊤) Q := Module.finitePresentation_of_finite _ _
  exact ⟨inferInstance,inferInstance,Module.Flat.projective_of_finitePresentation⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorBaseOrderMap_quotient_finite_projective
