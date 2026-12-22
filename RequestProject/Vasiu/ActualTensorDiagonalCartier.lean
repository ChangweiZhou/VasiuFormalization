import RequestProject.Vasiu.AbelianIdentityCartierChart
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Source-only candidate: the actual tensor multiplication diagonal of an affine
smooth curve. No Cartier or comparison premise is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TensorProduct nonZeroDivisors

namespace VasiuICM.ActualTensorDiagonal

variable (K B : Type u) [CommRing K] [CommRing B] [Algebra K B]

abbrev baseMorphism : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K B))

abbrev projection : Spec (CommRingCat.of (B ⊗[K] B)) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[K] B))

abbrev diagonal : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (B ⊗[K] B)) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.lmul' K : B ⊗[K] B →ₐ[K] B).toRingHom)

theorem projection_eq_native_pullback :
    projection K B = (pullbackSpecIso K B B).inv ≫
      pullback.fst (baseMorphism K B) (baseMorphism K B) :=
  (pullbackSpecIso_inv_fst K B B).symm

theorem diagonal_eq_native_diagonal :
    diagonal K B ≫ (pullbackSpecIso K B B).inv =
      pullback.diagonal (baseMorphism K B) :=
  (diagonal_SpecMap K B).symm

theorem diagonal_projection : diagonal K B ≫ projection K B = 𝟙 _ := by
  rw [projection_eq_native_pullback, ← Category.assoc,
    diagonal_eq_native_diagonal, pullback.diagonal_fst]

/-- Smooth relative dimension one is inherited from the ORIGINAL curve by
native base change and the native tensor-product/pullback isomorphism. -/
theorem projection_smooth [SmoothOfRelativeDimension 1 (baseMorphism K B)] :
    SmoothOfRelativeDimension 1 (projection K B) := by
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  haveI : SmoothOfRelativeDimension 1
      (pullback.fst (baseMorphism K B) (baseMorphism K B)) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have h : SmoothOfRelativeDimension (0 + 1)
      ((pullbackSpecIso K B B).inv ≫
        pullback.fst (baseMorphism K B) (baseMorphism K B)) :=
    inferInstance
  simpa only [Nat.zero_add, pullbackSpecIso_inv_fst] using! h

/-- The global-sections comparison is the literal multiplication map μ,
not an arbitrarily chosen ring-homomorphism comparison. -/
theorem diagonal_appTop_square :
    (diagonal K B).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (B ⊗[K] B))).hom ≫
        CommRingCat.ofHom
          (Algebra.TensorProduct.lmul' K : B ⊗[K] B →ₐ[K] B).toRingHom :=
  Scheme.ΓSpecIso_naturality _

/-- Actual affine Cartier chart around each point of the actual tensor
multiplication diagonal; the exact inverse-image affine neighbourhood is
retained for further stalk/localization arguments. The tensor ring need not
be a domain and neither tensor inclusion is assumed injective. -/
theorem exists_affine_cartier_chart
    [SmoothOfRelativeDimension 1 (baseMorphism K B)]
    (q : PrimeSpectrum B) :
    ∃ (V : (Spec (CommRingCat.of B)).affineOpens)
      (W : (Spec (CommRingCat.of (B ⊗[K] B))).affineOpens),
      q ∈ V.1 ∧ (diagonal K B).base q ∈ W.1 ∧
      W.1 ≤ (projection K B) ⁻¹ᵁ V.1 ∧
      (diagonal K B) ⁻¹ᵁ W.1 = V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(Spec (CommRingCat.of (B ⊗[K] B)), W.1),
        (diagonal K B).ker.ideal W = Ideal.span {t} := by
  haveI := projection_smooth K B
  obtain ⟨V, W, hq, hW, hpre, t, ht, hker⟩ :=
    VasiuICM.section_saturated_affine_local_equation
      (projection K B) (diagonal K B) (diagonal_projection K B) q
  refine ⟨V, W, hq, ?_, hW, hpre, t, ht, hker⟩
  change q ∈ (diagonal K B) ⁻¹ᵁ W.1
  rwa [hpre]

end VasiuICM.ActualTensorDiagonal

#print axioms VasiuICM.ActualTensorDiagonal.projection_smooth
#print axioms VasiuICM.ActualTensorDiagonal.exists_affine_cartier_chart
