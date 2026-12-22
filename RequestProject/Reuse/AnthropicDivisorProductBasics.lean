/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_mul.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: made invertibility of the first divisor an explicit Fact hypothesis. This avoids the general divisor-removal and faithfully-flat Cartier descent closure. Interfaces and comparison proofs adapted for Lean 4.28 using explicit generic/category lemmas, while preserving the divisor construction; modules separate the basic comparisons, geometry, chart modules, localization, and final product.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.Colon
import RequestProject.Reuse.AnthropicDivisorProductAlgebra
import RequestProject.Reuse.AnthropicRelativeDivisor
import RequestProject.Reuse.AnthropicModuleLocalRank
import RequestProject.Reuse.AnthropicModuleFinitePresentation

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AnthropicDivisorSum

section generic

open AlgebraicGeometry.Scheme


universe v in
theorem eq_zero_iff_mem_of_injective {R A : Type v} [CommRing R] [CommRing A]
    (I : Ideal R) (φ : A →+* R ⧸ I) (hφinj : Function.Injective φ)
    (x : A) (y : R) (h : φ x = Ideal.Quotient.mk I y) : x = 0 ↔ y ∈ I := by
  constructor
  · intro hx
    have hq : Ideal.Quotient.mk I y = 0 :=
      h.symm.trans ((congrArg φ hx).trans (map_zero φ))
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  · intro hy
    have hq : Ideal.Quotient.mk I y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    exact hφinj (h.trans (hq.trans (map_zero φ).symm))


theorem isClosedImmersion_inclusion {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) :
    IsClosedImmersion (Scheme.IdealSheafData.inclusion h) := by
  haveI : IsClosedImmersion (Scheme.IdealSheafData.inclusion h ≫ I.subschemeι) := by
    rw [Scheme.IdealSheafData.inclusion_subschemeι]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ I.subschemeι


universe v in

theorem flat_localizedModule_of_flat {R₀ A : Type v} [CommRing R₀] [CommRing A] [Algebra R₀ A]
    (p : Submonoid A)
    {M : Type v} [AddCommGroup M] [Module R₀ M] [Module A M] [IsScalarTower R₀ A M]
    [Module.Flat R₀ M] : Module.Flat R₀ (LocalizedModule p M) := by
  rw [Module.Flat.iff_lTensor_exact]
  intro N N' N'' _ _ _ _ _ _ f g hfg
  have hM : Function.Exact (LinearMap.lTensor M f) (LinearMap.lTensor M g) :=
    Module.Flat.iff_lTensor_exact.mp ‹Module.Flat R₀ M› hfg
  have hM' : Function.Exact (TensorProduct.AlgebraTensorModule.lTensor A M f)
      (TensorProduct.AlgebraTensorModule.lTensor A M g) := by
    simpa only [TensorProduct.AlgebraTensorModule.coe_lTensor] using! hM
  have key := IsLocalizedModule.map_exact p
      (TensorProduct.AlgebraTensorModule.rTensor R₀ N (LocalizedModule.mkLinearMap p M))
      (TensorProduct.AlgebraTensorModule.rTensor R₀ N' (LocalizedModule.mkLinearMap p M))
      (TensorProduct.AlgebraTensorModule.rTensor R₀ N'' (LocalizedModule.mkLinearMap p M))
      (TensorProduct.AlgebraTensorModule.lTensor A M f)
      (TensorProduct.AlgebraTensorModule.lTensor A M g) hM'
  rw [IsLocalizedModule.map_lTensor, IsLocalizedModule.map_lTensor] at key
  simpa only [TensorProduct.AlgebraTensorModule.coe_lTensor] using! key


theorem hom_predicate_seam {Z Y : Scheme.{u}} (q : Z ⟶ Y) (U : Y.Opens)
    (P : ∀ {R S : CommRingCat.{u}}, (R ⟶ S) → Prop) :
    P ((q ∣_ U).appTop) ↔ P (q.appLE U (q ⁻¹ᵁ U) le_rfl) := by
  rw [morphismRestrict_appTop, q.app_eq_appLE, Scheme.Hom.appLE_map]
  exact (Scheme.Hom.appLE_congr (f := q) le_rfl
    (Scheme.Opens.ι_image_top U).symm
    (show q ⁻¹ᵁ U = (q ⁻¹ᵁ U).ι ''ᵁ ((q ∣_ U) ⁻¹ᵁ ⊤) by
      rw [TopologicalSpace.Opens.map_top, Scheme.Opens.ι_image_top]) P).symm



theorem mk_subschemeObjIso_inclusion_appLE {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J) (W : X.affineOpens) :
    CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal W)) ≫ ((I.subschemeObjIso W).inv ≫
      ((Scheme.IdealSheafData.inclusion h).app (I.subschemeι ⁻¹ᵁ W.1) ≫
        J.subscheme.presheaf.map (eqToHom (by
          rw [← Scheme.IdealSheafData.inclusion_subschemeι h]; rfl :
            J.subschemeι ⁻¹ᵁ W.1 =
              Scheme.IdealSheafData.inclusion h ⁻¹ᵁ (I.subschemeι ⁻¹ᵁ W.1))).op) ≫
      (J.subschemeObjIso W).hom) =
    CommRingCat.ofHom (Ideal.Quotient.mk (J.ideal W)) := by
  have h1 := Scheme.Hom.congr_app (Scheme.IdealSheafData.inclusion_subschemeι h) W.1
  rw [Scheme.Hom.comp_app] at h1
  simp only [← Category.assoc]
  rw [← Scheme.IdealSheafData.subschemeι_app, h1]
  simp only [Category.assoc, ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
    op_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Scheme.IdealSheafData.subschemeι_app, Iso.inv_hom_id]


theorem presheaf_map_injective_of_eq {X : Scheme.{u}} {U V : X.Opens} (hUV : U = V)
    (i : Opposite.op V ⟶ Opposite.op U) : Function.Injective (X.presheaf.map i).hom := by
  subst hUV
  obtain rfl : i = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [CategoryTheory.Functor.map_id]
  exact fun a b hab => hab


end generic

end AnthropicDivisorSum

