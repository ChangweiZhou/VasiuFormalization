/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Adapted from P2M/Sol/S_AlgebraicGeometry_Scheme_Hom_isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension.lean
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob ecb347f1db7adcf5483ff0c1262037421ecd2ca1.
Modified 2026-10-09: specialize the local-basis argument to actual Kähler
modules of smooth relative dimension one. Construct frames from proved
bases, use the saved actual kaehlerPullbackMap, and discard every exterior
power, top-form-map and determinant-frame step. Retain the cartesian,
algebra, scalar-tower and smooth-dimension hypotheses.
Source-only preparation; no compiler or axiom check has run.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicKaehlerPullback
import RequestProject.Reuse.AnthropicKaehlerSmoothBasis
import RequestProject.Reuse.AnthropicKaehlerAffinePullback
import RequestProject.Reuse.AnthropicKaehlerAffineRestriction
import RequestProject.Reuse.AnthropicModuleFramePullback
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Etale.Kaehler

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct
universe u
noncomputable section

namespace AnthropicKaehlerBaseChange

theorem isScalarTower_sectionsAlgebra_map {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) {U W : X.Opens} (hW : W ≤ U) :
    letI := f.sectionsAlgebra U; letI := f.sectionsAlgebra W
    letI : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hW).op).hom.toAlgebra
    IsScalarTower A Γ(X, U) Γ(X, W) := by
  letI := f.sectionsAlgebra U; letI := f.sectionsAlgebra W
  letI : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hW).op).hom.toAlgebra
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appLE ⊤ W le_top).hom a =
    (X.presheaf.map (homOfLE hW).op).hom (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appLE ⊤ U le_top).hom a)
  rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.appLE_map]

theorem tensorKaehlerEquiv_one_tmul (R S A B : Type u) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra A B] [Algebra S B] [Algebra R B] [IsScalarTower R A B] [IsScalarTower R S B]
    [Algebra.IsPushout R S A B] (x : Ω[A⁄R]) :
    KaehlerDifferential.tensorKaehlerEquiv R S A B (1 ⊗ₜ x) = KaehlerDifferential.map R S A B x := by
  have h1 : ∀ y, y ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) →
      KaehlerDifferential.tensorKaehlerEquiv R S A B (1 ⊗ₜ y) = KaehlerDifferential.map R S A B y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul, KaehlerDifferential.map_D]
    | zero => simp
    | add y z _ _ hy hz => rw [TensorProduct.tmul_add, map_add, hy, hz, map_add]
    | smul a y _ hy =>
      rw [TensorProduct.tmul_smul, LinearMap.map_smul, ← IsScalarTower.algebraMap_smul B a (1 ⊗ₜ[A] y : B ⊗[A] Ω[A⁄R]),
        LinearEquiv.map_smul, hy, IsScalarTower.algebraMap_smul]
  exact h1 x (by rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top)

theorem appLE_congr' {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V e = f'.appLE U V (h ▸ e) := by
  subst h; rfl

theorem exists_affineOpen_le {X : Scheme.{u}} (O : X.Opens) (x : X) (hx : x ∈ O) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ O := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx O.2
  exact ⟨W, hW, hxW, hWO⟩

end AnthropicKaehlerBaseChange


namespace AlgebraicGeometry.Scheme.Hom

open AnthropicKaehlerBaseChange

/-- A rank-one algebraic Kähler basis on an affine open produces an actual
sheaf frame. The all-subopen assertion is proved by affine gluing. -/
theorem isFrameOn_kaehlerToSections_basis_one
    {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (gY : Y ⟶ Spec (CommRingCat.of A)) {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := gY.sectionsAlgebra U
    ∀ b : Module.Basis (Fin 1) Γ(Y, U) (Ω[Γ(Y, U)⁄A]),
      Scheme.Modules.IsFrameOn (gY.kaehlerToSections U (b 0)) U := by
  letI := gY.sectionsAlgebra U
  intro b
  refine Scheme.Modules.isFrameOn_of_forall_exists_basis_one gY.kaehler
    (fun i => gY.kaehlerToSections U (b i)) ?_
  intro W hWU hW
  letI := gY.sectionsAlgebra W
  letI : Algebra Γ(Y, U) Γ(Y, W) := (Y.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  haveI : IsScalarTower A Γ(Y, U) Γ(Y, W) :=
    isScalarTower_sectionsAlgebra_map gY hWU
  obtain ⟨bW, hbW⟩ :=
    exists_basis_kaehlerDifferential_map_of_isAffineOpen_le gY hU hW hWU b
  let κ : Ω[Γ(Y, W)⁄A] ≃ₗ[Γ(Y, W)] Γ(gY.kaehler, W) :=
    LinearEquiv.ofBijective (gY.kaehlerToSectionsₗ W)
      (kaehlerToSections_bijective_of_isAffineOpen gY hW)
  refine ⟨bW.map κ, fun i => ?_⟩
  rw [Module.Basis.map_apply, hbW]
  exact (AnthropicKaehlerSmoothBasis.res_toSh gY hWU (b i)).symm

/-- The saved actual Kähler pullback map is an isomorphism on a cartesian
square when the original morphism is smooth of relative dimension one.
The proof constructs both local frames from smoothness and base change. -/
theorem isIso_kaehlerPullbackMap_of_isPullback_of_smoothOfRelativeDimension_one
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A))
    (gX : X ⟶ Spec (CommRingCat.of B)) (φ : X ⟶ Y)
    (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [SmoothOfRelativeDimension 1 gY] :
    IsIso (kaehlerPullbackMap gY gX φ hφ.w) := by
  classical
  let θ := kaehlerPullbackMap gY gX φ hφ.w
  have key : ∀ x : X, ∃ (V : X.Opens)
      (p : Γ((Scheme.Modules.pullback φ).obj gY.kaehler, V)),
      x ∈ V ∧ Scheme.Modules.IsFrameOn p V ∧
        Scheme.Modules.IsFrameOn (θ.app V p) V := by
    intro x
    obtain ⟨U₀, hyU₀, e, he⟩ :=
      exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension gY 1 (φ.base x)
    obtain ⟨U, hU, hyU, hUU₀⟩ := exists_affineOpen_le U₀ (φ.base x) hyU₀
    letI algAU : Algebra A Γ(Y, U) := gY.sectionsAlgebra U
    obtain ⟨bU, hbU⟩ := he U hUU₀ hU
    let κU : Ω[Γ(Y, U)⁄A] ≃ₗ[Γ(Y, U)] Γ(gY.kaehler, U) :=
      LinearEquiv.ofBijective (gY.kaehlerToSectionsₗ U)
        (kaehlerToSections_bijective_of_isAffineOpen gY hU)
    let η : Module.Basis (Fin 1) Γ(Y, U) (Ω[Γ(Y, U)⁄A]) := bU.map κU.symm
    have hs := isFrameOn_kaehlerToSections_basis_one gY hU η
    have hp := Scheme.Modules.IsFrameOn.pullbackLocalSection φ hs

    obtain ⟨hV, hPO⟩ :=
      isAffineOpen_preimage_and_isPushout_of_isPullback gY gX φ hφ U hU
    try simp only [Scheme.Hom.appLE_eq_app] at hPO
    letI algBV : Algebra B Γ(X, φ ⁻¹ᵁ U) := gX.sectionsAlgebra (φ ⁻¹ᵁ U)
    letI algUV : Algebra Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) :=
      (φ.app U).hom.toAlgebra
    letI algAV : Algebra A Γ(X, φ ⁻¹ᵁ U) :=
      ((algebraMap B Γ(X, φ ⁻¹ᵁ U)).comp (algebraMap A B)).toAlgebra
    haveI : IsScalarTower A B Γ(X, φ ⁻¹ᵁ U) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower A Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := by
      refine IsScalarTower.of_algebraMap_eq fun a => ?_
      exact (AnthropicKaehlerPullback.OmegaPull.fac_apply gY gX φ hφ.w U a).symm
    haveI : Algebra.IsPushout A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := by
      first
        | exact hPO
        | (convert hPO using 1 <;> try simp only [algAU, algBV, algUV, Scheme.Hom.appLE_eq_app]
           all_goals first
             | (rw [Scheme.Hom.appLE_eq_app]; exact this)
             | (convert this using 4 <;> simp [algUV, Scheme.Hom.appLE_eq_app]))

    let ηV : Module.Basis (Fin 1) Γ(X, φ ⁻¹ᵁ U) (Ω[Γ(X, φ ⁻¹ᵁ U)⁄B]) :=
      (Algebra.TensorProduct.basis Γ(X, φ ⁻¹ᵁ U) η).map
        (KaehlerDifferential.tensorKaehlerEquiv A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U))
    have hηV : ∀ i, ηV i =
        KaehlerDifferential.map A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) (η i) := by
      intro i
      simp only [ηV, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
      exact tensorKaehlerEquiv_one_tmul A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) (η i)
    have hθp : θ.app (φ ⁻¹ᵁ U)
          (Scheme.Modules.pullbackLocalSection φ (gY.kaehlerToSections U (η 0))) =
        gX.kaehlerToSections (φ ⁻¹ᵁ U) (ηV 0) := by
      change (kaehlerPullbackMap gY gX φ hφ.w).app (φ ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app gY.kaehler).app U
            (gY.kaehlerToSections U (η 0))) = _
      rw [kaehlerPullbackMap_unit_kaehlerToSections, hηV]
      rfl
    refine ⟨φ ⁻¹ᵁ U, _, hyU, hp, ?_⟩
    rw [hθp]
    exact isFrameOn_kaehlerToSections_basis_one gX hV ηV

  choose V p hV using key
  change IsIso θ
  refine Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top θ V ?_ p
    (fun x => θ.app (V x) (p x)) (fun x => (hV x).2.1)
    (fun x => (hV x).2.2) (fun x => rfl)
  exact top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (hV x).1⟩

/-- Constructed invertible differential map for the smooth rank-one case.
Its forward morphism is definitionally the saved actual Kähler pullback map. -/
def kaehlerPullbackIsoOfSmoothDimensionOne
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A))
    (gX : X ⟶ Spec (CommRingCat.of B)) (φ : X ⟶ Y)
    (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [SmoothOfRelativeDimension 1 gY] :
    (Scheme.Modules.pullback φ).obj gY.kaehler ≅ gX.kaehler := by
  letI := isIso_kaehlerPullbackMap_of_isPullback_of_smoothOfRelativeDimension_one gY gX φ hφ
  exact asIso (kaehlerPullbackMap gY gX φ hφ.w)

@[simp] theorem kaehlerPullbackIsoOfSmoothDimensionOne_hom
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A))
    (gX : X ⟶ Spec (CommRingCat.of B)) (φ : X ⟶ Y)
    (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [SmoothOfRelativeDimension 1 gY] :
    (kaehlerPullbackIsoOfSmoothDimensionOne gY gX φ hφ).hom =
      kaehlerPullbackMap gY gX φ hφ.w := rfl

end AlgebraicGeometry.Scheme.Hom
end

