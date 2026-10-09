/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Adapted 2026-10-09 from anthropics/fermats-last-theorem, commit
6e837e75355538c7f80bab5b956861e86c4eacc2:
P2M/Sol/S_NeronModelInfra_smoothnessDefect_affineDilatation_add_one_le_of_isSmoothAt_of_mem_freeLocus.lean
Upstream blob: 59db418ca3c62f8f41b5a8a960d977aa96664b94; donor lines 127–211.
Reuse the accepted global algebra, point algebra and affine global torsion-length
formula in AnthropicNeronSmootheningBound. Retain all mathematical hypotheses
and arguments, including the full index-one-point closure condition.
See Anthropic/{LICENSE,NOTICE,NOS_AFFINE_DEFECT_DROP_SOURCES.json}.
-/
import RequestProject.Reuse.AnthropicUniformSmoothnessDefect
import Mathlib.LinearAlgebra.TensorProduct.Quotient

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TensorProduct
open KaehlerDifferential IsLocalRing AnthropicNeronSmootheningBound

universe u

noncomputable section

namespace AnthropicAffineDefectDrop

theorem smoothnessDefect_Spec_eq {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {R' : Type u} [CommRing R'] [IsLocalRing R'] (φ : A →+* R') :
    smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map (CommRingCat.ofHom φ)) =
      (letI : Algebra A R' := φ.toAlgebra
       Module.length R' (Submodule.torsion R' (R' ⊗[A] Ω[A⁄R]))) := by
  rw [smoothnessDefect_eq_length_torsion_global]
  set Γ' : Type u := ↑(Γ(Spec (CommRingCat.of A), ⊤)) with hΓ
  letI iRΓ : Algebra R Γ(Spec (CommRingCat.of A), ⊤) :=
    globalAlgebra (Spec.map (CommRingCat.ofHom (algebraMap R A)))
  letI iΓR' : Algebra Γ(Spec (CommRingCat.of A), ⊤) R' := globalPointAlgebra (Spec.map (CommRingCat.ofHom φ))
  letI iAR' : Algebra A R' := φ.toAlgebra
  letI iΓA : Algebra Γ(Spec (CommRingCat.of A), ⊤) A := (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.toAlgebra
  haveI : IsScalarTower R Γ(Spec (CommRingCat.of A), ⊤) A := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext; intro r
    change algebraMap R A r = (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
      ((Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply,
      ← CommRingCat.comp_apply (Scheme.ΓSpecIso (CommRingCat.of R)).inv, Iso.inv_hom_id]
    rfl)
  haveI : IsScalarTower Γ(Spec (CommRingCat.of A), ⊤) A R' := IsScalarTower.of_algebraMap_eq' (by
    change ((Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ))).hom.comp
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ _ trivial).hom) =
      φ.comp (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
    rw [← CommRingCat.hom_comp, Scheme.germ_stalkClosedPointTo_Spec]
    rfl)
  haveI : IsLocalization.Away (1 : Γ(Spec (CommRingCat.of A), ⊤)) A :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
  haveI : Algebra.FormallyEtale Γ(Spec (CommRingCat.of A), ⊤) A :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (1 : Γ(Spec (CommRingCat.of A), ⊤)))
  let e₁ : A ⊗[Γ(Spec (CommRingCat.of A), ⊤)] Ω[Γ(Spec (CommRingCat.of A), ⊤)⁄R] ≃ₗ[A] Ω[A⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R Γ(Spec (CommRingCat.of A), ⊤) A
  let e₂ := (e₁.symm.baseChange A R' _ _)
  let e₃ := TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(Spec (CommRingCat.of A), ⊤) A R' R'
    Ω[Γ(Spec (CommRingCat.of A), ⊤)⁄R]
  exact (smoothnessDefect_eq_length_torsion_global.length_torsion_eq_of_equiv' (e₂.trans e₃)).symm

theorem length_torsion_baseChange_kaehler_eq_of_formallyEtale
    (R : Type u) [CommRing R] (A S R' : Type u) [CommRing A] [CommRing S] [CommRing R']
    [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    [Algebra A R'] [Algebra S R'] [IsScalarTower A S R'] [Algebra.FormallyEtale A S] :
    Module.length R' (Submodule.torsion R' (R' ⊗[S] Ω[S⁄R])) =
      Module.length R' (Submodule.torsion R' (R' ⊗[A] Ω[A⁄R])) := by
  let e₁ : S ⊗[A] Ω[A⁄R] ≃ₗ[S] Ω[S⁄R] := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A S
  let e₂ := (e₁.symm.baseChange S R' _ _)
  let e₃ := TensorProduct.AlgebraTensorModule.cancelBaseChange A S R' R' Ω[A⁄R]
  exact smoothnessDefect_eq_length_torsion_global.length_torsion_eq_of_equiv' (e₂.trans e₃)

theorem length_torsion_quotient_mono_of_forall_exists_smul_mem
    {S : Type u} [CommRing S] [IsDomain S] {M : Type u} [AddCommGroup M] [Module S M]
    (N₁ N₂ : Submodule S M) (hle : N₁ ≤ N₂) (htor : ∀ x ∈ N₂, ∃ s : S, s ≠ 0 ∧ s • x ∈ N₁) :
    Module.length S (Submodule.torsion S (M ⧸ N₂)) ≤ Module.length S (Submodule.torsion S (M ⧸ N₁)) := by

  let q : (M ⧸ N₁) →ₗ[S] (M ⧸ N₂) := Submodule.factor hle
  have hq : ∀ y : M ⧸ N₂, y ∈ Submodule.torsion S (M ⧸ N₂) →
      ∃ x ∈ Submodule.torsion S (M ⧸ N₁), q x = y := by
    intro y hy
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N₂ y
    obtain ⟨⟨a, ha⟩, hay⟩ := (Submodule.mem_torsion_iff _).mp hy
    change (a : S) • (Submodule.Quotient.mk m : M ⧸ N₂) = 0 at hay
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hay
    obtain ⟨s, hs, hsm⟩ := htor _ hay
    refine ⟨Submodule.Quotient.mk m, ?_, rfl⟩
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨s * a, mul_ne_zero hs (nonZeroDivisors.ne_zero ha) |>
      mem_nonZeroDivisors_of_ne_zero⟩, ?_⟩
    change (s * (a : S)) • (Submodule.Quotient.mk m : M ⧸ N₁) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mul_smul]
    exact hsm
  let q' : Submodule.torsion S (M ⧸ N₁) →ₗ[S] Submodule.torsion S (M ⧸ N₂) :=
    (q.restrict fun x hx => by
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hx
      exact (Submodule.mem_torsion_iff _).mpr ⟨a, by
        change (a : S) • q x = 0; rw [← map_smul]; change q ((a : S) • x) = 0
        rw [show (a : S) • (x : M ⧸ N₁) = 0 from ha, map_zero]⟩)
  have hq' : Function.Surjective q' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, hxy⟩ := hq y hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact Module.length_le_of_surjective q' hq'

theorem one_tmul_smul_eq {S T : Type u} [CommRing S] [CommRing T] [Algebra S T] {M : Type u} [AddCommGroup M]
    [Module S M] (c : S) (m : M) :
    ((1 : T) ⊗ₜ[S] (c • m) : T ⊗[S] M) = algebraMap S T c • ((1 : T) ⊗ₜ[S] m) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]

end AnthropicAffineDefectDrop

end

