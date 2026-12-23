/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Adapted 2026-10-09 from anthropics/fermats-last-theorem, commit
6e837e75355538c7f80bab5b956861e86c4eacc2:
P2M/Sol/S_Algebra_exists_smooth_surjective_localizationAway_basis_kaehlerDifferential_comap_eq_span.lean
Upstream blob: ea5d63c725d50b880d4ad8dedc0bf5f2b2a9bd0e; donor lines 213–314.
The source is split at natural declarations with selected imports and ordinary
helper namespaces. Alias-only donor wrappers are omitted; full hypotheses and
mathematical arguments are retained. Current localization/order APIs are used.
See Anthropic/{LICENSE,NOTICE,NOS_SMOOTH_CHART_SOURCES.json}.
-/
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

open TensorProduct KaehlerDifferential

universe u

namespace AnthropicSmoothChartLifting

theorem linIndep_of_basis_localizedModule
    {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    (J : Ideal A) (t : A ⧸ J) {ι : Type} (w : ι → A)
    (bM : Module.Basis ι (Localization.Away t)
      (LocalizedModule (Submonoid.powers t) ((A ⧸ J) ⊗[A] Ω[A⁄R])))
    (hbM : ∀ i, bM i = LocalizedModule.mkLinearMap (Submonoid.powers t) ((A ⧸ J) ⊗[A] Ω[A⁄R])
      ((1 : A ⧸ J) ⊗ₜ[A] D R A (w i)))
    (S : Type u) [CommRing S] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
    (M : Submonoid A) [IsLocalization M S]
    (ht : IsUnit (algebraMap (A ⧸ J) (S ⧸ J.map (algebraMap A S)) t)) :
    LinearIndependent (S ⧸ J.map (algebraMap A S))
      fun i : ι => (1 : S ⧸ J.map (algebraMap A S)) ⊗ₜ[S] D R S (algebraMap A S (w i)) := by

  letI algLS' : Algebra (Localization.Away t) (S ⧸ J.map (algebraMap A S)) :=
    (Localization.awayLift (algebraMap (A ⧸ J) (S ⧸ J.map (algebraMap A S))) t ht).toAlgebra
  haveI : IsScalarTower (A ⧸ J) (Localization.Away t) (S ⧸ J.map (algebraMap A S)) :=
    IsScalarTower.of_algebraMap_eq fun b =>
      (IsLocalization.Away.lift_eq t ht b).symm

  haveI : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_isLocalization (Rₘ := S) M
  have hbc := IsLocalizedModule.isBaseChange (Submonoid.powers t) (Localization.Away t)
    (LocalizedModule.mkLinearMap (Submonoid.powers t) ((A ⧸ J) ⊗[A] Ω[A⁄R]))

  let E : (S ⧸ J.map (algebraMap A S)) ⊗[Localization.Away t] LocalizedModule (Submonoid.powers t) ((A ⧸ J) ⊗[A] Ω[A⁄R])
      ≃ₗ[S ⧸ J.map (algebraMap A S)] (S ⧸ J.map (algebraMap A S)) ⊗[S] Ω[S⁄R] :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (S ⧸ J.map (algebraMap A S)) _) hbc.equiv.symm).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange (A ⧸ J) (Localization.Away t) (S ⧸ J.map (algebraMap A S))
      (S ⧸ J.map (algebraMap A S)) ((A ⧸ J) ⊗[A] Ω[A⁄R])).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ J) (S ⧸ J.map (algebraMap A S))
      (S ⧸ J.map (algebraMap A S)) Ω[A⁄R]).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A S (S ⧸ J.map (algebraMap A S))
      (S ⧸ J.map (algebraMap A S)) Ω[A⁄R]).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (S ⧸ J.map (algebraMap A S)) _)
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A S)))))
  have key : ∀ i, E ((1 : S ⧸ J.map (algebraMap A S)) ⊗ₜ[Localization.Away t] bM i) =
      (1 : S ⧸ J.map (algebraMap A S)) ⊗ₜ[S] D R S (algebraMap A S (w i)) := by
    intro i
    rw [hbM]
    simp only [E, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
      IsBaseChange.equiv_symm_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, KaehlerDifferential.map_D]
  have li := ((Algebra.TensorProduct.basis (S ⧸ J.map (algebraMap A S)) bM).map E).linearIndependent
  convert li using 1
  funext i
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, key]

end AnthropicSmoothChartLifting

namespace AnthropicSmoothChartLocalization

theorem centre_localized_smooth_and_rank
    (k : Type u) [Field k] (T : Type u) [CommRing T] [Algebra k T] [Algebra.FiniteType k T]
    (𝔮 : Ideal T) [𝔮.IsPrime] (hsmooth : Algebra.IsSmoothAt k 𝔮)
    (r : ℕ) (hrank : Module.finrank 𝔮.ResidueField (𝔮.ResidueField ⊗[T] Ω[T⁄k]) = r)
    (t : T) (ht : t ∉ 𝔮)
    (L : Type u) [CommRing L] [Algebra T L] [IsLocalization.Away t L]
    [Algebra k L] [IsScalarTower k T L] :
    ∃ (𝔮' : Ideal L) (_ : 𝔮'.IsPrime), 𝔮'.comap (algebraMap T L) = 𝔮 ∧
      Algebra.IsSmoothAt k 𝔮' ∧
      Module.finrank 𝔮'.ResidueField (𝔮'.ResidueField ⊗[L] Ω[L⁄k]) = r := by

  have hdisj : Disjoint (Submonoid.powers t : Set T) ↑𝔮 :=
    (Ideal.disjoint_powers_iff_notMem t (Ideal.IsPrime.isRadical ‹𝔮.IsPrime›)).mpr ht
  let 𝔮' : Ideal L := 𝔮.map (algebraMap T L)
  haveI h𝔮' : 𝔮'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) L 𝔮 inferInstance hdisj
  have hcomap : 𝔮'.comap (algebraMap T L) = 𝔮 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers t) L inferInstance hdisj
  refine ⟨𝔮', h𝔮', hcomap, ?_, ?_⟩
  ·
    have hpt : PrimeSpectrum.comap (algebraMap T L) ⟨𝔮', h𝔮'⟩ = ⟨𝔮, inferInstance⟩ :=
      PrimeSpectrum.ext hcomap
    have hmem : (⟨𝔮', h𝔮'⟩ : PrimeSpectrum L) ∈ Algebra.smoothLocus k L := by
      rw [← Algebra.smoothLocus_comap_of_isLocalization (R := k) (A := T) t, Set.mem_preimage, hpt]
      exact hsmooth
    exact hmem
  ·
    haveI : Algebra.FormallyEtale T L := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (M := Submonoid.powers t)
    let κ := 𝔮.ResidueField
    let κ' := 𝔮'.ResidueField

    let j : κ →ₐ[T] κ' :=
      Ideal.ResidueField.mapₐ 𝔮 𝔮' (IsScalarTower.toAlgHom T T L) (by
        change 𝔮 = 𝔮'.comap (algebraMap T L)
        exact hcomap.symm)
    letI : Algebra κ κ' := j.toRingHom.toAlgebra
    haveI : IsScalarTower T κ κ' := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm

    let eΩ : L ⊗[T] Ω[T⁄k] ≃ₗ[L] Ω[L⁄k] := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k T L
    let e1 : κ' ⊗[L] Ω[L⁄k] ≃ₗ[κ'] κ' ⊗[L] (L ⊗[T] Ω[T⁄k]) :=
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl κ' κ') eΩ.symm
    let e2 : κ' ⊗[L] (L ⊗[T] Ω[T⁄k]) ≃ₗ[κ'] κ' ⊗[T] Ω[T⁄k] :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange T L κ' κ' Ω[T⁄k]
    let e3 : κ' ⊗[T] Ω[T⁄k] ≃ₗ[κ'] κ' ⊗[κ] (κ ⊗[T] Ω[T⁄k]) :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange T κ κ' κ' Ω[T⁄k]).symm
    rw [(e1 ≪≫ₗ e2 ≪≫ₗ e3).finrank_eq, Module.finrank_baseChange, hrank]

end AnthropicSmoothChartLocalization

