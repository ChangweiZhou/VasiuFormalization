/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from P2M/Sol/S_AlgebraicGeometry_Scheme_Hom_smoothLocus_le_preimage_of_isPullback.lean
at 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: split the module-reflection algebra from smooth-locus
descent, narrow imports, and remove donor namespace packaging.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE}.
-/
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.LocalRing.Module

set_option autoImplicit false
noncomputable section
open TensorProduct
universe u
namespace Module

variable {S S' : Type*} [CommRing S] [CommRing S'] [Algebra S S']

noncomputable def locTensorBaseChangeEquiv (M : Type*) [AddCommGroup M] [Module S M]
    (q' : PrimeSpectrum S')
    [Algebra (Localization.AtPrime (q'.comap (algebraMap S S')).asIdeal) (Localization.AtPrime q'.asIdeal)]
    [IsScalarTower S (Localization.AtPrime (q'.comap (algebraMap S S')).asIdeal) (Localization.AtPrime q'.asIdeal)] :
    (Localization.AtPrime q'.asIdeal) ⊗[S'] (S' ⊗[S] M) ≃ₗ[Localization.AtPrime q'.asIdeal]
      (Localization.AtPrime q'.asIdeal) ⊗[Localization.AtPrime (q'.comap (algebraMap S S')).asIdeal]
        ((Localization.AtPrime (q'.comap (algebraMap S S')).asIdeal) ⊗[S] M) :=
  (AlgebraTensorModule.cancelBaseChange S S' (Localization.AtPrime q'.asIdeal) (Localization.AtPrime q'.asIdeal) M).trans
    (AlgebraTensorModule.cancelBaseChange S (Localization.AtPrime (q'.comap (algebraMap S S')).asIdeal)
      (Localization.AtPrime q'.asIdeal) (Localization.AtPrime q'.asIdeal) M).symm

theorem comap_notMem_support_of_notMem_support_baseChange [Module.Flat S S']
    (M : Type*) [AddCommGroup M] [Module S M]
    (q' : PrimeSpectrum S') (hq' : q' ∉ Module.support S' (S' ⊗[S] M)) :
    q'.comap (algebraMap S S') ∉ Module.support S M := by
  set q := q'.comap (algebraMap S S') with hq
  haveI : q'.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver q.asIdeal q'.asIdeal
  haveI : IsLocalHom (algebraMap (Localization.AtPrime q.asIdeal) (Localization.AtPrime q'.asIdeal)) :=
    Localization.isLocalHom_localRingHom q.asIdeal q'.asIdeal (algebraMap S S') Ideal.LiesOver.over
  haveI : Module.FaithfullyFlat (Localization.AtPrime q.asIdeal) (Localization.AtPrime q'.asIdeal) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [Module.notMem_support_iff] at hq' ⊢

  have e₁ := (LocalizedModule.equivTensorProduct q'.asIdeal.primeCompl (S' ⊗[S] M)).toEquiv
  haveI : Subsingleton ((Localization.AtPrime q'.asIdeal) ⊗[S'] (S' ⊗[S] M)) := e₁.symm.subsingleton
  haveI : Subsingleton ((Localization.AtPrime q'.asIdeal) ⊗[Localization.AtPrime q.asIdeal]
      ((Localization.AtPrime q.asIdeal) ⊗[S] M)) :=
    (locTensorBaseChangeEquiv M q').symm.toEquiv.subsingleton
  haveI : Subsingleton ((Localization.AtPrime q.asIdeal) ⊗[S] M) :=
    Module.FaithfullyFlat.lTensor_reflects_triviality (Localization.AtPrime q.asIdeal)
      (Localization.AtPrime q'.asIdeal) _
  exact (LocalizedModule.equivTensorProduct q.asIdeal.primeCompl M).toEquiv.subsingleton

theorem comap_mem_freeLocus_of_mem_freeLocus_baseChange [Module.Flat S S']
    (N : Type*) [AddCommGroup N] [Module S N] [Module.FinitePresentation S N]
    (q' : PrimeSpectrum S') (hq' : q' ∈ Module.freeLocus S' (S' ⊗[S] N)) :
    q'.comap (algebraMap S S') ∈ Module.freeLocus S N := by
  set q := q'.comap (algebraMap S S') with hq
  haveI : q'.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver q.asIdeal q'.asIdeal
  haveI : IsLocalHom (algebraMap (Localization.AtPrime q.asIdeal) (Localization.AtPrime q'.asIdeal)) :=
    Localization.isLocalHom_localRingHom q.asIdeal q'.asIdeal (algebraMap S S') Ideal.LiesOver.over
  haveI : Module.FaithfullyFlat (Localization.AtPrime q.asIdeal) (Localization.AtPrime q'.asIdeal) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [Module.mem_freeLocus_iff_tensor _ (Localization.AtPrime q'.asIdeal)] at hq'
  rw [Module.mem_freeLocus_iff_tensor _ (Localization.AtPrime q.asIdeal)]
  haveI := hq'
  haveI : Module.Free (Localization.AtPrime q'.asIdeal)
      ((Localization.AtPrime q'.asIdeal) ⊗[Localization.AtPrime q.asIdeal]
        ((Localization.AtPrime q.asIdeal) ⊗[S] N)) :=
    Module.Free.of_equiv (locTensorBaseChangeEquiv N q')
  haveI : Module.Flat (Localization.AtPrime q.asIdeal) ((Localization.AtPrime q.asIdeal) ⊗[S] N) :=
    Module.Flat.of_flat_tensorProduct (Localization.AtPrime q.asIdeal) _ (Localization.AtPrime q'.asIdeal)
  exact Module.free_of_flat_of_isLocalRing

end Module

