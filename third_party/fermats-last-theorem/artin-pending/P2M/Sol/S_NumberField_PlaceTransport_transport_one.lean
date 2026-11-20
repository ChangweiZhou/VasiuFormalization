import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceTransport
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_PlaceTransport_transport_one.lean` (source SHA-256 `bb5fe361eafbe6b771b8067eddbe140b0c75089d715808dbe6770956b36d63d1`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_PlaceTransport_transport_one

set_option autoImplicit false
open scoped NumberField.PlaceTransport

theorem solution (E K : Type*) [Field E] [Field K] [NumberField K] [Algebra E K]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (h : (1 : K ≃ₐ[E] K) • w = w) :
    NumberField.PlaceTransport.transport (1 : K ≃ₐ[E] K) h = RingEquiv.refl (w.adicCompletion K) := by
  apply RingEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.adicCompletion.ofCompletion_surjective K w x
  have := UniformSpace.Completion.ext
    (f := fun y => (NumberField.PlaceTransport.transport (1 : K ≃ₐ[E] K) h
      (IsDedekindDomain.HeightOneSpectrum.adicCompletion.ofCompletion y) : w.adicCompletion K))
    (g := fun y => (IsDedekindDomain.HeightOneSpectrum.adicCompletion.ofCompletion y : w.adicCompletion K))
    ((NumberField.PlaceTransport.continuous_transport (1 : K ≃ₐ[E] K) h).comp
      (IsDedekindDomain.HeightOneSpectrum.adicCompletion.continuous_ofCompletion K w))
    (IsDedekindDomain.HeightOneSpectrum.adicCompletion.continuous_ofCompletion K w) fun a => by
      show NumberField.PlaceTransport.transport (1 : K ≃ₐ[E] K) h (a : w.adicCompletion K) = (a : w.adicCompletion K)
      rw [NumberField.PlaceTransport.transport_coe]; rfl
  exact congrFun this y
