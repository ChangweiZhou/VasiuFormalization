import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_InfinitePlaceTransport
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_InfinitePlaceTransport_transport_trans_transport.lean` (source SHA-256 `00bcf18bf213e6632d172906d443452eaaa6b995a96dbf55336663e4344873f9`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_InfinitePlaceTransport_transport_trans_transport

set_option autoImplicit false

theorem solution (E K : Type*) [Field E] [Field K] [Algebra E K]
    (σ τ : K ≃ₐ[E] K) {w w' w'' : NumberField.InfinitePlace K}
    (h₁ : τ • w = w') (h₂ : σ • w' = w'') (h₃ : (σ * τ) • w = w'') :
    (NumberField.InfinitePlaceTransport.transport τ h₁).trans (NumberField.InfinitePlaceTransport.transport σ h₂)
      = NumberField.InfinitePlaceTransport.transport (σ * τ) h₃ := by
  apply RingEquiv.ext
  intro x
  show NumberField.InfinitePlaceTransport.transport σ h₂ (NumberField.InfinitePlaceTransport.transport τ h₁ x)
    = NumberField.InfinitePlaceTransport.transport (σ * τ) h₃ x
  refine NumberField.InfinitePlace.Completion.induction_on _ x
    (isClosed_eq
      ((NumberField.InfinitePlaceTransport.continuous_transport σ h₂).comp
        (NumberField.InfinitePlaceTransport.continuous_transport τ h₁))
      (NumberField.InfinitePlaceTransport.continuous_transport (σ * τ) h₃))
    fun a => ?_
  change NumberField.InfinitePlaceTransport.transport σ h₂ (NumberField.InfinitePlaceTransport.transport τ h₁ (a : w.Completion))
    = NumberField.InfinitePlaceTransport.transport (σ * τ) h₃ (a : w.Completion)
  rw [NumberField.InfinitePlaceTransport.transport_coe, NumberField.InfinitePlaceTransport.transport_coe,
    NumberField.InfinitePlaceTransport.transport_coe]
  rfl
