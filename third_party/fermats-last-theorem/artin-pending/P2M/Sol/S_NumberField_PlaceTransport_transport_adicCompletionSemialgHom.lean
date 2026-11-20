import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceTransport
import RequestProject.External.FLT.Artin.Definitions.Def_DedekindDomain_Completion_BaseChange
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_PlaceTransport_transport_adicCompletionSemialgHom.lean` (source SHA-256 `87585423efa973808a6926b6995a7d18d9dbf78d2c455a700d2c7457ac63b612`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_PlaceTransport_transport_adicCompletionSemialgHom

set_option autoImplicit false
open scoped NumberField.PlaceTransport

theorem solution (E K : Type*) [Field E] [NumberField E]
    [Field K] [NumberField K] [Algebra E K] (σ : K ≃ₐ[E] K)
    {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)}
    (W W' : v.Extension (NumberField.RingOfIntegers K)) (h : σ • W.1 = W'.1) (y : v.adicCompletion E) :
    NumberField.PlaceTransport.transport σ h (W.adicCompletionSemialgHom E K y) = W'.adicCompletionSemialgHom E K y := by
  have hc1 : Continuous fun y : v.adicCompletion E => NumberField.PlaceTransport.transport σ h (W.adicCompletionSemialgHom E K y) :=
    (NumberField.PlaceTransport.continuous_transport σ h).comp
      (IsDedekindDomain.HeightOneSpectrum.Extension.adicCompletionSemialgHom_continuous E K W)
  have hc2 : Continuous (W'.adicCompletionSemialgHom E K) :=
    IsDedekindDomain.HeightOneSpectrum.Extension.adicCompletionSemialgHom_continuous E K W'
  have hdense : DenseRange (fun a : WithVal (v.valuation E) => (a : v.adicCompletion E)) :=
    (IsDedekindDomain.HeightOneSpectrum.adicCompletion.ofCompletion_surjective E v).denseRange.comp
      UniformSpace.Completion.denseRange_coe
      (IsDedekindDomain.HeightOneSpectrum.adicCompletion.continuous_ofCompletion E v)
  have key := hdense.equalizer hc1 hc2 <| funext fun a => by
    show NumberField.PlaceTransport.transport σ h (W.adicCompletionSemialgHom E K (a : v.adicCompletion E)) =
      W'.adicCompletionSemialgHom E K (a : v.adicCompletion E)
    rw [IsDedekindDomain.HeightOneSpectrum.Extension.adicCompletionSemialgHom_coe,
      IsDedekindDomain.HeightOneSpectrum.Extension.adicCompletionSemialgHom_coe,
      NumberField.PlaceTransport.transport_coe]
    congr 2
    show (WithVal.equiv (W'.1.valuation K)).symm (σ (algebraMap E K a.ofVal)) = _
    rw [AlgEquiv.commutes]
  exact congrFun key y
