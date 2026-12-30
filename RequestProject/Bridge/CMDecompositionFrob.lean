import RequestProject.Bridge.CMSigmaLocal
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius

/-!
# The decomposition-group Frobenius on a completion, in the form of the local theorem

For an arithmetic Frobenius `σ ∈ Gal(F/E)` at a finite place `w | v` with `F_w / E_v` Galois and
unramified, its continuous extension `σ_w` to `F_w` preserves the valuation, and acts on the
residue field by `x ↦ x ^ q` with `q = # 𝓀[E_v]`, in the form `ReductionAut.σbar` used by the
local theorem `SigmaLocal.exists_mu_sigma_eq_local`.
-/

set_option backward.isDefEq.respectTransparency true

open ValuativeRel IsLocalRing IsDedekindDomain NumberField
open scoped NumberField Pointwise AdicCompletionExtension ValuativeRel WithZero

namespace VasiuICM.TauCetiBridge.DecompositionFrob

local notation "𝒪" => _root_.NumberField.RingOfIntegers

variable {E F : Type*} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]
  (v : HeightOneSpectrum (𝒪 E)) (w : HeightOneSpectrum (𝒪 F)) [w.asIdeal.LiesOver v.asIdeal]

/-- The extension of a decomposition-group element, as a ring automorphism of `F_w`. -/
noncomputable def σw (τ : MulAction.stabilizer (F ≃ₐ[E] F) w.asIdeal) :
    w.adicCompletion F ≃+* w.adicCompletion F :=
  (HeightOneSpectrum.decompositionHom v w τ).toRingEquiv

theorem σw_algebraMap (τ : MulAction.stabilizer (F ≃ₐ[E] F) w.asIdeal) (x : F) :
    σw v w τ (algebraMap F (w.adicCompletion F) x) =
      algebraMap F (w.adicCompletion F) ((τ : F ≃ₐ[E] F) x) :=
  HeightOneSpectrum.decompositionHom_algebraMap (v := v) (w := w) τ x

theorem valuation_σw (τ : MulAction.stabilizer (F ≃ₐ[E] F) w.asIdeal)
    (x : w.adicCompletion F) :
    valuation (w.adicCompletion F) (σw v w τ x) = valuation (w.adicCompletion F) x := by
  have h := HeightOneSpectrum.valued_decompositionHom (v := v) (w := w) τ x
  refine le_antisymm ?_ ?_
  · rw [← Valuation.vle_iff_le, Valuation.vle_iff_le (Valued.v : Valuation _ ℤᵐ⁰)]
    exact h.le
  · rw [← Valuation.vle_iff_le, Valuation.vle_iff_le (Valued.v : Valuation _ ℤᵐ⁰)]
    exact h.ge

/-- **The extended Frobenius reduces to the `q`-power map.** -/
theorem σbar_σw_eq_pow [IsGalois (v.adicCompletion E) (w.adicCompletion F)]
    [TauCeti.IsUnramified (v.adicCompletion E) (w.adicCompletion F)] {σ : F ≃ₐ[E] F}
    (hσ : IsArithFrobAt (𝒪 E) σ w.asIdeal) (x : 𝓀[w.adicCompletion F]) :
    ReductionAut.σbar (valuation (w.adicCompletion F)) (σw v w ⟨σ, hσ.mem_stabilizer⟩)
        (valuation_σw v w _) x = x ^ Nat.card 𝓀[v.adicCompletion E] := by
  have hfr := HeightOneSpectrum.decompositionHom_eq_frobeniusAlgEquiv v w hσ
  have hres := TauCeti.residueField_toAlgEquiv_frobeniusAlgEquiv
    (K := v.adicCompletion E) (L := w.adicCompletion F)
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective
    (R := (valuation (w.adicCompletion F)).valuationSubring) x
  rw [ReductionAut.σbar_residue]
  have h1 := congrArg (fun f ↦ f (IsLocalRing.residue 𝒪[w.adicCompletion F] y)) hres
  simp only [MulSemiringAction.toAlgEquiv_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at h1
  rw [← hfr, ← IsLocalRing.ResidueField.residue_smul] at h1
  let _ : Fintype 𝓀[v.adicCompletion E] := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  convert h1 using 2
  exact Subtype.ext rfl

end VasiuICM.TauCetiBridge.DecompositionFrob
