import RequestProject.Bridge.TauCetiCMNumberField

/-!
# The whole CM order acts on a model of `E_Λ` over one number field

If `g₂, g₃` of `Λ` are algebraic, then for every number field `F₀ ⊆ ℂ` there is a number field
`B ⊇ F₀` containing `g₂, g₃` and a faithful action (`TauCeti.CMAction`) of the multiplier ring
`O = leftOrder Λ` on the Weierstrass curve of `Λ` over `B`, whose base change to `ℂ` is the analytic
action `analyticEndRingHom` (`exists_numberField_cmAction`). The order is finitely generated as a ring
(it embeds in `Λ` by `α ↦ α ω` for a nonzero `ω ∈ Λ`), each generator descends to a common `B`
(`exists_numberField_descent`, iterated), and base change `End_B → End_ℂ` is injective.

CM-4e(i), last step: "the whole order at once over one number field".
-/

set_option backward.isDefEq.respectTransparency true

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge.AnalyticCM

variable {L : PeriodPair}

/-- Transport of a descended endomorphism to a larger field. -/
theorem exists_descent_of_le {B B' : IntermediateField ℚ ℂ} (hle : B ≤ B') (h2 : L.g₂ ∈ B)
    (h3 : L.g₃ ∈ B) (α : L.lattice.leftOrder)
    (ψ : Isogeny.Hom (latticeCurveOver L B h2 h3).toAffine (latticeCurveOver L B h2 h3).toAffine)
    (hψ : ψ.map (algebraMap B ℂ) = analyticEnd L α) :
    ∃ ψ' : Isogeny.Hom (latticeCurveOver L B' (hle h2) (hle h3)).toAffine
        (latticeCurveOver L B' (hle h2) (hle h3)).toAffine,
      ψ'.map (algebraMap B' ℂ) = analyticEnd L α := by
  exact ⟨ψ.map (IntermediateField.inclusion hle).toRingHom,
    (Isogeny.Hom.map_map ψ (IntermediateField.inclusion hle).toRingHom (algebraMap B' ℂ)).trans hψ⟩

/-- **Finitely many multipliers descend to a common number field.** -/
theorem exists_numberField_descent_finset (F₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₀]
    (h2 : IsAlgebraic ℚ L.g₂) (h3 : IsAlgebraic ℚ L.g₃) (S : Finset L.lattice.leftOrder) :
    ∃ (B : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ B) (h2B : L.g₂ ∈ B) (h3B : L.g₃ ∈ B),
      F₀ ≤ B ∧ ∀ α ∈ S, ∃ ψ : Isogeny.Hom (latticeCurveOver L B h2B h3B).toAffine
          (latticeCurveOver L B h2B h3B).toAffine, ψ.map (algebraMap B ℂ) = analyticEnd L α := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨B, hB, h2B, h3B, hF, -⟩ := exists_numberField_descent F₀ h2 h3 1 (by simp)
    exact ⟨B, hB, h2B, h3B, hF, by simp⟩
  | insert a S ha ih =>
    obtain ⟨B, hB, h2B, h3B, hF, hS⟩ := ih
    by_cases ha0 : (a : ℂ) = 0
    · refine ⟨B, hB, h2B, h3B, hF, ?_⟩
      intro α hα
      rcases Finset.mem_insert.1 hα with rfl | hα
      · refine ⟨0, ?_⟩
        rw [Isogeny.Hom.zero_map]
        unfold analyticEnd
        rw [dif_pos ha0]
        rfl
      · exact hS α hα
    · obtain ⟨B', hB', h2B', h3B', hBB', ψ, hψ⟩ := exists_numberField_descent B h2 h3
        (Units.mk0 (a : ℂ) ha0) (Submodule.mem_leftOrder_iff.mp a.property)
      refine ⟨B', hB', h2B', h3B', hF.trans hBB', ?_⟩
      intro α hα
      rcases Finset.mem_insert.1 hα with rfl | hα
      · refine ⟨Isogeny.Hom.ofIsogeny ψ, ?_⟩
        rw [Isogeny.Hom.ofIsogeny_map, hψ]
        unfold analyticEnd
        rw [dif_neg ha0]
        rfl
      · obtain ⟨φ, hφ⟩ := hS α hα
        exact exists_descent_of_le hBB' h2B h3B α φ hφ

/-- **The multiplier ring of a lattice is a finitely generated `ℤ`-module**: it embeds in `Λ` by
`α ↦ α ω₁`. -/
instance finite_leftOrder : Module.Finite ℤ L.lattice.leftOrder := by
  have hω : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  let f : L.lattice.leftOrder →ₗ[ℤ] L.lattice :=
    { toFun := fun α ↦ ⟨(α : ℂ) * L.ω₁, Submodule.mem_leftOrder_iff.mp α.property _
        (Submodule.subset_span (by simp))⟩
      map_add' := fun α β ↦ Subtype.ext (by push_cast; ring)
      map_smul' := fun n α ↦ Subtype.ext (by simp [mul_assoc]) }
  have hf : Function.Injective f := fun α β h ↦ Subtype.ext
    (mul_right_cancel₀ hω (congrArg Subtype.val h))
  haveI : Module.Finite ℤ L.lattice := Module.Finite.span_of_finite ℤ (Set.toFinite _)
  exact Module.Finite.of_injective f hf

/-- **The whole multiplier ring acts on a model of `E_Λ` over one number field.** For algebraic
`g₂, g₃` and any number field `F₀ ⊆ ℂ` there is a number field `B ⊇ F₀` containing `g₂, g₃` and a
faithful action of `O = leftOrder Λ` on the Weierstrass curve of `Λ` over `B` whose base change to
`ℂ` is the analytic action. -/
theorem exists_numberField_cmAction (F₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₀]
    (h2 : IsAlgebraic ℚ L.g₂) (h3 : IsAlgebraic ℚ L.g₃) :
    ∃ (B : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ B) (h2B : L.g₂ ∈ B) (h3B : L.g₃ ∈ B)
      (ι : CMAction L.lattice.leftOrder (latticeCurveOver L B h2B h3B).toAffine),
      F₀ ≤ B ∧ ∀ α, (ι α).map (algebraMap B ℂ) = analyticEndRingHom L α := by
  classical
  obtain ⟨S, hS⟩ := (Module.finite_def.mp (inferInstance : Module.Finite ℤ L.lattice.leftOrder))
  obtain ⟨B, hB, h2B, h3B, hF, hdesc⟩ := exists_numberField_descent_finset F₀ h2 h3 S
  let W := (latticeCurveOver L B h2B h3B).toAffine
  let m : Isogeny.Hom W W →+* Isogeny.Hom L.weierstrassCurve.toAffine
      L.weierstrassCurve.toAffine := Isogeny.Hom.mapRingHom (algebraMap B ℂ)
  have hm : Function.Injective m := Isogeny.Hom.map_injective (algebraMap B ℂ)
  have hall : ∀ α, analyticEndRingHom L α ∈ m.range := by
    let P : AddSubgroup L.lattice.leftOrder :=
      m.range.toAddSubgroup.comap (analyticEndRingHom L).toAddMonoidHom
    have hSP : Submodule.span ℤ (S : Set L.lattice.leftOrder) ≤ P.toIntSubmodule := by
      rw [Submodule.span_le]
      intro α hα
      obtain ⟨ψ, hψ⟩ := hdesc α hα
      exact ⟨ψ, hψ⟩
    intro α
    have : α ∈ P.toIntSubmodule := hSP (hS ▸ Submodule.mem_top)
    exact this
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hm)
  let ρ : L.lattice.leftOrder →+* Isogeny.Hom W W :=
    (e.symm : m.range →+* Isogeny.Hom W W).comp ((analyticEndRingHom L).codRestrict m.range hall)
  have hρ : ∀ α, m (ρ α) = analyticEndRingHom L α := by
    intro α
    have := congrArg Subtype.val (e.apply_symm_apply ⟨_, hall α⟩)
    exact this
  refine ⟨B, hB, h2B, h3B, ⟨ρ, fun α β h ↦ analyticEndRingHom_injective L ?_⟩, hF, hρ⟩
  rw [← hρ, ← hρ, h]

end VasiuICM.TauCetiBridge.AnalyticCM
