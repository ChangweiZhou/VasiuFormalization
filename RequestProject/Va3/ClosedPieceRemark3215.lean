import RequestProject.Va3.ClosedPieceQuotient

/-!
# Va3 Remark 3.2.15, integral part, at finite level

`remark3215_integral`: for every level `K₁` of `G₁` and every `K₀ ⊇ ϕ(K₁)` there is `K₂ ≤ K₀` with
`ϕ⁻¹ K₂ = K₁` such that the quotient `𝓜/K₁` of the closed piece is an open and closed subscheme of
`C.model/K₂`, compatibly with the projections. This is the finite-level form of Va3 3.2.15
(`Va2.tex` l. 2012-2016: "`M/H` is an open closed subscheme of `M₁/H₀`"). The infinite-level form, `𝓜`
open and closed in `C.model`, fails in general (OPEN-8, the example `G₂ = G₁ × G_m`).
-/

noncomputable section

namespace VasiuICM.Va3.ClosedPieceModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel VasiuICM.ICMGeometry
  VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion VasiuICM.Va3.ClosedPiece

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁] [TotallyDisconnectedSpace Γ₁]
  {T : HealthyRegularTestClass O} {C : FullPrimeToPSourceConclusion Γ T}
  {ϕ : Γ₁ →* Γ} {N : Scheme.{0}} {sN : N ⟶ genericBase O} {ρN : HeckeAction Γ₁ sN}
  {DN : FiniteLevelSystem ρN} {ψ : N ⟶ C.model} (I : Inputs C ϕ DN ψ)

include I

/-- **Va3 3.2.15, integral part, at finite level.** -/
theorem remark3215_integral (K₁ : CompactOpenSubgroup Γ₁) (K₀ : CompactOpenSubgroup Γ)
    (h : K₁.toSubgroup.map ϕ ≤ K₀.toSubgroup) :
    ∃ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ K₀.toSubgroup ∧ K₂.toSubgroup.comap ϕ = K₁.toSubgroup ∧
      ∃ (Z : Scheme.{0}) (q' : model C ψ ⟶ Z) (ι : Z ⟶ (C.levels K₂).Q),
        IsFiniteLevelQuotient (action I) K₁.toSubgroup q' ∧ IsOpenImmersion ι ∧ IsClosedImmersion ι ∧
          q' ≫ ι = incl C ψ ≫ (C.levels K₂).proj := by
  obtain ⟨K₂, hle, ⟨E⟩⟩ := I.embed K₁ K₀ h
  exact ⟨K₂, hle, E.comap_eq, _, q I E, (V I E).ι, isFiniteLevelQuotient_q I E, inferInstance,
    inferInstance, q_ι I E⟩

end VasiuICM.Va3.ClosedPieceModel
