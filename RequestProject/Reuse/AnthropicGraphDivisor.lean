/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_prodKerGraph.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: each induction step places the section divisor first, so
only its proved Cartier property is needed. General divisor invertibility,
divisor removal, and faithfully-flat descent are not used.
-/
import RequestProject.Reuse.AnthropicSectionCartier
import RequestProject.Reuse.AnthropicDivisorProduct

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.RelEffCartierDiv

theorem exists_I_eq_prodKerGraph
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {r : ℕ} {T : Scheme.{u}} {g : T ⟶ S}
    (a : Fin r → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g) :
    ∃ D : RelEffCartierDiv f r g, D.I = prodKerGraph f a ha := by
  revert a ha
  induction r with
  | zero =>
    intro a ha
    exact ⟨RelEffCartierDiv.empty f g, by rw [empty_I, prodKerGraph_zero]⟩
  | succ r ih =>
    intro a ha
    obtain ⟨E, hE⟩ := ih (fun i => a i.succ) (fun i => ha i.succ)
    let D : RelEffCartierDiv f 1 g := RelEffCartierDiv.ofPoint f (a 0) (ha 0)
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
    haveI : SmoothOfRelativeDimension 1 (pullback.snd f g) :=
      MorphismProperty.pullback_snd _ _ inferInstance
    haveI : Fact D.I.IsInvertible := ⟨Scheme.Hom.isInvertible_ker_of_comp_eq_id
      (graphOver f (a 0) (ha 0)) (graphOver_snd f (a 0) (ha 0))⟩
    obtain ⟨F, hF⟩ := exists_I_eq_mul_of_isInvertible D E
    refine ⟨{ I := F.I
              isFinite := F.isFinite
              flat := F.flat
              locallyOfFinitePresentation := F.locallyOfFinitePresentation
              finrank_eq := fun t => (F.finrank_eq t).trans (Nat.add_comm 1 r) }, ?_⟩
    change F.I = _
    rw [hF, hE, prodKerGraph_succ]
    rfl

end AlgebraicGeometry.RelEffCartierDiv
