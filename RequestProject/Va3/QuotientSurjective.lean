import RequestProject.Conditional.FiniteLevelIntegralModels
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# A quasi-compact level quotient with closed image is surjective

A level quotient `q : X ⟶ Y` (`IsFiniteLevelQuotient`) factors through its scheme-theoretic image
`Y' ⊆ Y`; the factorization `X ⟶ Y'` is invariant, so it descends to `Y ⟶ Y'`, a section of the closed
immersion `Y' ⟶ Y`. Hence `Y' = Y`, the image of `q` is dense, and closed image means surjective.
-/

noncomputable section

namespace VasiuICM.FiniteLevel.IsFiniteLevelQuotient

open AlgebraicGeometry CategoryTheory

variable {Γ : Type} [Group Γ] {S X Y : Scheme.{0}} {f : X ⟶ S} {ρ : HeckeAction Γ f}
  {H : Subgroup Γ} {q : X ⟶ Y}

/-- **A quasi-compact level quotient has dense image.** -/
theorem denseRange (h : IsFiniteLevelQuotient ρ H q) [QuasiCompact q] : DenseRange q.base := by
  have hinv : ∀ γ ∈ H, (ρ γ).toHom ≫ q.toImage = q.toImage := by
    intro γ hγ
    rw [← cancel_mono q.imageι, Category.assoc, Scheme.Hom.toImage_imageι, h.invariant γ hγ]
  set s := h.desc q.toImage hinv
  have hs : s ≫ q.imageι = 𝟙 Y := by
    apply h.hom_ext
    rw [← Category.assoc, h.proj_desc, Scheme.Hom.toImage_imageι, Category.comp_id]
  have : IsSplitEpi q.imageι := ⟨⟨⟨s, hs⟩⟩⟩
  have : IsIso q.imageι := isIso_of_mono_of_isSplitEpi _
  have hker : q.ker = ⊥ := (Scheme.isIso_subschemeι_iff_eq_bot q.ker).1 this
  have hcl := q.support_ker
  rw [hker, Scheme.IdealSheafData.support_bot] at hcl
  intro y
  have : y ∈ closure (Set.range q.base) := by
    rw [← hcl]; trivial
  exact this

/-- **A quasi-compact level quotient with closed image is surjective.** -/
theorem surjective (h : IsFiniteLevelQuotient ρ H q) [QuasiCompact q]
    (hcl : IsClosed (Set.range q.base)) : Function.Surjective q.base := by
  intro y
  have : y ∈ closure (Set.range q.base) := h.denseRange.closure_range ▸ trivial
  rw [hcl.closure_eq] at this
  exact this

end VasiuICM.FiniteLevel.IsFiniteLevelQuotient
