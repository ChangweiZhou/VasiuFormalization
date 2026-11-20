import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_ArchimedeanIdeleModule
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_InfPlaceDecomp_extensionEmbedding_smul_of_ne_one.lean` (source SHA-256 `7b08c2a04c013ff504874facb085b494113676013b82d625fbd8e139ee25bb86`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_InfPlaceDecomp_extensionEmbedding_smul_of_ne_one

set_option autoImplicit false
open NumberField
open scoped NumberField.InfPlaceDecomp

namespace P2mS26A1
open NumberField.InfPlaceDecomp

theorem isConj_embedding_of_ne_one {E K : Type*} [Field E] [Field K] [Algebra E K] {w : InfinitePlace K}
    (σ : decomp E K w) (hσ : σ ≠ 1) : ComplexEmbedding.IsConj w.embedding (σ : K ≃ₐ[E] K) := by
  have h : (σ : K ≃ₐ[E] K) ∈ MulAction.stabilizer (K ≃ₐ[E] K) (InfinitePlace.mk w.embedding) := by
    rw [InfinitePlace.mk_embedding]; exact σ.2
  rcases (InfinitePlace.mem_stabilizer_mk_iff w.embedding (σ : K ≃ₐ[E] K)).1 h with h1 | h2
  · exact absurd (Subtype.ext h1) hσ
  · exact h2

theorem extensionEmbedding_smul_coe {E K : Type*} [Field E] [Field K] [Algebra E K] {w : InfinitePlace K}
    (σ : decomp E K w) (hσ : σ ≠ 1) (y : WithAbs w.1) :
    InfinitePlace.Completion.extensionEmbedding w (σ • (y : w.Completion)) =
      starRingEnd ℂ (InfinitePlace.Completion.extensionEmbedding w (y : w.Completion)) := by
  rw [smul_def, actRingEquiv_coe, InfinitePlace.Completion.extensionEmbedding_coe,
    InfinitePlace.Completion.extensionEmbedding_coe, WithAbs.congr_apply, WithAbs.equiv_apply, WithAbs.equiv_apply]
  change w.embedding ((σ : K ≃ₐ[E] K) y.ofAbs) = _
  exact (isConj_embedding_of_ne_one σ hσ).eq y.ofAbs

end P2mS26A1

open P2mS26A1 NumberField.InfPlaceDecomp in

theorem solution (E K : Type*) [Field E] [Field K] [Algebra E K]
    (w : InfinitePlace K) (σ : NumberField.InfPlaceDecomp.decomp E K w) (hσ : σ ≠ 1) (x : w.Completion) :
    InfinitePlace.Completion.extensionEmbedding w (σ • x) =
      starRingEnd ℂ (InfinitePlace.Completion.extensionEmbedding w x) := by
  refine InfinitePlace.Completion.induction_on _ x ?_ (fun y => extensionEmbedding_smul_coe σ hσ y)
  exact isClosed_eq ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp (NumberField.InfPlaceDecomp.continuous_actRingEquiv σ))
    (Complex.continuous_conj.comp (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous)
