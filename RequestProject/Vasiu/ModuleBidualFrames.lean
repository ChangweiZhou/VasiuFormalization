import RequestProject.Vasiu.ModuleBidualEvaluation
import RequestProject.Vasiu.IdealDivisorModuleMap

/-! # Canonical biduality for actual locally framed line modules

Evaluation carries each genuine local frame to its double-dual frame.
The existing sheaf gluing theorem then proves that the canonical bidual map
is an isomorphism whenever these actual frames cover the original scheme.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

/-- Own-domain bidual evaluation is the original local pairing. -/
theorem bidualSection_eval {U : X.Opens} (s : Γ(M, U)) (f : Γ(dual M, U)) :
    localHomEval (bidualSection s) f = localHomEval f s := by
  change localHomEval f (M.presheaf.map (homOfLE (le_refl U)).op s) = _
  have hid : (homOfLE (le_refl U) : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  rw [hid]
  change localHomEval f (M.presheaf.map (𝟙 (op U)) s) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The canonical bidual section is the double dual of the original frame. -/
theorem bidualSection_frame {U : X.Opens} (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) :
    bidualSection ξ = dualFrame (dualFrame ξ hξ) (isFrameOn_dualFrame ξ hξ) := by
  have h := dualSection_eq_eval_smul_dualFrame (bidualSection ξ)
    (dualFrame ξ hξ) (isFrameOn_dualFrame ξ hξ)
  rw [bidualSection_eval, dualFrame_eval_frame, one_smul] at h
  exact h

/-- A genuine frame remains a frame under the canonical bidual map. -/
theorem isFrameOn_bidualSection {U : X.Opens} (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) :
    IsFrameOn (bidualSection ξ) U := by
  rw [bidualSection_frame ξ hξ]
  exact isFrameOn_dualFrame _ _

/-- Local rank-one frames prove the actual canonical bidual map is an isomorphism. -/
theorem toBidual_isIso_of_localFrames
    (hM : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      ∃ ξ : Γ(M, U), IsFrameOn ξ U) : IsIso (toBidual M) := by
  choose U hx ξ hξ using hM
  have hcover : ⨆ x, U x = ⊤ := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  exact isIso_of_isFrameOn_of_iSup_eq_top (toBidual M) U hcover ξ
    (fun x => bidualSection (ξ x)) hξ (fun x => isFrameOn_bidualSection (ξ x) (hξ x))
    (fun _ => rfl)

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.bidualSection_frame
#print axioms AlgebraicGeometry.Scheme.Modules.toBidual_isIso_of_localFrames
