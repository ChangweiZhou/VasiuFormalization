import RequestProject.Vasiu.SchemeClopenIdempotentUnique
import RequestProject.Crystalline.AbelianSchemeCore
import Mathlib.Topology.Connected.Clopen

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM

/-- Connectedness is detected by literal global idempotents, with nonemptiness
retained explicitly. This works for arbitrary, including nonreduced, schemes. -/
theorem scheme_connectedSpace_iff_global_idempotents (X : Scheme.{u}) [Nonempty X] :
    ConnectedSpace X ↔ ∀ e : Γ(X,⊤), IsIdempotentElem e → e = 0 ∨ e = 1 := by
  constructor
  · intro h e he
    letI := h
    obtain hzero | hone := (preconnectedSpace_iff_clopen.mp (inferInstance : PreconnectedSpace X))
      _ (scheme_idempotent_basicOpen_isClopen X e he)
    · left
      apply scheme_basicOpen_injective_on_idempotents X he (by simp [IsIdempotentElem])
      rw [X.basicOpen_zero]
      exact SetLike.coe_injective hzero
    · right
      apply scheme_basicOpen_injective_on_idempotents X he IsIdempotentElem.one
      rw [X.basicOpen_one]
      exact SetLike.coe_injective hone
  · intro h
    apply connectedSpace_iff_clopen.mpr
    refine ⟨inferInstance,?_⟩
    intro s hs
    let U : X.Opens := ⟨s,hs.2⟩
    obtain ⟨e,he,hbasic⟩ := (scheme_isClopen_iff_exists_idempotent X U).mp hs
    obtain rfl | rfl := h e he
    · left
      have hU : U = ⊥ := by rw [← hbasic,X.basicOpen_zero]
      exact congrArg (fun V : X.Opens => (V : Set X)) hU
    · right
      have hU : U = ⊤ := by rw [← hbasic,X.basicOpen_one]
      exact congrArg (fun V : X.Opens => (V : Set X)) hU

/-- The unit section supplies actual nonemptiness of every field fibre. -/
theorem groupScheme_field_fibre_nonempty {S : Scheme.{u}} (G : CommGroupSchemeOver S)
    (K : Type u) [Field K] (t : Spec (.of K) ⟶ S) :
    Nonempty ((pullback G.hom t : Scheme.{u}) : Type u) := by
  let a : Spec (.of K) ⟶ pullback G.hom t :=
    pullback.lift (t ≫ G.one) (𝟙 _) (by simp [Category.assoc,G.one_hom])
  exact ⟨a (IsLocalRing.closedPoint K)⟩

/-- A precise diagnostic, not an idempotent-extension theorem. -/
theorem groupScheme_field_fibre_connected_iff_idempotents
    {S : Scheme.{u}} (G : CommGroupSchemeOver S)
    (K : Type u) [Field K] (t : Spec (.of K) ⟶ S) :
    ConnectedSpace ((pullback G.hom t : Scheme.{u}) : Type u) ↔
      ∀ e : Γ(pullback G.hom t,⊤), IsIdempotentElem e → e = 0 ∨ e = 1 := by
  letI := groupScheme_field_fibre_nonempty G K t
  exact scheme_connectedSpace_iff_global_idempotents _

end VasiuICM
#print axioms VasiuICM.scheme_connectedSpace_iff_global_idempotents
#print axioms VasiuICM.groupScheme_field_fibre_nonempty
#print axioms VasiuICM.groupScheme_field_fibre_connected_iff_idempotents
