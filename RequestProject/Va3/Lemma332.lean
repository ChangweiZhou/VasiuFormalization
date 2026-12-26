import RequestProject.Conditional.FullPrimeToPSourceConclusion
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Va3 Lemma 3.3.2, stated for a full prime-to-`p` model (input of roadmap step 6)

Source (Va3, `va3.raw` l. 2069–2073): "`G(𝔸_f^p)` permutes transitively the connected components
of `Sh_H(G,X)_ℂ`." Proof in the source: from 3.3.1 and [De1, 2.5] when `G^der` is simply
connected, by passage to the limit, and in general by the trick of [MS, 3.4] ([Mi4, 4.19]).
[De1, 2.5] rests on strong approximation and the Hasse principle for simply connected groups,
which no project checked has formalized (see DELIGNE_115_PLAN.md); so this is a stated input.

The statement is made for the generic fibre `C.generic` of a full model (the role of `Sh_H(G,X)`)
after base change along a geometric point `b : Spec Ω → Spec Frac(O)` with `Ω` algebraically
closed (the role of `ℂ`), for the action of `Γ = G(𝔸_f^p)` through `C.genericAction`.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.ICMGeometry VasiuICM.FiniteLevel

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] {T : HealthyRegularTestClass O}

/-- The geometric generic fibre `C.generic ×_{Frac O} Spec Ω`. -/
abbrev geometricGeneric (C : FullPrimeToPSourceConclusion Γ T) {Ω : Type} [Field Ω]
    (b : Spec (CommRingCat.of Ω) ⟶ genericBase O) : Scheme :=
  pullback C.genericStruct b

/-- The action of `γ ∈ Γ` on the geometric generic fibre. -/
def geometricAction (C : FullPrimeToPSourceConclusion Γ T) {Ω : Type} [Field Ω]
    (b : Spec (CommRingCat.of Ω) ⟶ genericBase O) (γ : Γ) :
    geometricGeneric C b ⟶ geometricGeneric C b :=
  pullback.map _ _ _ _ (C.genericAction γ).toHom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id]; exact (AutOver.toHom_over (C.genericAction γ)).symm)
    (by simp)

/-- **[Va3, Lemma 3.3.2]** for `C` at the geometric point `b`: `Γ` permutes the connected
components of the geometric generic fibre transitively. -/
def Lemma332Statement (C : FullPrimeToPSourceConclusion Γ T) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (b : Spec (CommRingCat.of Ω) ⟶ genericBase O) : Prop :=
  ∀ c c' : ConnectedComponents (geometricGeneric C b),
    ∃ γ : Γ, (geometricAction C b γ).base.hom.continuous.connectedComponentsMap c = c'

end VasiuICM.Va3
