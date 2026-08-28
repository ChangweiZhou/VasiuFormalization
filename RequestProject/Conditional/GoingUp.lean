import RequestProject.Framework
import RequestProject.Kummer

/-!
# Going up: the global assembly, conditional on unformalized geometry (Section 8)

This file formalizes Section 8 of `Vasiu_integral_models_streamlined.tex`
("Going up and the boundary of the 2003 proof").

**Status classification (§14).**  Everything here is *conditional*: the theorems
package the genuinely-proved local Kummer slice (`RequestProject.Verified.*`,
reached through `RequestProject.Kummer.no_vertical_ramification`) together with
scheme-theoretic inputs — purity of the branch locus, pro-étale invariance,
smoothness descent, extension-property descent — that are **not** formalized in
this repository.  Those inputs enter as named hypotheses.

The section's genuine arithmetic core is developed as concrete commutative
algebra in `RequestProject.Kummer` and `RequestProject.Verified`:

* the Kummer value-group index is *computed*
  (`Kummer.kummerValueGroupIndex_eq`), with the triviality criterion
  `Kummer.kummerValueGroupIndex_eq_one_iff`;
* a *generic* lift (a root over `Frac(R)`) forces the exponent to vanish
  (`Verified.generic_kummer_root_forces_exponent_zero`), and the residual cover
  is then finite étale (`Verified.local_kummer_going_up`).

Accordingly the tame going-up theorem `tame_going_up_of_density_purity_and_descent`
*proves*, via `Kummer.no_vertical_ramification`, that component lifting (in its
faithful generic form) forces the cover to be unramified along every component,
and only then feeds that conclusion into the (assumed) purity / pro-étale
smoothness+EP inputs.

## Warning (the unfilled case) — §8.2 of the source

The source records a genuine scope limitation for non-compact preabelian data not
of Vasiu-abelian type: (CL) there follows only from inputs (density of reductions
of special points, or smooth toroidal compactifications) not proved in the
attached source.  The renamed theorem name
`tame_going_up_of_density_purity_and_descent` makes explicit that it is a final
assembly conditional on those global inputs.
-/

open CategoryTheory

namespace VasiuICM.Conditional

section GoingUp

variable {Sch : Type u} [Category Sch] {Gen : Type v} [Category Gen]

/-- **Property (GU) — §8.1 of the source, display `[GU]`.**

The source: "(GU) `𝒩₁` is smooth and the map to an open-and-closed subscheme of
`𝒩` is pro-étale; consequently `𝒩₁` is an integral canonical model."  We
formalize the operative consequence: (GU) for the finite cover `N₁` (with generic
fibre the Shimura variety `Sh₁`) is that `N₁` is an integral canonical model. -/
def GoingUp (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    (Sh₁ : Gen) (N₁ : Sch) : Prop :=
  IsICM genFib Healthy Smooth Sh₁ N₁

/-- **Definition (Component lifting, (CL)) — §8.1 of the source (abstract form).**

The source: "The normalization (8.1) satisfies (CL) if every geometric connected
component `C` of the special fibre of its image in `𝒩` contains the
specialization of a `W(k̄(v))`-valued point whose generic point lifts to `𝒩₁`."

This abstract form is retained for reference and for the residual §8.2 input
statements below.  The *concrete* form actually used in the proof of
`tame_going_up_of_density_purity_and_descent` is carried by the hypotheses of
`RequestProject.Kummer.no_vertical_ramification`, where a lift over a component
supplies an **actual generic root** (an element of `Frac(R)`) of the local Kummer
equation. -/
def ComponentLifting {Comp Pt : Type*} (Component : Comp → Prop)
    (InComponent : Pt → Comp → Prop) (LiftsToCover : Pt → Prop) : Prop :=
  ∀ C, Component C → ∃ x : Pt, InComponent x C ∧ LiftsToCover x

/-- **Proposition (Tame going-up criterion; status: conditional assembly) —
Proposition `prop:tame-going-up`, §8.1.**

The source: "Assume that the generic cover in (8.1) is a solvable Galois cover of
degree prime to `p` and that (CL) holds.  Then (GU) holds."

**Renamed** from `tame_going_up` to `tame_going_up_of_density_purity_and_descent`
to make explicit (protocol Section 14) that this is a *final assembly
conditional*.  The **unformalized inputs** it still consumes are exactly:

1. *density* of the images of the canonical / Witt-vector lifts in the special
   fibre (`GST` Proposition 8.2.2) — stated as the `Open` interface
   `RequestProject.Open.OrdinaryLiftsDenseAffine`;
2. *purity of the branch locus* `[Gr2, Exp. X, Thm. 3.4 (i)]` — the affine
   scheme-theoretic consequence is the structured datum
   `Verified.AffinePurityInput` (`Conditional.ZariskiNagataPurity`);
3. *pro-étaleness* of the normalized tower (the inverse-limit statement above the
   finite-étale levels);
4. *smoothness* descent and the *extension property* descent from the base model.

The **affine finite-level elimination** over one concrete extension `A → B` is
genuinely proved in `RequestProject.Verified.FiniteCoverElimination`
(`etale_of_purity_and_all_vertical_branches_etale`, invoked by
`Conditional.gst_finiteLevel_conditional`); this abstract categorical assembly
still assumes the global versions of inputs 1–4.  The abstract Noetherian
density-versus-component contradiction is in
`RequestProject.Foundations.NoetherianTopology`.

**What is proved.**  The arithmetic/valuation-theoretic heart is genuine: from
the concrete local Kummer data `D` (which carries a discrete valuation ring `R`,
uniformizer `π`, per-component units and exponents, and the tame hypothesis
`ℓ` a unit) and the *faithful generic* component-lifting hypothesis
`hCL_generic` — which supplies, over each component, an actual root `b ∈ Frac(R)`
of the local Kummer equation — `Kummer.no_vertical_ramification` derives that the
cover is unramified along every component.  Its proof runs through
`Verified.generic_kummer_root_forces_exponent_zero` (Priority B, via the Priority
A integrality/extension), so the previously assumed implication
`LiftsToCover x → UnramifiedAt x` is now proved, not hypothesized.

**What remains a geometric input.**  The passage from "no vertical ramification"
to smoothness and the extension property is Vasiu's purity / pro-étale-invariance
argument, outside the present scope; it enters through `smooth_of_unramified` and
`ep_of_unramified`, keyed on the *proved* unramifiedness. -/
theorem tame_going_up_of_density_purity_and_descent {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R]
    (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    {Sh₁ : Gen} (N₁ : Sch)
    (D : Kummer.LocalKummerData R)
    (hCL_generic : ∀ C : D.Comp, ∃ (x : D.Pt) (b : FractionRing R),
      D.InComponent x C ∧
      b ^ D.ℓ =
        algebraMap R (FractionRing R) (D.uAt C) *
        algebraMap R (FractionRing R) D.π ^ (D.exponent C))
    (smooth_of_unramified : (∀ C : D.Comp, D.UnramifiedComp C) → Smooth N₁)
    (ep_of_unramified :
      (∀ C : D.Comp, D.UnramifiedComp C) → HasEP genFib Healthy N₁)
    (hi : genFib.obj N₁ ≅ Sh₁) :
    GoingUp genFib Healthy Smooth Sh₁ N₁ := by
  -- The Kummer valuation theorem: generic component lifts ⇒ no vertical ramification.
  have hunr : ∀ C : D.Comp, D.UnramifiedComp C :=
    Kummer.no_vertical_ramification D hCL_generic
  -- Purity / pro-étale invariance then give smoothness and EP.
  exact ⟨smooth_of_unramified hunr, ep_of_unramified hunr, ⟨hi⟩⟩

/-- **Proposition (Proper case; status: input) — §8.2 of the source.**

The source: "If a finite-level quotient of `𝒩` is proper over `O_{E,(v)}`, then
(CL) holds."  Recorded as an input (the component-transitivity statement belongs
to the global Shimura-variety calculation, not to the local Kummer lemma). -/
def ProperCaseGivesCL {Comp Pt : Type*} (IsProperFiniteLevel : Prop)
    (Component : Comp → Prop) (InComponent : Pt → Comp → Prop)
    (LiftsToCover : Pt → Prop) : Prop :=
  IsProperFiniteLevel → ComponentLifting Component InComponent LiftsToCover

/-- **Proposition (Large-prime case in the 2003 manuscript; status: input) —
§8.2 of the source.**

The source: "the compactification and specialization argument … gives an integer
`N` such that (CL), hence (GU), holds for all `p > N`."  Its shape: a threshold
`N₀` beyond which (CL) holds for every prime `p > N₀`; the existence of that
threshold is the cited input. -/
def LargePrimeGivesCL {Comp Pt : Type*} (Component : Comp → Prop)
    (InComponent : Pt → Comp → Prop) (LiftsToCover : ℕ → Pt → Prop) : Prop :=
  ∃ N₀ : ℕ, ∀ p : ℕ, N₀ < p →
    ComponentLifting Component InComponent (LiftsToCover p)

end GoingUp

end VasiuICM.Conditional
