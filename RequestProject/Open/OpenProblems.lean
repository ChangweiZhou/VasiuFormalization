import Mathlib

/-!
# Open problems: precise statements not yet formalized

This module collects, as **precise but unproved** statements, the parts of
Vasiu's program that are *not* formalized in this repository.  Each item is a
`Prop`-valued definition recording the shape of the intended theorem, so that its
hypotheses and conclusion are explicit and auditable.

**These are `Open` items, not `Verified` ones.**  None of them is proved here;
they are *statements*, deliberately left as `def ... : Prop` so the repository
does not silently pretend they hold.  Nothing in this file is used by the main
dependency chain.  That chain is not unconditional: besides `Verified.*` results
(chiefly `Verified.kummer_specialization_forces_exponent_zero`) it uses
`Conditional.*` assembly lemmas whose geometric inputs are explicit hypotheses.

Sources: `Va2_2003.tex` (§§6.8, 4.3.10, 5.4.2–5.4.8) and the streamlined
manuscript.
-/

namespace VasiuICM.OpenProblems

/-- **Open (Va2 §6.8.6): component lifting for noncompact `D_l^ℍ`.**

The statement that the component-lifting hypothesis (CL) of Lemma 6.8.1 holds for
the remaining simple adjoint data of `D_l^ℍ` type (`l ≥ 4`) whose real group has
no compact factors.  Vasiu marks these cases with an asterisk and refers them to
[Va2]/[Va3]; here they are recorded only as a target.

Modeled abstractly: `IsNoncompactDlH d` selects the datum, and `SatisfiesCL d`
is the (CL) property; the open statement is the implication for all such `d`. -/
def componentLifting_noncompact_DlH
    {Datum : Type*} (IsNoncompactDlH : Datum → Prop) (SatisfiesCL : Datum → Prop) :
    Prop :=
  ∀ d : Datum, IsNoncompactDlH d → SatisfiesCL d

/-- **Open (Va2 §4.3.10): the tensor/Killing-form reductivity theorem.**

The unrestricted assertion that a suitable family of tensors (projector, Killing
form and its inverse, toric projectors) cuts out the reductive integral model as
the stabilizer of ordinary tensor-algebra elements.  `tri_2008.tex` cautions that
the *unrestricted* form of "every reductive integral model is the stabilizer of
ordinary tensor-algebra elements" is not to be used without qualification, so
this is recorded as an open target, not a hypothesis of any proved result.

Modeled abstractly: `IntegralModel G` is the schematic closure, `Stabilizer T`
the stabilizer of the tensor family `T`, and the open statement is their
identification. -/
def tensor_reductivity_4_3_10
    {GrpScheme Tensors : Type*} (IntegralModel : GrpScheme → Prop)
    (Stabilizer : Tensors → GrpScheme → Prop) (T : Tensors) : Prop :=
  ∀ G : GrpScheme, IntegralModel G ↔ Stabilizer T G

/-- **Open (Va2 §§5.4.2–5.4.8): the filtered adjoint Lie-crystal fixed-point
argument.**

The deformation/tangent-space architecture identifying the crystalline
deformation space with the fixed points of a filtered adjoint action on the Lie
crystal.  Recorded as a target; the tangent-space identification `𝔤/𝔭` and the
filtered `F`-crystal machinery are absent from Mathlib.

Modeled abstractly as the existence of an isomorphism between the deformation
functor's tangent space `Tangent` and the fixed-point space `FixedPoints`. -/
def filtered_adjoint_fixedPoints_5_4
    {Space : Type*} (Tangent FixedPoints : Space → Prop) : Prop :=
  ∀ s : Space, Tangent s ↔ FixedPoints s

/-- **Remaining first-principles target (streamlined §7.3): complete good
Hodge covers without supplied standard interfaces.**

The current conditional development constructs every simple classical Dynkin
candidate and folds such covers over a nonempty finite classical factorization
(`goodHodgeCover_classicalAdjoint`).  That theorem is relative to explicit
Deligne, PEL, reflex-field, integral-model, central-extension, and iterated
quasi-product interfaces.  This historical open item is therefore narrower: it
asks for those standard interfaces themselves to be instantiated from first
principles for every preabelian-type datum in the original source's full scope.
It is not a claim that no Dynkin construction exists in the current archive.

Modeled abstractly: `HasGoodHodgeCover d` for a datum `d`; the open statement is
its first-principles existence for every preabelian-type datum `IsPreabelian d`. -/
def good_hodge_covers_from_first_principles_complete
    {Datum : Type*} (IsPreabelian : Datum → Prop) (HasGoodHodgeCover : Datum → Prop) :
    Prop :=
  ∀ d : Datum, IsPreabelian d → HasGoodHodgeCover d

/-- **Open (`GST` Proposition 8.2.2): Zariski density of the images of the
canonical / Witt-vector lifts** (`GST_src/ST.tex`, Subsection 8.2.2, page 151).

Source statement: *"The image `Im(𝒩₁(W(𝔽)) → 𝒩(𝔽))` is Zariski dense in
`𝒩_{k(v)}`."*

This is the **precise open statement** requested by the iteration protocol
(Section 13, deliverable 10), with concrete objects rather than an opaque
`OrdinaryPointsDense : Prop`:

* `SpecialFibre` — the topological space underlying the special fibre `𝒩_{k(v)}`
  of the integral model `𝒩`;
* `WittPoints` — the set of `W(𝔽)`-valued points `𝒩₁(W(𝔽))` of the normalized
  covering `𝒩₁` (equivalently, via `GST` Theorem 1.6.1 and Theorem 1.6.3(a), the
  Sh-canonical lifts, which have complex multiplication);
* `reduction : WittPoints → SpecialFibre` — the specialization map
  `𝒩₁(W(𝔽)) → 𝒩(𝔽) → 𝒩_{k(v)}`, whose image is the set of reductions of the
  canonical lifts;
* `IsConnComponent` — the predicate selecting a (geometrically) connected
  component of `SpecialFibre`; the density is asserted **within every** connected
  component, matching the `G_{ℚ}(𝔸_f^{(p)})`-invariance and connectedness
  qualifications of `GST` §8.2.2–§8.2.3.
The open statement: on each connected component `Comp`, the image of the
reductions of the canonical lifts landing in `Comp` is **dense** in `Comp`.

**Status: `Open`.**  Proving this requires the generalized Serre–Tate ordinary
theory (`GST` Theorem 1.6.1 density part, Theorem 1.6.3(a) complex
multiplication, Lemma 8.2.1 on `0`-dimensional Shimura pairs, and the
connected-component / reciprocity calculation) — none of which is formalized.
The **finite-level consumer** of this density is the affine `Open` interface
`RequestProject.Open.OrdinaryLiftsDenseAffine` (one étale branch per special-
fibre component); this open statement is the missing supplier of that data. -/
def ordinaryLifts_dense_8_2_2
    {WittPoints SpecialFibre : Type*} [TopologicalSpace SpecialFibre]
    (reduction : WittPoints → SpecialFibre)
    (IsConnComponent : Set SpecialFibre → Prop)
    (IsCanonicalLift : WittPoints → Prop) : Prop :=
  ∀ Comp : Set SpecialFibre, IsConnComponent Comp →
    Comp ⊆ closure (Comp ∩ (reduction '' {w | IsCanonicalLift w}))

end VasiuICM.OpenProblems
