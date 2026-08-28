import RequestProject.Framework

/-!
# Finite quotients and the abelian-type case (Section 7)

This file formalizes Section 7 of `Vasiu_integral_models_streamlined.tex`
("Finite quotients and the abelian-type case").  We continue to work in the
abstract extension-property framework of `RequestProject.Framework`.

The genuinely *logical* content — that a free finite quotient of an integral
canonical model is again an integral canonical model, once its geometric inputs
(finite-étale-ness and EP-descent, i.e. purity of the branch locus) are
available — is proved here.  The purely geometric inputs of §7 are taken as
named hypotheses, matching the source, which cites them explicitly ("finite
étale purity", "invariant theory produces the scheme quotient").
-/

open CategoryTheory

namespace VasiuICM

section Descent

variable {Sch : Type u} [Category Sch] {Gen : Type v} [Category Gen]

/-- **Lemma (Free quotient) — Lemma `lem:free-quotient`, §7.1.**

The source: "Let `𝒩` be an integral canonical model over an unramified DVR `O`,
and let `Δ` be a finite constant group acting on `𝒩`, commuting with the
prime-to-`p` Hecke action.  Suppose that (1) the action is free at one, hence
every sufficiently small, finite level; (2) the generic quotient is the
required Shimura variety; and (3) the finite-level quotient exists as a scheme.
Then `𝒩/Δ` is an integral canonical model of the generic quotient."

Proof (source): "A free action by a finite constant group is finite étale …
Hence the quotient is smooth and the projection is finite étale.  EP descends
through the projection by finite étale purity …"

The *affine core* of the finiteness of this projection — that `Spec B` is an
integral extension of `Spec B^Δ` for a finite group `Δ` acting on a ring `B` — is
proved over concrete rings in `RequestProject.AffineDescent`
(`fixedSubring_isIntegral`); freeness/étaleness and the global scheme quotient
remain the geometric inputs recorded below.

We keep the source hypothesis that `N` is an integral canonical model
(`hN`), and record the two geometric outputs of the free-action argument as
named hypotheses, exactly as the source cites them:

* `smooth_descends` — smoothness of `Q = 𝒩/Δ` from smoothness of `N` (source:
  "the quotient is smooth", the projection being finite étale);
* `ep_descends` — EP for `Q` "descends through the projection by finite étale
  purity".

Then `Q` is the integral canonical model of the generic quotient `Sh'`
(source hypothesis (2)).  The proof is the genuine assembly: it feeds the EP and
smoothness of `N` (extracted from `hN`) through the descent hypotheses. -/
theorem free_quotient (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    {ShN Sh' : Gen} (N Q : Sch)
    (hN : IsICM genFib Healthy Smooth ShN N)
    (smooth_descends : Smooth N → Smooth Q)
    (ep_descends : HasEP genFib Healthy N → HasEP genFib Healthy Q)
    (hiQ : genFib.obj Q ≅ Sh') :
    IsICM genFib Healthy Smooth Sh' Q :=
  ⟨smooth_descends hN.smooth, ep_descends hN.ep, ⟨hiQ⟩⟩

/-- **Proposition (Downward descent) — Proposition `prop:downward-descent`,
§7.2.**

The source: "Let `p ≥ 5`, and suppose the source model has EP and has the
extended extension property after base change to `V₀ = W(k̄(v))`.  The quotient
map is pro-étale and its target has EP under either of the following
hypotheses: (1) `p ∤ Q` and the source model is quasi-projective; or (2) there
is an auxiliary Hodge datum `(G₂,X₂)` with a good embedding at `p`, with
`G₂^der = G₁^der` and the same adjoint datum."

The substance of the source's proof is the *freeness* of the central action,
established through the filtered adjoint Lie `σ`-crystal (7.1); the two
alternatives (1)/(2) are the two routes to that freeness.  Its geometric output
is that the pro-étale quotient `Q` acquires EP and smoothness, which we take as
the descent hypotheses `ep_descends`, `smooth_descends` (the source's
"finite-level invariant theory gives the quotient scheme, and the extended
extension property of the source descends as in Lemma `lem:free-quotient`").
The conclusion is that `Q` is the integral canonical model of the quotient
datum `Sh'`. -/
theorem downward_descent (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    {ShN Sh' : Gen} (N Q : Sch)
    (hN : IsICM genFib Healthy Smooth ShN N)
    (smooth_descends : Smooth N → Smooth Q)
    (ep_descends : HasEP genFib Healthy N → HasEP genFib Healthy Q)
    (hiQ : genFib.obj Q ≅ Sh') :
    IsICM genFib Healthy Smooth Sh' Q :=
  ⟨smooth_descends hN.smooth, ep_descends hN.ep, ⟨hiQ⟩⟩

/-- **Definition (Relative PEL embedding) — Definition `def:relative-pel`,
§7.3.**

The source: "An inclusion `(G,X) ↪ (G',X')` of Hodge-type data is a *relative PEL
embedding* at `p` if the integral group `G_{ℤ_p}` is the connected centralizer in
`G'_{ℤ_p}` of a torus or of a semisimple `ℤ_p`-subalgebra of endomorphisms.  Once
the integral model for `(G',X')` is known, the model for `(G,X)` is the
corresponding closed centralizer locus; smoothness follows from smoothness of the
integral centralizer."

Modeled as the disjunction of the two defining alternatives: `G_{ℤ_p}` is the
connected centralizer of a torus, or of a semisimple subalgebra of
endomorphisms. -/
def RelativePELEmbedding (IsConnCentralizerOfTorus
    IsConnCentralizerOfSemisimpleAlgebra : Prop) : Prop :=
  IsConnCentralizerOfTorus ∨ IsConnCentralizerOfSemisimpleAlgebra

/-- **Proposition (Good Hodge cover; status: input) — Proposition
`prop:good-cover`, §7.3.**

The source: "Let `(G₀,X₀)` be an adjoint datum of classical abelian type and let
`p ≥ 5` be a prime at which `G₀` is unramified.  There exists a Hodge-type datum
`(G₁,X₁)` with adjoint datum `(G₀,X₀)` such that (1) `G₁` is unramified at `p` and
has an admissible symplectic embedding at `p`; (2) for every Vasiu-abelian datum
`(G,X)` with adjoint datum `(G₀,X₀)`, there is a central isogeny
`G₁^der → G^der`; and (3) the reflex fields and hyperspecial levels are
compatible with the resulting finite maps."

This is the integral version of Deligne's construction, carried out in the source
by case analysis (`A_l, B_l, C_l, D_l^ℝ, D_l^ℍ`); it is used as an input.  We name
its three-part conclusion. -/
def GoodHodgeCover (UnramifiedAdmissibleEmbedding CentralIsogenyToEveryAbelian
    ReflexLevelCompatible : Prop) : Prop :=
  UnramifiedAdmissibleEmbedding ∧ CentralIsogenyToEveryAbelian ∧
    ReflexLevelCompatible

end Descent

end VasiuICM
