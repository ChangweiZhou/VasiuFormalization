import RequestProject.Framework
import RequestProject.Conditional.CompletedLocalSmoothnessCriterion
import RequestProject.Conditional.HodgeRawTensorActionCompletedLocal
import RequestProject.Conditional.HodgeTwoTierTensorComparison
import RequestProject.Conditional.HodgeSeparatedTensorComparison

/-!
# Purity input, the p-adic bridge, and local deformation (Sections 2.3, 4, 5, 6)

This file formalizes the geometric packages of the source
`Vasiu_integral_models_streamlined.tex` that feed the Hodge-type theorem:

* §2.3 — the purity input for abelian schemes, and base change / pro-étale
  invariance of healthiness and EP;
* §4 — the Siegel normalization and the tensors attached to a point;
* §5 — the `p`-adic divided-power bridge, producing an unramified lift
  (Proposition `prop:bridge-output`);
* §6 — the group-adapted local deformation and the identification of the
  completed local ring (Lemma `lem:tangent`, Proposition
  `prop:completed-local`), giving formal smoothness.

All of these rest on objects absent from Mathlib (abelian schemes, crystalline
cohomology, divided-power algebras, filtered `F`-crystals, reductive group
schemes).  We therefore record each as a *named statement* with a precise
docstring; the main theorem in `RequestProject.Main` uses the packaged output
(`FormalSmoothnessFromAdmissible`) as a hypothesis, matching the source's
"dependency ledger" (§1.3).
-/

open CategoryTheory

namespace VasiuICM

section Bridge

variable {Sch : Type u} [Category Sch] {Gen : Type v} [Category Gen]

/-- **Theorem (Purity for abelian schemes; status: input) — §2.3 of the
source.**

The source: "Let `O` be an unramified mixed-characteristic discrete valuation
ring with residue characteristic `p > 2`.  A regular scheme formally smooth over
`O` is healthy.  More generally, the same extension conclusion holds under the
explicit ramification bound `e < p-1` used by Faltings and Vasiu."

We state exactly this implication: formal smoothness over `O` implies
healthiness.  It is the source of the `smooth ⇒ healthy` fact used in the
uniqueness argument (`RequestProject.Framework.icm_unique`). -/
def PurityForAbelianSchemes (FormallySmoothOverO Healthy : Sch → Prop) : Prop :=
  ∀ Y : Sch, FormallySmoothOverO Y → Healthy Y

/-- **Lemma (Base change and pro-étale invariance) — §2.3 of the source.**

The source: "Let `O → O'` be formally étale.  Healthiness and EP are preserved
and reflected by base change.  If `T' → T` is a pro-étale cover, then `T` has EP
if and only if `T'` has EP."

We record the pro-étale invariance of EP: for a pro-étale cover `T' → T`
(abstract relation `ProEtaleCover`), `T` has EP iff `T'` has EP. -/
def BaseChangeProEtaleInvariance (genFib : Sch ⥤ Gen) (Healthy : Sch → Prop)
    (ProEtaleCover : Sch → Sch → Prop) : Prop :=
  ∀ T T' : Sch, ProEtaleCover T' T →
    (HasEP genFib Healthy T ↔ HasEP genFib Healthy T')

/-- **Proposition (Output of the bridge) — Proposition `prop:bridge-output`,
§5.**

The source: from the ramified point and the divided-power bridge over `R_e` one
obtains, on the unramified lift `A₀/V₀` with `M₀ = H¹_dR(A₀/V₀)`:
(1) integral tensors `u_α ∈ M₀^⊗` for the admissible subfamily, horizontal and
Frobenius invariant; (2) a reductive group `G_{V₀} ⊆ GSp(M₀,ψ₀)`, the reductive
schematic closure of `G_{K₀}`, with reductivity certified by the admissible
subfamily; and (3) a cocharacter `μ₀ : 𝔾_m → G_{V₀}` splitting the Hodge
filtration `M₀ = F¹ ⊕ F⁰`.

We name this implication: admissibility of the tensor family yields the three
outputs (integral horizontal Frobenius-invariant tensors, the reductive
integral group, and the splitting cocharacter). -/
def BridgeOutput (Admissible IntegralHorizontalTensors ReductiveIntegralGroup
    SplittingCocharacter : Prop) : Prop :=
  Admissible →
    IntegralHorizontalTensors ∧ ReductiveIntegralGroup ∧ SplittingCocharacter

namespace Historical

/-- **Historical arbitrary-proposition placeholder for Lemma `lem:tangent`,
§6.2.**

This old declaration merely connected three arbitrary propositions and did
not define the map on `𝔪/𝔪²`.  Production code now uses
`HodgeCotangentComparison.cotangentLinearEquiv` and
`HodgeCompletedLocalPresentation.completedLocalEquiv_ofCotangentComparison`,
which construct and use the actual closed-point cotangent map. -/
def TangentMapIso (SmoothReductiveStabilizer KodairaSpencerInjective
    TangentMapIsIso : Prop) : Prop :=
  SmoothReductiveStabilizer → KodairaSpencerInjective → TangentMapIsIso

/-- **Historical abstract compatibility interface for Proposition (Completed
local ring) — Proposition `prop:completed-local`, §6.2.**

The source: "The homomorphism (6.4) is an isomorphism.  In particular `𝒩` is
formally smooth of relative dimension `d` at `y`."

Proof (source): the tangent-map isomorphism (Lemma `lem:tangent`) and Cohen's
structure theorem make `θ` surjective; both rings are complete local normal
domains of equal dimension `d+1`, so the kernel has height zero, hence vanishes
(a domain has no nonzero height-zero prime).  Thus `θ` is an isomorphism and
`𝒩` is formally smooth at `y`.

We name this implication: the tangent-map isomorphism yields formal smoothness
of `𝒩`. -/
def CompletedLocalIso (TangentMapIsIso : Prop) (FormallySmooth : Sch → Prop)
    (N : Sch) : Prop :=
  TangentMapIsIso → FormallySmooth N

end Historical

/-- **Historical discrete-completion transport, related to Proposition
`prop:completed-local`, §6.2.**

This transports ordinary `Algebra.FormallySmooth` between completed rings.  It
is not the source-faithful criterion used to deduce smoothness of the original
finite-type local algebra from a power-series completion. -/
theorem Historical.completedLocal_formallySmooth
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (e : R ≃ₐ[O] S) [Algebra.FormallySmooth O S] :
    Algebra.FormallySmooth O R :=
  Algebra.FormallySmooth.of_equiv e.symm

/-- **Preferred completed-local equivalence — Proposition
`prop:completed-local`, §6.2.**

The corrected Cohen/Nakayama input, including residue-field surjectivity,
derives the genuine equivalence of the two completed local algebras. -/
noncomputable def completedLocal_equiv
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (D : HodgeCompletedLocalPresentation O R S) :
    R ≃ₐ[O] S :=
  D.completedLocalEquiv Cohen

/-- **Preferred concrete tangent-to-completion bridge — Lemma `lem:tangent`
and Proposition `prop:completed-local`, §6.2.**

This concise wrapper exposes the load-bearing construction: compatibility of
the two actual cotangent spaces with one common model supplies the
Cohen/Nakayama cotangent input and hence the completed-local equivalence. -/
noncomputable def completedLocal_equiv_ofCotangentComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : @HodgeCotangentComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  HodgeCompletedLocalPresentation.completedLocalEquiv_ofCotangentComparison
    Cohen theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison

/-- **Preferred Lie-tangent-to-completion bridge — Lemma `lem:tangent` and
Proposition `prop:completed-local`, §6.2.**

The common model is the actual quotient `𝔤_k/(𝔤_k∩𝔮_k)`, and the slice map is
derived from transversality.  The wrapper then reuses the established
cotangent and Cohen/Nakayama bridge. -/
noncomputable def completedLocal_equiv_ofLieTangentComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : @HodgeLieTangentComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  HodgeCompletedLocalPresentation.completedLocalEquiv_ofLieTangentComparison
    Cohen theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison

/-- **Kodaira–Spencer compatibility completion bridge — Lemma
`lem:tangent` and Proposition `prop:completed-local`, §6.2.**

This wrapper preserves the derived compatibility boundary: an injective actual
Kodaira–Spencer map with exact tensor-Lie range, a transverse slice tangent
identification, and the ambient compatibility diagram.  The Lie tangent
comparison and completed-local equivalence are derived. -/
noncomputable def completedLocal_equiv_ofKodairaSpencerComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : @HodgeKodairaSpencerComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  HodgeCompletedLocalPresentation.completedLocalEquiv_ofKodairaSpencerComparison
    Cohen theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison

/-- **Legacy tensor-equation compatibility completion bridge — Lemma `lem:tangent`
and Proposition `prop:completed-local`, §6.2.**

The exact Kodaira–Spencer range is derived from an actual descended linearized
tensor equation with prequotient kernel `𝔤 + 𝔮`; the established tangent,
cotangent, and completed-local pipeline then supplies the equivalence. -/
noncomputable def completedLocal_equiv_ofTensorEquationComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : @HodgeTensorEquationComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  HodgeCompletedLocalPresentation.completedLocalEquiv_ofTensorEquationComparison
    Cohen theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison

/-- **Preferred raw-tensor-action completion bridge — Lemma `lem:tangent`
and Proposition `prop:completed-local`, §6.2.**

This wrapper starts from indexed raw infinitesimal tensor actions, defines the
tensor Lie algebra as their common kernel, and quotients the target by the
parabolic variation before reusing the established completion pipeline. -/
noncomputable def completedLocal_equiv_ofRawTensorActionComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    {ι : Type uI}
    (comparison : let _ := local_R; let _ := local_S
      HodgeRawTensorActionComparison.{uO, uR, uS, uH, uI, uE}
        theta Hlocal Hres ι) :
    R ≃ₐ[O] S :=
  HodgeCompletedLocalPresentation.completedLocalEquiv_ofRawTensorActionComparison
    Cohen theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison

/-- **Preferred original-local smoothness conclusion — Proposition
`prop:completed-local`, §6.2.**

Smoothness of the original essentially finite-type local algebra follows from
the derived equivalence of completions and the isolated completed-local
smoothness criterion.  This does not claim ordinary formal smoothness of the
completion. -/
theorem local_formallySmooth_of_completedPowerSeries
    {O : Type uO} {A : Type uA} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing A] [CommRing R] [CommRing S]
    [Algebra O A] [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (SmoothCriterion : CompletedLocalSmoothnessCriterionPackage.{uO, uA, uR, uS})
    (D : HodgeLocalSmoothnessPresentation O A R S) :
    Algebra.FormallySmooth O A :=
  D.formallySmooth Cohen SmoothCriterion

/-- **Packaged crystalline-deformation output (dependency ledger, §1.3;
Sections 4–6).**

The source's dependency ledger records that the "Tensor recognition",
"Crystalline comparison", and "Local deformation" packages combine to give
formal smoothness of `𝒩`.  This is the composite of `BridgeOutput`,
`TangentMapIso`, and the historical `Historical.CompletedLocalIso`: an admissible tensor family yields
formal smoothness of the normalization `𝒩`.  It is the single geometric
hypothesis consumed by the Hodge-type theorem. -/
def FormalSmoothnessFromAdmissible (Admissible : Prop)
    (FormallySmooth : Sch → Prop) (N : Sch) : Prop :=
  Admissible → FormallySmooth N

end Bridge

/-- **Preferred two-tier completed-local bridge — Lemma `lem:tangent` and
Proposition `prop:completed-local`, §6.2.**  This concise production wrapper
factors through the repaired two-tier comparison, whose slice and ambient
quotient use the recovered target Lie algebra.  It requires no independent
locus-stabilizer equality. -/
noncomputable def completedLocal_equiv_ofTwoTierTensorComparison
    {O : Type u} {R : Type v} {S : Type w}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{u, v, w})
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : let _ := local_R; let _ := local_S
      HodgeTwoTierTensorComparison theta Hlocal Hres) : R ≃ₐ[O] S :=
  HodgeCompletedLocalPresentation.completedLocalEquiv_ofTwoTierTensorComparison
    Cohen theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison


/-- **Preferred general separated completed-local bridge — Lemma `lem:tangent`
and Proposition `prop:completed-local`, §6.2.**  This production wrapper uses
tierwise invariance and the full locus family's no-extra-symmetries input to
derive Lie recovery; it does not require exact recovery by the admissible tier. -/
noncomputable def completedLocal_equiv_ofSeparatedTensorComparison
    {O : Type u} {R : Type v} {S : Type w}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{u, v, w})
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : let _ := local_R; let _ := local_S
      HodgeSeparatedTensorComparison theta Hlocal Hres) : R ≃ₐ[O] S :=
  HodgeCompletedLocalPresentation.completedLocalEquiv_ofSeparatedTensorComparison
    Cohen theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison

end VasiuICM
