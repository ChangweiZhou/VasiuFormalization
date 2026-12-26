import RequestProject.Conditional.FullPrimeToPSourceConclusion
import RequestProject.Conditional.CorrectedPreabelianTransferBase
import RequestProject.Concrete.AdelicLevel
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import RequestProject.Conditional.CorrectedPreabelianTransferDataCore
import RequestProject.Concrete.ReductiveGroupSchemeSGA3

/-!
# Va3 3.2.3 and Lemma 6.2.3, stated as in the paper

Source: Vasiu, *Integral canonical models of Shimura varieties of preabelian type*,
arXiv math/0307098 (file `Va2.tex` of v1): Definitions 3.2.3 (l. 1593–1630) and Lemma 6.2.3
(l. 4705–4714).

**3.2.3.** An integral model of `Sh_H(G,X)` over `O` is a faithfully flat `O`-scheme `𝓜` with a
continuous `G(𝔸_f^p)`-action and a `G(𝔸_f^p)`-equivariant isomorphism `𝓜_L ≅ Sh_H(G,X)_L` (1); it is
smooth if below some compact open `H₀ ⊆ G(𝔸_f^p)` the quotients are smooth of finite type with
finite étale transitions (2); it has the EP (3); an integral canonical model is a smooth integral
model over `O_(v)` with the EP (6). Here `H = H_p` is a compact open subgroup of `G(ℚ_p)` and
`Sh_H(G,X) = Sh(G,X)/H` is the all-level object over the reflex field.

`FullPrimeToPSourceConclusion` already carries every clause of (1), (2), (3) for a model `𝓜` and a
generic object; what it leaves free is *which* generic object. `IsIntegralCanonicalModelOf` below
fixes it to the given `Sh_H(G,X)` with its `G(𝔸_f^p)`-action. The statements are made for groups
and data in universe `0`, where `G(𝔸_f^p)` and the schemes over `O_(v)` live together. Va3 takes the existence of the
generic object from Deligne and Milne; it enters here as `AllLevelGenericShimura` data, tied to the
finite-level varieties of a `ModelGeometryBoundary` at the levels `H_p × K^p`.

**6.2.3.** For two quadruples `(G_i, X_i, H_i, v_i)` with the same derived group and the same
adjoint quadruple, `Sh_p(G_1,X_1,H_1)` exists and has the EP iff `Sh_p(G_2,X_2,H_2)` does; and then
the connected components of the two integral canonical models over the common strict
henselization `O_(v_1)^sh = O_(v_2)^sh` are isomorphic. `Va3Lemma623Statement` states exactly this,
with the common derived group and the common adjoint quadruple supplied as data
(`Va3Lemma623Comparison`). The repository's older `Va3Lemma623TransferTheorem` is the GST 8.2.4
transfer built from the proof of 6.2.3, not this statement.

These are statements (definitions of propositions); nothing here is assumed or proved.
This is part of roadmap step 5.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory ICMGeometry FiniteLevel NumberField

/-! ## Levels `H_p × K^p` -/

/-- The `p`-component `𝔸_f → ℚ_p` of a finite adele of `ℚ`. -/
def finiteAdelePComponent (p : ℕ) (hp : p.Prime) :
    RationalFiniteAdeleRing →ₐ[ℚ] RationalPadicField p hp :=
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, hp⟩
  haveI : Fact (Nat.Prime ((⟨p, hp⟩ : Nat.Primes) : ℕ)) := ⟨hp⟩
  let ev : RationalFiniteAdeleRing →+* v.adicCompletion ℚ :=
    RestrictedProduct.evalRingHom
      (fun w : IsDedekindDomain.HeightOneSpectrum ℤ ↦ w.adicCompletion ℚ) v
  (((Padic.adicCompletionEquiv ℤ ⟨p, hp⟩).symm :
      v.adicCompletion ℚ →+* ℚ_[((⟨p, hp⟩ : Nat.Primes) : ℕ)]).comp ev).toRatAlgHom

/-- The level `H_p × K^p ⊆ G(𝔸_f)`: the finite adeles whose `p`-component lies in `H_p` and
whose prime-to-`p` part lies in `K^p`. -/
def productLevel {p : ℕ} {hp : p.Prime} {G : AffineGroupHopf.{0, 0} ℚ}
    (Hp : PAdicLevel p hp G) (K : Subgroup (G.Points (RationalAwayFromPAdeleRing p hp))) :
    FiniteAdelicLevel G where
  subgroup :=
    Hp.subgroup.comap (AffineGroupHopf.Points.mapAlg G (finiteAdelePComponent p hp)) ⊓
      K.comap (AffineGroupHopf.Points.mapAlg G (rationalFiniteAdeleAwayRestrictionAlgHom p hp))

theorem mem_productLevel {p : ℕ} {hp : p.Prime} {G : AffineGroupHopf.{0, 0} ℚ}
    (Hp : PAdicLevel p hp G) (K : Subgroup (G.Points (RationalAwayFromPAdeleRing p hp)))
    (g : G.Points RationalFiniteAdeleRing) :
    g ∈ (productLevel Hp K).subgroup ↔
      AffineGroupHopf.Points.mapAlg G (finiteAdelePComponent p hp) g ∈ Hp.subgroup ∧
        AffineGroupHopf.Points.mapAlg G (rationalFiniteAdeleAwayRestrictionAlgHom p hp) g ∈ K :=
  Iff.rfl

theorem productLevel_mono {p : ℕ} {hp : p.Prime} {G : AffineGroupHopf.{0, 0} ℚ}
    (Hp : PAdicLevel p hp G) {K₁ K₂ : Subgroup (G.Points (RationalAwayFromPAdeleRing p hp))}
    (h : K₁ ≤ K₂) : (productLevel Hp K₁).subgroup ≤ (productLevel Hp K₂).subgroup :=
  fun _ hg => ⟨hg.1, h hg.2⟩

/-! ## Quadruples `(G, X, H, v)` -/

/-- A Shimura quadruple `(G, X, H, v)` of [Va3, 3.2.6]: a Shimura pair `(G, X)`, a hyperspecial
subgroup `H = G_{ℤ_p}(ℤ_p)` of `G(ℚ_p)` attached to a reductive model of `G` over `ℤ_(p)`, and a
prime `v` of the reflex field `E(G, X)` over `p`.

Reductivity of the model is recorded as: split reductive (in the SGA 3-oriented sense of
`IsSplitReductiveSGA3`) after a faithfully flat étale base change. This is what "reductive over
`ℤ_(p)`" means for the unramified groups of Va3 (they split over `W(𝔽_q)`, finite étale over
`ℤ_p`). -/
structure Quadruple (p : ℕ) (hp : p.Prime) (S : ShimuraDatumBoundary.{0}) where
  /-- `G`. -/
  group : AffineGroupHopf.{0, 0} ℚ
  /-- `X`. -/
  datum : S.Datum
  /-- `(G, X)` is a Shimura pair. -/
  isShimuraPair : S.IsShimuraPair group datum
  /-- The reductive model `G_{ℤ_(p)}`. -/
  integralModel : IntegralModelAtP p hp group
  /-- The model is reductive: split reductive after a faithfully flat étale base change. -/
  modelReductive : ∃ (R : Type) (_ : CommRing R) (_ : Algebra (IntLocalizedAt p hp) R),
    Algebra.Etale (IntLocalizedAt p hp) R ∧ Module.FaithfullyFlat (IntLocalizedAt p hp) R ∧
      AffineGroupHopf.IsSplitReductiveSGA3.{0, 0} (integralModel.model.baseChange R)
  /-- `H ⊆ G(ℚ_p)`. -/
  level : PAdicLevel p hp group
  /-- `H = G_{ℤ_(p)}(ℤ_p)`: the level is hyperspecial for the model. -/
  level_eq : level.subgroup = integralModel.padicIntegralLevel
  /-- `v`, a prime of `E(G, X)`. -/
  prime : ReflexPrimeDatum (S.reflexField datum)
  /-- `v` divides `p`. -/
  prime_dvd_p : ((p : ℤ) : 𝓞 (S.reflexField datum).field) ∈ prime.prime

namespace Quadruple

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{0}} (Q : Quadruple p hp S)

/-- `G(𝔸_f^p)`. -/
abbrev AwayPoints : Type := Q.group.Points (RationalAwayFromPAdeleRing p hp)

/-- The topology on `G(𝔸_f^p)`. -/
instance awayTopology : TopologicalSpace Q.AwayPoints :=
  AffineGroupHopf.Points.evaluationTopology Q.group (RationalAwayFromPAdeleRing p hp)

/-- `O_(v)`. -/
abbrev O : Type := Q.prime.localRing

end Quadruple

/-! ## [Va3, 3.2.3]: integral canonical models of the given `Sh_H(G, X)` -/

/-- **[Va3, 3.2.3 6)], with the generic object fixed.** `C` is an integral canonical model over
`O_(v)` (smooth integral model with the EP, for the boundary's healthy regular test class at `v`)
*of the given* `Sh_H(G, X)`: for every compact open `K^p ⊆ G(𝔸_f^p)`, the generic fibre of
`𝓜/K^p` is the boundary's Shimura variety of `G` at the level `H × K^p`, over `Frac O_(v)`.

Since `𝓜` is the inverse limit of the `𝓜/K^p` (`C.isLimitOfLevels`) and `Sh_H(G, X)` is the inverse
limit of the `Sh_{H × K^p}(G, X)`, this is the identification `𝓜_L ≅ Sh_H(G, X)_L` of
[Va3, 3.2.3 1)] made levelwise. Compatibility with the Shimura-side transition maps is not
stated: the boundary supplies them only through `finiteMapFunctoriality`, which needs a
`FiniteShimuraQuadrupleMap` for the identity of `G`. -/
structure IsIntegralCanonicalModelOf {S : ShimuraDatumBoundary.{0}} (B : ModelGeometryBoundary S)
    {p : ℕ} {hp : p.Prime} (Q : Quadruple p hp S)
    (C : @FullPrimeToPSourceConclusion Q.O _ Q.AwayPoints _ Q.awayTopology
      (B.healthyRegularTestClass (S.reflexField Q.datum) Q.prime)) : Type 1 where
  /-- The generic fibre of `𝓜/K^p` is `Sh_{H × K^p}(G, X)`. -/
  levelGenericIso : ∀ K : @CompactOpenSubgroup Q.AwayPoints _ Q.awayTopology,
    genericFibre (C.levels K).structMor ≅
      (B.genericShimuraVariety Q.group (productLevel Q.level K.toSubgroup) Q.datum
        (S.reflexField Q.datum) Q.prime).carrier
  /-- The identification is over `Frac O_(v)`. -/
  levelGenericIso_over : ∀ K : @CompactOpenSubgroup Q.AwayPoints _ Q.awayTopology,
    (levelGenericIso K).hom ≫
        (B.genericShimuraVariety Q.group (productLevel Q.level K.toSubgroup) Q.datum
          (S.reflexField Q.datum) Q.prime).structureMorphism =
      genericFibreStruct (C.levels K).structMor

/-- **`Sh_p(G, X, H)` exists and has the EP** ([Va3, 3.2.3 6)] and the hypothesis of 6.2.3):
some integral canonical model of the given `Sh_H(G, X)` over `O_(v)` exists. -/
def ExistsICM {S : ShimuraDatumBoundary.{0}} (B : ModelGeometryBoundary S)
    {p : ℕ} {hp : p.Prime} (Q : Quadruple p hp S) : Prop :=
  ∃ C : @FullPrimeToPSourceConclusion Q.O _ Q.AwayPoints _ Q.awayTopology
      (B.healthyRegularTestClass (S.reflexField Q.datum) Q.prime),
    Nonempty (IsIntegralCanonicalModelOf B Q C)

/-! ## [Va3, Lemma 6.2.3] -/

/-- The hypotheses of [Va3, 6.2.3] on two quadruples: `G₁^der = G₂^der` and the same adjoint
quadruple `(G₀, X₀, H₀, v₀)`. The derived groups are closed subgroups with an isomorphism between
them that is compatible with the maps to `G₀`; the maps `G_i → G₀` carry `X_i` to `X₀ = X_i^ad`
and `H_i` into `H₀`; and `v_i` lies over `v₀`. -/
structure Lemma623Comparison {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{0}}
    (Q₁ Q₂ : Quadruple p hp S) where
  /-- The adjoint quadruple `(G₀, X₀, H₀, v₀)`. -/
  adjoint : Quadruple p hp S
  /-- `X₀` is the adjoint datum of `X₁`. -/
  adjointDatum₁ : adjoint.datum = S.adjointDatum Q₁.datum
  /-- `X₀` is the adjoint datum of `X₂`. -/
  adjointDatum₂ : adjoint.datum = S.adjointDatum Q₂.datum
  /-- `(G₁, X₁) → (G₀, X₀)`. -/
  toAdjoint₁ : ShimuraPairMap S Q₁.group adjoint.group Q₁.datum adjoint.datum
  /-- `(G₂, X₂) → (G₀, X₀)`. -/
  toAdjoint₂ : ShimuraPairMap S Q₂.group adjoint.group Q₂.datum adjoint.datum
  /-- `H₁ ↦ H₀`. -/
  level₁ : Q₁.level.MapsTo adjoint.level toAdjoint₁.hom
  /-- `H₂ ↦ H₀`. -/
  level₂ : Q₂.level.MapsTo adjoint.level toAdjoint₂.hom
  /-- `E(G₀, X₀) ⊆ E(G₁, X₁)`. -/
  reflex₁ : (S.reflexField adjoint.datum).field ≤ (S.reflexField Q₁.datum).field
  /-- `E(G₀, X₀) ⊆ E(G₂, X₂)`. -/
  reflex₂ : (S.reflexField adjoint.datum).field ≤ (S.reflexField Q₂.datum).field
  /-- `v₁` lies over `v₀`. -/
  prime₁ : adjoint.prime.LiesOver reflex₁ Q₁.prime
  /-- `v₂` lies over `v₀`. -/
  prime₂ : adjoint.prime.LiesOver reflex₂ Q₂.prime
  /-- `G₁^der`. -/
  derived₁ : Q₁.group.ClosedSubgroup
  /-- `G₂^der`. -/
  derived₂ : Q₂.group.ClosedSubgroup
  /-- `G₁^der → G₂^der`. -/
  derivedHom : AffineGroupHopf.Hom derived₁.toAffineGroup derived₂.toAffineGroup
  /-- `G₂^der → G₁^der`. -/
  derivedInv : AffineGroupHopf.Hom derived₂.toAffineGroup derived₁.toAffineGroup
  derivedHom_inv : derivedInv.comp derivedHom = AffineGroupHopf.Hom.id _
  derivedInv_hom : derivedHom.comp derivedInv = AffineGroupHopf.Hom.id _
  /-- The identification `G₁^der = G₂^der` is over `G₀`. -/
  derived_over : toAdjoint₂.hom.comp (derived₂.inclusion.comp derivedHom) =
    toAdjoint₁.hom.comp derived₁.inclusion

/-- A common strict henselization `O_(v₁)^sh = O_(v₂)^sh`: a strictly henselian local ring with
local, formally étale maps from `O_(v₁)` and `O_(v₂)` that agree on `O_(v₀)`. -/
structure CommonStrictHenselization {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{0}}
    {Q₁ Q₂ : Quadruple p hp S} (c : Lemma623Comparison Q₁ Q₂) where
  carrier : Type
  [commRing : CommRing carrier]
  [localRing : IsLocalRing carrier]
  [henselian : HenselianLocalRing carrier]
  [residueSepClosed : IsSepClosed (IsLocalRing.ResidueField carrier)]
  map₁ : Q₁.O →+* carrier
  map₂ : Q₂.O →+* carrier
  [map₁_local : IsLocalHom map₁]
  [map₂_local : IsLocalHom map₂]
  map₁_formallyEtale : letI := map₁.toAlgebra; Algebra.FormallyEtale Q₁.O carrier
  map₂_formallyEtale : letI := map₂.toAlgebra; Algebra.FormallyEtale Q₂.O carrier
  map_agree : map₁.comp (ReflexPrimeDatum.localizationHom c.prime₁) =
    map₂.comp (ReflexPrimeDatum.localizationHom c.prime₂)

attribute [instance] CommonStrictHenselization.commRing CommonStrictHenselization.localRing
  CommonStrictHenselization.henselian

/-- The extension `𝓜 ×_{O} R` of a model along `O → R`. -/
noncomputable def extendTo {O R : Type} [CommRing O] [CommRing R] {M : Scheme.{0}}
    (f : M ⟶ baseScheme O) (φ : O →+* R) : Scheme.{0} :=
  Limits.pullback f (Spec.map (CommRingCat.ofHom φ))

/-- Its structure morphism to `Spec R`. -/
noncomputable def extendToStruct {O R : Type} [CommRing O] [CommRing R] {M : Scheme.{0}}
    (f : M ⟶ baseScheme O) (φ : O →+* R) : extendTo f φ ⟶ Spec (CommRingCat.of R) :=
  Limits.pullback.snd f (Spec.map (CommRingCat.ofHom φ))

/-- A connected component of a scheme: a nonempty connected clopen open subscheme. -/
structure ConnectedComponentOpen (X : Scheme.{0}) where
  U : X.Opens
  isClopen : IsClopen (U : Set X)
  connected : _root_.IsConnected (U : Set X)

/-- Every connected component of `𝓜₁ ×_{O_(v₁)} R` is isomorphic over `R` to a connected component
of `𝓜₂ ×_{O_(v₂)} R`. -/
def ComponentsEmbedOver {O₁ O₂ R : Type} [CommRing O₁] [CommRing O₂] [CommRing R]
    {M₁ M₂ : Scheme.{0}} (f₁ : M₁ ⟶ baseScheme O₁) (f₂ : M₂ ⟶ baseScheme O₂)
    (φ₁ : O₁ →+* R) (φ₂ : O₂ →+* R) : Prop :=
  ∀ c₁ : ConnectedComponentOpen (extendTo f₁ φ₁), ∃ c₂ : ConnectedComponentOpen (extendTo f₂ φ₂),
    ∃ e : (c₁.U : Scheme.{0}) ≅ (c₂.U : Scheme.{0}),
      e.hom ≫ c₂.U.ι ≫ extendToStruct f₂ φ₂ = c₁.U.ι ≫ extendToStruct f₁ φ₁

/-- **[Va3, Lemma 6.2.3], as stated in the paper.** For two quadruples with the same derived group
and the same adjoint quadruple, `Sh_p(G₁, X₁, H₁)` exists and has the EP iff
`Sh_p(G₂, X₂, H₂)` does; and for any two such integral canonical models, the connected components
of their extensions to the common strict henselization `O_(v₁)^sh = O_(v₂)^sh` are isomorphic. -/
def Lemma623Statement {S : ShimuraDatumBoundary.{0}} (B : ModelGeometryBoundary S)
    (p : ℕ) (hp : p.Prime) : Prop :=
  ∀ (Q₁ Q₂ : Quadruple p hp S) (c : Lemma623Comparison Q₁ Q₂),
    (ExistsICM B Q₁ ↔ ExistsICM B Q₂) ∧
    ∀ (C₁ : @FullPrimeToPSourceConclusion Q₁.O _ Q₁.AwayPoints _ Q₁.awayTopology
          (B.healthyRegularTestClass (S.reflexField Q₁.datum) Q₁.prime))
      (C₂ : @FullPrimeToPSourceConclusion Q₂.O _ Q₂.AwayPoints _ Q₂.awayTopology
          (B.healthyRegularTestClass (S.reflexField Q₂.datum) Q₂.prime)),
      IsIntegralCanonicalModelOf B Q₁ C₁ → IsIntegralCanonicalModelOf B Q₂ C₂ →
      ∀ R : CommonStrictHenselization c,
        ComponentsEmbedOver C₁.structureMorphism C₂.structureMorphism R.map₁ R.map₂ ∧
        ComponentsEmbedOver C₂.structureMorphism C₁.structureMorphism R.map₂ R.map₁

end VasiuICM.Va3
