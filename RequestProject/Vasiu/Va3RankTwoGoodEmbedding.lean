import RequestProject.Vasiu.StandardModularClosureGeometricReductivity
import RequestProject.Conditional.CorrectedHodgeCoverSourceData
import RequestProject.Concrete.PerfectAlternating
import RequestProject.Vasiu.BasedRankTwoSimilitude

set_option backward.isDefEq.respectTransparency false

/-!
# Va3 §5.8.1: good embeddings with respect to `p`, in symplectic rank two

This module supplies the *source* content of Vasiu's notion of a good
embedding, at the exact place where the modular route needs it.  Nothing here
is a tag, and nothing here is the desired conclusion.

## Source

* **Va3 §5.8.1.**  An injective map `f : (G,X) ↪ (GSp(W,ψ),S)` is a *good
  embedding with respect to `p`* if the hypotheses of §5.1 are satisfied
  for it.
* **Va3 §5.1(\*).**  Those hypotheses are: there is a family of `G`-invariant
  tensors, living in spaces `(W ⊗ W^*)^{⊗ m}` of degree at most `2(p-2)`,
  which is `ℤ_(p)`-*very well positioned* with respect to `ψ` for `G`.
* **Va3 §4.3.4/§4.3.5.**  A free `R`-module `M` with
  `M[1/p] = W ⊗_ℚ R[1/p]` *envelops* the family if `ψ` induces a perfect form
  `M ⊗ M → R` and all members of the family lie in the corresponding integral
  tensor spaces.  The family is `ℤ_(p)`-*well positioned* if, for **every**
  faithfully flat integral `ℤ_(p)`-algebra `R` and **every** such enveloping
  `M`, the Zariski closure of `G_{R[1/p]}` in `GSp(M,ψ)` is a reductive group
  scheme over `R`; it is *very well positioned* if in addition some
  `ℤ_(p)`-lattice of `W` envelops it.

## What is formalized

The tensor family is taken to be **empty**.  This is a legitimate instance of
§5.1(\*) — the empty family consists of `G`-invariant tensors and its degrees
vacuously satisfy the bound `≤ 2(p-2)` — and it is the *strongest* instance of
§4.3.5, because fewer tensors means more enveloping modules `M`, hence more
closures required to be reductive.  With the empty family, "`M` envelops the
family" is exactly "`ψ` induces a perfect form on `M`".

In symplectic rank two, a free rank-two `R`-module `M` carrying a perfect
alternating form has `GSp(M,ψ) = GL₂/R` in any basis of `M`, and the
identification of `GSp(M,ψ)_{R[1/p]}` with `GSp(W ⊗ R[1/p], ψ)` is a change of
basis.  Rather than restricting to change-of-basis identifications, an
`EnvelopingDatum` below carries an **arbitrary** coordinate bialgebra
automorphism of `GL₂/R[1/p]`.  Quantifying over more identifications makes the
well-positioned condition *stronger*, never weaker, so the resulting predicate
`IsGoodEmbedding` implies the source condition on the rank-two locus and is
strictly stronger off it (where no rank-two realization exists at all).  This
is deliberate and is recorded here so that the predicate is never mistaken for
a weakening.

Nothing in this file defines goodness as bijectivity of `f`, as reductivity of
a named object, or as the conclusion of Va3 Cor. 5.8.6.
-/

namespace VasiuICM

open scoped TensorProduct

namespace Va3RankTwoGoodEmbedding

open StandardModularGL2GeometricReductivity
open StandardModularClosureGeometricReductivity
open GeneralLinearCoordinate

/-! ## Reductive geometric fibres over an arbitrary base -/

/-- **Reductive geometric fibres, rank two, over an arbitrary base ring.**

Every geometric fibre is smooth, connected, identified with represented `GL₂`
by an actual coordinate bialgebra equivalence, and has trivial smooth
connected functorially-normal unipotent closed subgroup, unipotence being
tested in that actual faithful rank-two representation.

This is the same shape as the geometric-fibre condition already proved for the
exact modular closure over `ℤ_(p)`, stated over a general base. -/
def HasReductiveRankTwoFibres {R : Type} [CommRing R]
    (C : AffineGroupHopf.{0, 0} R) : Prop :=
  ∀ (K : Type) [Field K] [Algebra R K] [IsAlgClosed K],
    ∃ e : (C.baseChange K).Coord ≃ₐc[K] (StandardGL2 K).Coord,
      (C.baseChange K).IsSmooth ∧ (C.baseChange K).IsConnected ∧
        ∀ H : (C.baseChange K).ClosedSubgroup,
          H.toAffineGroup.IsSmooth →
          H.toAffineGroup.IsConnected →
          IsFunctoriallyNormal H →
          IsNaturallyUnipotentVia e H →
          H = AffineGroupHopf.ClosedSubgroup.trivialSubgroup (C.baseChange K)

set_option maxHeartbeats 200000 in
/-- Represented `GL₂` over any base has reductive geometric fibres in the
above sense. -/
theorem standardGL2_hasReductiveRankTwoFibres (R : Type) [CommRing R] :
    HasReductiveRankTwoFibres (StandardGL2 R) := by
  intro K _ _ _
  refine ⟨coordinateBaseChangeBialgEquiv (Fin 2) R K, ?_, ?_, ?_⟩
  · have h : (StandardGL2 R).IsSmooth :=
      StandardModularZariskiClosure.generalLinearTwo_isSmooth R
    exact h.baseChange K
  · exact StandardModularZariskiClosure.generalLinearTwo_hasConnectedFibres R K
  · intro H hsmooth _ hnormal hunipotent
    exact smooth_normal_unipotent_closedSubgroup_eq_trivial_via
      (K := K) (G := (StandardGL2 R).baseChange K)
      (coordinateBaseChangeBialgEquiv (Fin 2) R K) H hsmooth hnormal hunipotent

/-! ## Injectivity of the coordinate map along an injective base change -/

/-- If `R → S` is injective then so is the induced map of `GL₂` coordinate
algebras.  This is the flatness of the determinant-localized polynomial
algebra together with the base-change identification. -/
theorem coordinateMap_injective (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (h : Function.Injective (algebraMap R S)) :
    Function.Injective (coordinateMap (Fin 2) R S) := by
  letI : Module.Flat R (Coordinate (Fin 2) R) :=
    StandardModularModelIdentification.generalLinearTwo_flat R
  have hlin : Function.Injective
      ((Algebra.linearMap R S).rTensor (Coordinate (Fin 2) R)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ h
  have hone : Function.Injective
      (fun x : Coordinate (Fin 2) R => (1 : S) ⊗ₜ[R] x) := by
    intro x y hxy
    have hx : ((Algebra.linearMap R S).rTensor (Coordinate (Fin 2) R))
        ((1 : R) ⊗ₜ[R] x) =
        ((Algebra.linearMap R S).rTensor (Coordinate (Fin 2) R))
        ((1 : R) ⊗ₜ[R] y) := by
      simpa using! hxy
    have := hlin hx
    simpa using!
      congrArg (fun t => (TensorProduct.lid R (Coordinate (Fin 2) R)) t) this
  intro x y hxy
  apply hone
  have hx : coordinateBaseChangeEquiv (Fin 2) R S ((1 : S) ⊗ₜ[R] x) =
      coordinateBaseChangeEquiv (Fin 2) R S ((1 : S) ⊗ₜ[R] y) := by
    rw [coordinateBaseChangeEquiv_tmul, coordinateBaseChangeEquiv_tmul, hxy]
  exact (coordinateBaseChangeEquiv (Fin 2) R S).injective hx

/-! ## Enveloping data (Va3 §4.3.4/§4.3.5, empty tensor family, rank two) -/

/-- **An enveloping datum in the sense of Va3 §4.3.5, in symplectic rank
two, for the empty tensor family.**

* `R` is an arbitrary faithfully flat integral `ℤ_(p)`-algebra;
* `M` is the actual free rank-two `R`-module being tested, equipped with its
  basis and perfect alternating form;
* `Rp` is `R[1/p]`, the localization of `R` away from the image of `p`;
* `ident` is the identification of `GSp(M,ψ)_{R[1/p]}` with
  `GSp(W ⊗ R[1/p], ψ) = GL₂/R[1/p]` coming from the enveloping free rank-two
  module `M`.  Since `ψ` is perfect on `M` and `M` is free of rank two, in a
  basis of `M` the group `GSp(M,ψ)` *is* `GL₂/R`, and the identification of
  the generic fibres is a change of basis.  An arbitrary coordinate bialgebra
  automorphism is allowed here, which only enlarges the family of data
  quantified over. -/
structure EnvelopingDatum (p : ℕ) (hp : p.Prime) where
  /-- The faithfully flat integral `ℤ_(p)`-algebra `R` of Va3 §4.3.5. -/
  R : Type
  [commRingR : CommRing R]
  [domainR : IsDomain R]
  [algebraZpR : Algebra (IntLocalizedAt p hp) R]
  [faithfullyFlatR : Module.FaithfullyFlat (IntLocalizedAt p hp) R]
  /-- The actual free rank-two module which envelops the empty tensor family. -/
  M : Type
  [addCommGroupM : AddCommGroup M]
  [moduleRM : Module R M]
  [freeM : Module.Free R M]
  /-- A basis witnessing that the enveloping module has rank two. -/
  basis : Module.Basis (Fin 2) R M
  /-- The alternating form induced on the enveloping module. -/
  form : LinearMap.BilinForm R M
  /-- Va3 §4.3.4's perfect-form condition on the actual module. -/
  form_isPerfectAlternating : IsPerfectAlternating form
  /-- The localization `R[1/p]`. -/
  Rp : Type
  [commRingRp : CommRing Rp]
  [algebraRRp : Algebra R Rp]
  [awayRp : IsLocalization.Away
    (algebraMap (IntLocalizedAt p hp) R (p : IntLocalizedAt p hp)) Rp]
  [algebraZpRp : Algebra (IntLocalizedAt p hp) Rp]
  [towerZpRRp : IsScalarTower (IntLocalizedAt p hp) R Rp]
  [algebraQRp : Algebra ℚ Rp]
  [towerZpQRp : IsScalarTower (IntLocalizedAt p hp) ℚ Rp]
  /-- The identification of `GSp(M,ψ)_{R[1/p]}` with `GL₂/R[1/p]`. -/
  ident : (StandardGL2 Rp).Coord ≃ₐc[Rp] (StandardGL2 Rp).Coord

namespace EnvelopingDatum

attribute [instance] commRingR domainR algebraZpR faithfullyFlatR
attribute [instance] addCommGroupM moduleRM freeM
attribute [instance] commRingRp algebraRRp awayRp algebraZpRp towerZpRRp
attribute [instance] algebraQRp towerZpQRp

variable {p : ℕ} {hp : p.Prime}

/-- The prime is nonzero in `R`: faithful flatness makes `ℤ_(p) → R`
injective. -/
theorem prime_ne_zero_in_base (D : EnvelopingDatum p hp) :
    algebraMap (IntLocalizedAt p hp) D.R (p : IntLocalizedAt p hp) ≠ 0 := by
  have hinj : Function.Injective (algebraMap (IntLocalizedAt p hp) D.R) :=
    FaithfulSMul.algebraMap_injective (IntLocalizedAt p hp) D.R
  intro hzero
  have hp0 : (p : IntLocalizedAt p hp) = 0 :=
    hinj (hzero.trans (map_zero (algebraMap (IntLocalizedAt p hp) D.R)).symm)
  have hq : ((p : ℚ)) = 0 := by
    have h2 := congrArg (algebraMap (IntLocalizedAt p hp) ℚ) hp0
    rwa [map_natCast, map_zero] at h2
  exact (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℚ) ≠ 0) hq

/-- `R → R[1/p]` is injective: `R` is a domain and `p` is nonzero in it. -/
theorem algebraMap_injective (D : EnvelopingDatum p hp) :
    Function.Injective (algebraMap D.R D.Rp) := by
  refine IsLocalization.injective (M := Submonoid.powers
    (algebraMap (IntLocalizedAt p hp) D.R (p : IntLocalizedAt p hp)))
    D.Rp ?_
  exact powers_le_nonZeroDivisors_of_noZeroDivisors D.prime_ne_zero_in_base

end EnvelopingDatum

/-! ## Rank-two realizations of a symplectic embedding -/

/-- **A represented rank-two realization of an actual symplectic embedding
context.**

It exhibits `(W,ψ)` in a symplectic basis, `G` as the rational points of a
represented `ℚ`-group, and the stored injection `f` as the point map of an
actual morphism of represented groups into `GSp(W,ψ) = GL₂/ℚ`.

There is deliberately **no** field asserting that `genericEmbedding` is an
isomorphism: goodness of the embedding is not bijectivity of `f`. -/
structure RankTwoRealization {p : ℕ} {hp : p.Prime} {G : Type} [Group G]
    (e : SymplecticEmbeddingContext p hp G) where
  /-- A represented `ℚ`-group with rational points `G`. -/
  source : AffineGroupHopf.{0, 0} ℚ
  /-- The identification of its rational points with `G`. -/
  sourcePointsEquiv : source.Points ℚ ≃* G
  /-- A represented model of `GSp(W,ψ)`. -/
  ambient : AffineGroupHopf.{0, 0} ℚ
  /-- The symplectic basis, as a coordinate bialgebra equivalence with the
  standard rank-two general linear coordinate Hopf algebra. -/
  ambientCoordEquiv : ambient.Coord ≃ₐc[ℚ] (StandardGL2 ℚ).Coord
  /-- The represented embedding. -/
  genericEmbedding : AffineGroupHopf.Hom source ambient
  /-- The identification of the rational points of the ambient with the
  similitude group of the context. -/
  ambientPointsEquiv : ambient.Points ℚ ≃* similitudeGroup e.space.psi
  /-- The represented embedding induces the stored injection `f`. -/
  embedding_compatibility : ∀ g : source.Points ℚ,
    ambientPointsEquiv (AffineGroupHopf.Hom.pointsMap genericEmbedding g) =
      e.f (sourcePointsEquiv g)

namespace RankTwoRealization

variable {p : ℕ} {hp : p.Prime} {G : Type} [Group G]
variable {e : SymplecticEmbeddingContext p hp G}

/-- The represented embedding, read in the symplectic basis. -/
noncomputable def stdEmbedding (r : RankTwoRealization e) :
    AffineGroupHopf.Hom r.source (StandardGL2 ℚ) :=
  AffineGroupHopf.Hom.comp r.ambientCoordEquiv.symm.toBialgHom r.genericEmbedding

/-- The comorphism of `G_{R[1/p]} → GSp(M,ψ)_{R[1/p]}` attached to an
enveloping datum. -/
noncomputable def genericMap (r : RankTwoRealization e) (D : EnvelopingDatum p hp) :
    (StandardGL2 D.Rp).Coord →ₐ[D.Rp] (r.source.baseChange D.Rp).Coord :=
  (AlgHomClass.toAlgHom (r.stdEmbedding.baseChange D.Rp)).comp
    (((coordinateBaseChangeEquiv (Fin 2) ℚ D.Rp).symm.toAlgHom).comp
      ((BasedRankTwoSimilitude.coordinateEquiv D.R D.Rp D.M D.basis D.form
        D.form_isPerfectAlternating).trans D.ident).toAlgEquiv.toAlgHom)

/-- The scheme-theoretic image ideal of `G_{R[1/p]}` in `GSp(M,ψ)_{R[1/p]}`. -/
noncomputable def genericImageIdeal (r : RankTwoRealization e)
    (D : EnvelopingDatum p hp) : Ideal ((StandardGL2 D.Rp).Coord) :=
  RingHom.ker (RingHomClass.toRingHom (r.genericMap D))

/-- If the represented embedding is injective on coordinate algebras, so is
its reading in the symplectic basis. -/
theorem stdEmbedding_injective (r : RankTwoRealization e)
    (h : Function.Injective r.genericEmbedding) :
    Function.Injective r.stdEmbedding := fun _ _ hxy =>
  r.ambientCoordEquiv.symm.injective (h hxy)

/-- The ideal of the Zariski closure of `G_{R[1/p]}` inside `GSp(M,ψ)`, i.e.
the contraction of the generic image ideal to `R`. -/
noncomputable def closureIdeal (r : RankTwoRealization e)
    (D : EnvelopingDatum p hp) : Ideal (Coordinate (Fin 2) D.R) :=
  Ideal.comap (RingHomClass.toRingHom (coordinateMap (Fin 2) D.R D.Rp)) (r.genericImageIdeal D)

end RankTwoRealization

/-- In the modular rank-two case, the contracted closure ideal is zero, so the
closure is the full represented `GL₂/R`.  This concrete conjunction records
that identification together with flatness and reductive geometric fibres;
it does not infer a group-scheme structure from a bare algebra quotient. -/
def ClosureIsFullStandardGL2 {p : ℕ} {hp : p.Prime}
    (D : EnvelopingDatum p hp) (I : Ideal (Coordinate (Fin 2) D.R)) : Prop :=
  I = ⊥ ∧ Module.Flat D.R (StandardGL2 D.R).Coord ∧
    HasReductiveRankTwoFibres (StandardGL2 D.R)

/-- **Va3 §4.3.5: the empty family is `ℤ_(p)`-well positioned** with respect
to `ψ` for `G`, read through a rank-two realization: for every faithfully flat
integral `ℤ_(p)`-algebra `R` and every enveloping free rank-two module, the
Zariski closure of `G_{R[1/p]}` in `GSp(M,ψ)` is a reductive group scheme
over `R`. -/
def RankTwoRealization.IsWellPositioned {p : ℕ} {hp : p.Prime} {G : Type} [Group G]
    {e : SymplecticEmbeddingContext p hp G} (r : RankTwoRealization e) : Prop :=
  ∀ D : EnvelopingDatum p hp, ClosureIsFullStandardGL2 D (r.closureIdeal D)

/-- **Va3 §5.8.1 via §5.1(\*): `f` is a good embedding with respect to `p`.**

The tensor family is the empty one; "very well positioned" is then the
conjunction of the well-positioned condition above with the existence of a
`ℤ_(p)`-lattice of `W` on which `ψ` induces a perfect form (the enveloping
condition for the empty family). -/
def IsGoodEmbedding {p : ℕ} {hp : p.Prime} {G : Type} [Group G]
    (e : SymplecticEmbeddingContext p hp G) : Prop :=
  (∃ L : Submodule (IntLocalizedAt p hp) e.space.W,
      e.space.IsLattice L ∧ e.space.InducesPerfectFormOn L) ∧
    ∃ r : RankTwoRealization e, r.IsWellPositioned

/-! ## Auxiliary: injectivity is preserved by base change over `ℚ` -/

/-- A represented morphism of `ℚ`-groups which is injective on coordinate
algebras stays injective after any scalar extension, because every
`ℚ`-module is flat. -/
theorem hom_baseChange_injective {A B : AffineGroupHopf.{0, 0} ℚ}
    (phi : AffineGroupHopf.Hom A B) (hphi : Function.Injective phi)
    (S : Type) [CommRing S] [Algebra ℚ S] :
    Function.Injective (phi.baseChange S) := by
  letI : Module.Flat ℚ S := Module.Flat.of_free
  have hlin : Function.Injective
      (LinearMap.lTensor S (AlgHomClass.toAlgHom phi).toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hphi
  have hEq : ∀ x : S ⊗[ℚ] B.Coord,
      (phi.baseChange S) x =
        LinearMap.lTensor S (AlgHomClass.toAlgHom phi).toLinearMap x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero =>
        (try simp) <;> first
          | exact (map_zero _).trans (map_zero _).symm
          | exact map_zero _
          | rfl
    | tmul s b =>
        simp only [LinearMap.lTensor_tmul]
        exact AffineGroupHopf.Hom.baseChange_tmul S phi s b
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro x y hxy
  exact hlin (by rw [← hEq, ← hEq]; exact hxy)

/-! ## Reductivity of a closure cut out by the zero ideal -/

/-- If the closure ideal is zero, the closure is represented `GL₂/R`, which is
flat with reductive geometric fibres. -/
theorem closureIsFullStandardGL2_of_eq_bot {p : ℕ} {hp : p.Prime}
    (D : EnvelopingDatum p hp) {I : Ideal (Coordinate (Fin 2) D.R)} (hI : I = ⊥) :
    ClosureIsFullStandardGL2 D I := by
  exact ⟨hI,
    StandardModularModelIdentification.generalLinearTwo_flat D.R,
    standardGL2_hasReductiveRankTwoFibres D.R⟩

/-! ## The standard modular embedding is good with respect to `p` -/

namespace StandardModular

open StandardModularZariskiClosure

variable (p : ℕ) (hp : p.Prime)

/-- The rational points of the represented rank-two ambient are exactly the
similitudes of the modular symplectic plane. -/
noncomputable def ambientPointsEquiv :
    (genericSimilitudeGroup p hp).Points ℚ ≃*
      similitudeGroup (ModularCurveGoodLattice.context p hp).psi :=
  (GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv
      (Fin 2) (IntLocalizedAt p hp) ℚ ℚ).trans
    (MulEquiv.ofBijective
      (pointsToSimilitudes ℚ ℚ) (pointsToSimilitudes_bijective ℚ ℚ))

/-- The rank-two realization of the standard modular symplectic embedding. -/
noncomputable def realization :
    RankTwoRealization (ModularCurveGoodLattice.context p hp).embedding where
  source := ModularCurveShimura.rationalGroup
  sourcePointsEquiv := MulEquiv.refl _
  ambient := genericSimilitudeGroup p hp
  ambientCoordEquiv :=
    GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) (IntLocalizedAt p hp) ℚ
  genericEmbedding := genericEmbedding p hp
  ambientPointsEquiv := ambientPointsEquiv p hp
  embedding_compatibility := by
    intro g
    exact DFunLike.congr_fun
      (StandardModularReductivity.representedGenericEmbedding_eq_context p hp) g

/-- The modular embedding, read in the symplectic basis, is injective on
coordinate algebras. -/
theorem realization_stdEmbedding_injective :
    Function.Injective (realization p hp).stdEmbedding :=
  (realization p hp).stdEmbedding_injective
    (genericEmbedding_isIsomorphism p hp).1

/-- The comorphism attached to any enveloping datum is injective: the modular
generic embedding is an isomorphism and every scalar extension over `ℚ` is
flat. -/
theorem genericMap_injective (D : EnvelopingDatum p hp) :
    Function.Injective ((realization p hp).genericMap D) := by
  have hbase : Function.Injective
      ((realization p hp).stdEmbedding.baseChange D.Rp) :=
    hom_baseChange_injective _ (realization_stdEmbedding_injective p hp) D.Rp
  intro x y hxy
  exact ((BasedRankTwoSimilitude.coordinateEquiv D.R D.Rp D.M D.basis D.form
      D.form_isPerfectAlternating).trans D.ident).injective
    ((GeneralLinearCoordinate.coordinateBaseChangeEquiv (Fin 2) ℚ D.Rp).symm.injective
      (hbase hxy))

/-- The generic image ideal is zero for every enveloping datum. -/
theorem genericImageIdeal_eq_bot (D : EnvelopingDatum p hp) :
    (realization p hp).genericImageIdeal D = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).mp (genericMap_injective p hp D)

/-- The closure ideal is zero for every enveloping datum: the coordinate map
of an injective base change is injective. -/
theorem closureIdeal_eq_bot (D : EnvelopingDatum p hp) :
    (realization p hp).closureIdeal D = ⊥ := by
  have hcoord : Function.Injective (coordinateMap (Fin 2) D.R D.Rp) :=
    coordinateMap_injective D.R D.Rp D.algebraMap_injective
  change Ideal.comap (RingHomClass.toRingHom (coordinateMap (Fin 2) D.R D.Rp))
    ((realization p hp).genericImageIdeal D) = ⊥
  rw [genericImageIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp hcoord

/-- **The empty tensor family is `ℤ_(p)`-well positioned for the standard
modular embedding.**  For every faithfully flat integral `ℤ_(p)`-algebra `R`
and every enveloping rank-two module, the Zariski closure is represented
`GL₂/R`, which is flat with reductive geometric fibres. -/
theorem realization_isWellPositioned :
    (realization p hp).IsWellPositioned := fun D =>
  closureIsFullStandardGL2_of_eq_bot D (closureIdeal_eq_bot p hp D)

/-- **Va3 §5.8.1 for the standard modular embedding.**  The actual symplectic
embedding stored in the modular good-lattice context is a good embedding with
respect to every prime `p`. -/
theorem isGoodEmbedding :
    IsGoodEmbedding (ModularCurveGoodLattice.context p hp).embedding :=
  ⟨⟨ModularCurveGoodLattice.lattice p hp,
      ModularCurveGoodLattice.lattice_isLattice p hp,
      ModularCurveGoodLattice.lattice_inducesPerfectForm p hp⟩,
    realization p hp, realization_isWellPositioned p hp⟩

end StandardModular

end Va3RankTwoGoodEmbedding
end VasiuICM
