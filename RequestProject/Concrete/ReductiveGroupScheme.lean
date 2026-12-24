import RequestProject.Concrete.AffineGroupSchemeMaps
import RequestProject.Concrete.AffineClosedSubgroup
import RequestProject.Concrete.AffineGroupPoints
import RequestProject.Concrete.AdditiveGroupHopf
import RequestProject.Concrete.GroupAlgebraPrimitives
import RequestProject.Concrete.AffineGroupMorphismProperties

/-!
# Weakly (root-generation) reductive represented affine groups

**Warning on terminology.**  The predicate `AffineGroupHopf.IsReductive`
defined here is *not* SGA 3 reductivity.  It asserts only a **weighted root
generation datum** (`SplitReductiveDatum`): flatness, a closed split torus, a
finite symmetric set of nonzero characters, closed `𝔾ₐ` root embeddings with
the prescribed torus weights, and generation.  It omits smoothness, connected
(geometric) fibres, maximality of the torus, any root-datum / coroot condition,
and anything excluding a unipotent radical: e.g. `𝔾ₘ ⋉ 𝔾ₐ²` with weights `±1`
and commuting root groups satisfies it although it is solvable.  Results stated
with `IsReductive` should be read as "weakly (root-generation) reductive".
The genuinely stronger, SGA 3-oriented predicate is
`AffineGroupHopf.IsSplitReductiveSGA3` in
`RequestProject/Concrete/ReductiveGroupSchemeSGA3.lean` (smoothness,
reductive geometric fibres, reduced root datum with coroots).  SGA 3,
Exp. XXII–XXVI is the *target* notion, not what is formalized here.

This module supplies the definition that the shared external boundary
`VasiuICM.RepresentedGroupBoundary` used to carry as a caller-selected field
`IsReductive : AffineGroupHopf k → Prop`.

## Route

The route taken is modelled on (but much weaker than) the **split** form of
SGA 3, Exp. XXII–XXVI: the datum is a represented affine group `G` together with a
split maximal torus `T ≅ 𝔾ₘ^r`, a finite set of nonzero roots inside the
character group `X*(T) = ℤ^r`, and for each root a root subgroup
`u_α : 𝔾ₐ → G` on which `T` acts through `α`, the whole family generating `G`.
The decision, its source citation, and the alternatives that were rejected are
recorded in `ARCHITECTURE_INVERSION_ISREDUCTIVE_SELECTION.md`.  The intrinsic
route (`G` smooth affine with trivial geometric unipotent radical) is *not*
taken: neither this development nor the pinned Mathlib has unipotent radicals.

## What is actual and what is scoped

* `VasiuICM.splitTorus k r` is an actual represented group — the `r`-fold
  `AffineGroupHopf.prod` of `AffineGroupHopf.multiplicativeGroup k` — not an
  assumed one.
* The torus and root subgroup inclusions are actual closed immersions
  (surjective coordinate maps), the weight condition is an actual equality of
  two actual coordinate maps `O(G) → O(T) ⊗ O(𝔾ₐ)`, and generation is the
  actual statement that no proper closed subgroup scheme of `G` contains the
  torus and all root subgroups.
* Generation is used in place of the SGA 3 big cell being *open* and
  schematically dense: openness of the image is not expressible with the
  present carrier.  Generation is implied by, and weaker than, schematic
  density of the big cell, so this is a weakening of the definition — it makes
  the negative witness harder and the positive witnesses easier, and it is
  recorded as such in `P2A_ISREDUCTIVE_REPORT.md`.
* Only the *split* case is defined.  The fppf-locally-split generalization is
  the follow-up item `RequestProject/Open/FppfLocallySplitReductive.lean`.

## Witnesses

* `VasiuICM.splitTorus_isSplitReductive` — every split torus, in particular the
  trivial group and `𝔾ₘ`, admits a weighted root-generation datum (positive).
* `VasiuICM.not_isReductive_additiveGroup` — `𝔾ₐ` is **not** weakly
  reductive (negative).  The proof is the two-case argument: a torus admits no nonzero
  primitive function, so a closed immersion of a positive-rank split torus into
  `𝔾ₐ` is impossible, while in rank `0` there are no roots and the trivial
  subgroup already contains the whole datum.
-/

namespace VasiuICM

universe u v w

open TensorProduct

variable {k : Type u} [CommRing k]

/-! ## Split tori -/

/-- **The split torus `𝔾ₘ^r` over `k`**, as the iterated represented product of
`AffineGroupHopf.multiplicativeGroup k`.  Its coordinate algebra is the
`r`-fold tensor power of the Laurent algebra `k[T, T⁻¹]`. -/
noncomputable def splitTorus (k : Type u) [CommRing k] (r : ℕ) : AffineGroupHopf.{u, u} k :=
  AffineGroupHopf.pow (AffineGroupHopf.multiplicativeGroup k) r

/-- The rank-zero split torus is the trivial group. -/
theorem splitTorus_zero (k : Type u) [CommRing k] :
    splitTorus k 0 = AffineGroupHopf.trivial k := rfl

@[simp]
theorem splitTorus_zero_Coord (k : Type u) [CommRing k] :
    (splitTorus k 0).Coord = k := rfl

@[simp]
theorem splitTorus_succ_Coord (k : Type u) [CommRing k] (r : ℕ) :
    (splitTorus k (r + 1)).Coord
      = LaurentPolynomial k ⊗[k] (splitTorus k r).Coord := rfl

/-- **The rank-one split torus is `𝔾ₘ`**: its coordinate algebra is the Laurent
algebra, as a bialgebra. -/
noncomputable def splitTorusOneEquiv (k : Type u) [CommRing k] :
    (splitTorus k 1).Coord ≃ₐc[k] (AffineGroupHopf.multiplicativeGroup k).Coord :=
  Bialgebra.TensorProduct.rid k k (LaurentPolynomial k)

@[simp]
theorem splitTorusOneEquiv_tmul (k : Type u) [CommRing k]
    (a : LaurentPolynomial k) (c : k) :
    splitTorusOneEquiv k (a ⊗ₜ[k] c) = c • a := rfl

/-- **The character `T^α` of the split torus** attached to
`α ∈ X*(𝔾ₘ^r) = ℤ^r`: the group-like element `T^{α₀} ⊗ ⋯ ⊗ T^{α_{r-1}}` of the
coordinate algebra. -/
noncomputable def torusCharacter (k : Type u) [CommRing k] :
    (r : ℕ) → (Fin r → ℤ) → (splitTorus k r).Coord
  | 0, _ => 1
  | r + 1, α =>
      (LaurentPolynomial.T (α 0) : LaurentPolynomial k) ⊗ₜ[k]
        torusCharacter k r (fun i => α i.succ)

/-- **The first coordinate projection of a positive-rank split torus**,
`𝔾ₘ → 𝔾ₘ^{r+1}` on groups, i.e. `O(𝔾ₘ^{r+1}) → k[T,T⁻¹]` on coordinates.  It
is a bialgebra map because it is `id ⊗ ε` followed by the unit isomorphism. -/
noncomputable def splitTorusFirstProj (k : Type u) [CommRing k] (r : ℕ) :
    (splitTorus k (r + 1)).Coord →ₐc[k] LaurentPolynomial k :=
  (Bialgebra.TensorProduct.rid k k (LaurentPolynomial k)).toBialgHom.comp
    (Bialgebra.TensorProduct.map (BialgHom.id k (LaurentPolynomial k))
      (Bialgebra.counitBialgHom k (splitTorus k r).Coord))

@[simp]
theorem splitTorusFirstProj_tmul (k : Type u) [CommRing k] (r : ℕ)
    (a : LaurentPolynomial k) (b : (splitTorus k r).Coord) :
    splitTorusFirstProj k r (a ⊗ₜ[k] b) = Coalgebra.counit (R := k) b • a := rfl

theorem splitTorusFirstProj_surjective (k : Type u) [CommRing k] (r : ℕ) :
    Function.Surjective (splitTorusFirstProj k r) := by
  intro a
  refine ⟨a ⊗ₜ[k] (1 : (splitTorus k r).Coord), ?_⟩
  rw [splitTorusFirstProj_tmul]
  simp

/-! ## The two coordinate maps compared by the weight condition -/

/-- The coordinate map of the scheme morphism `T × 𝔾ₐ → T × 𝔾ₐ × T`,
`(t, x) ↦ (t, x, t)`; on functions it multiplies the two torus factors. -/
noncomputable def duplicateTorusFactor (k : Type u) [CommRing k] (r : ℕ) :
    (splitTorus k r).Coord ⊗[k] (Polynomial k ⊗[k] (splitTorus k r).Coord) →ₐ[k]
      (splitTorus k r).Coord ⊗[k] Polynomial k :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (Algebra.TensorProduct.comm k (Polynomial k) ((splitTorus k r).Coord)).toAlgHom
    (fun _ _ => Commute.all _ _)

namespace AffineGroupHopf

variable {G : AffineGroupHopf.{u, v} k}

/-- The coordinate map of `t ↦ ι(t)⁻¹`, for a morphism `ι : T → G`: the
composite of `ι` with the antipode of `O(G)` (an algebra map because `O(G)` is
commutative). -/
noncomputable def inverseSchemeHom {r : ℕ}
    (ι : AffineGroupHopf.Hom (splitTorus k r) G) :
    AffineGroupHopf.SchemeHom (splitTorus k r) G :=
  (ι : G.Coord →ₐ[k] (splitTorus k r).Coord).comp
    (AffineGroupPoints.antipodeAlgHom k G.Coord)

/-- **Conjugation of a root subgroup by the torus**, as an actual coordinate
map `O(G) → O(T) ⊗ O(𝔾ₐ)`: the scheme morphism
`(t, x) ↦ ι(t) · u(x) · ι(t)⁻¹`. -/
noncomputable def torusConjugationMap {r : ℕ}
    (ι : AffineGroupHopf.Hom (splitTorus k r) G)
    (u : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup k) G) :
    G.Coord →ₐ[k] (splitTorus k r).Coord ⊗[k] Polynomial k :=
  (duplicateTorusFactor k r).comp
    (AffineGroupHopf.multiplyThreeMaps ι.toSchemeHom u.toSchemeHom (inverseSchemeHom ι))

/-- **The `α`-weight action on a root subgroup**, as an actual coordinate map
`O(G) → O(T) ⊗ O(𝔾ₐ)`: the scheme morphism `(t, x) ↦ u(α(t) · x)`. -/
noncomputable def rootWeightMap {r : ℕ} (α : Fin r → ℤ)
    (u : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup k) G) :
    G.Coord →ₐ[k] (splitTorus k r).Coord ⊗[k] Polynomial k :=
  (Polynomial.aeval
  (torusCharacter k r α ⊗ₜ[k] (Polynomial.X : Polynomial k))).comp u.toSchemeHom

/-! ## Behaviour under precomposition with a morphism of the ambient group -/

/-- Multiplying two scheme maps commutes with precomposition by a morphism of
the ambient group: this is the coalgebra-homomorphism property of `φ`. -/
theorem multiplyMaps_comp_bialgHom {G : AffineGroupHopf.{u, v} k}
    {G' : AffineGroupHopf.{u, w} k} {X Y : AffineGroupHopf.{u, u} k}
    (φ : G'.Coord →ₐc[k] G.Coord)
    (f : AffineGroupHopf.SchemeHom X G) (g : AffineGroupHopf.SchemeHom Y G) :
    multiplyMaps (X := X) (Y := Y) (f.comp (φ : G'.Coord →ₐ[k] G.Coord))
        (g.comp (φ : G'.Coord →ₐ[k] G.Coord))
      = (multiplyMaps f g).comp (φ : G'.Coord →ₐ[k] G.Coord) := by
  let ψ : G'.Coord →ₐ[k] G.Coord := φ
  ext a
  show (Algebra.TensorProduct.map (f.comp ψ) (g.comp ψ)) (G'.comulAlgHom a)
      = (Algebra.TensorProduct.map f g) (G.comulAlgHom (ψ a))
  have hc : (Algebra.TensorProduct.map ψ ψ) (G'.comulAlgHom a) = G.comulAlgHom (ψ a) := by
    have h := LinearMap.congr_fun
      (CoalgHomClass.map_comp_comul (F := G'.Coord →ₐc[k] G.Coord) φ) a
    simp only [LinearMap.comp_apply] at h
    refine Eq.trans ?_ h
    show (Algebra.TensorProduct.map ψ ψ) (Coalgebra.comul (R := k) a) = _
    generalize Coalgebra.comul (R := k) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [ψ]
    | add p q hp hq => simp [hp, hq]
  rw [← hc]
  generalize G'.comulAlgHom a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add p q hp hq => simp [hp, hq]

/-- Three-fold multiplication of scheme maps commutes with precomposition by a
morphism of the ambient group. -/
theorem multiplyThreeMaps_comp_bialgHom {G : AffineGroupHopf.{u, v} k}
    {G' : AffineGroupHopf.{u, w} k} {X Y Z : AffineGroupHopf.{u, u} k}
    (φ : G'.Coord →ₐc[k] G.Coord)
    (f : AffineGroupHopf.SchemeHom X G) (g : AffineGroupHopf.SchemeHom Y G)
    (h : AffineGroupHopf.SchemeHom Z G) :
    multiplyThreeMaps (X := X) (Y := Y) (Z := Z) (f.comp (φ : G'.Coord →ₐ[k] G.Coord))
        (g.comp (φ : G'.Coord →ₐ[k] G.Coord)) (h.comp (φ : G'.Coord →ₐ[k] G.Coord))
      = (multiplyThreeMaps f g h).comp (φ : G'.Coord →ₐ[k] G.Coord) := by
  show multiplyMaps _ (multiplyMaps _ _) = _
  rw [multiplyMaps_comp_bialgHom φ g h, multiplyMaps_comp_bialgHom φ f (multiplyMaps g h)]
  rfl

/-! ## Split reductive data -/

/-- **A weighted root-generation datum for a represented affine group `G` over
`k`** (historically called a "split reductive datum").

It is modelled on SGA 3, Exp. XXII, but is much weaker than a split reductive
group: it asserts exactly flatness, a closed split torus `𝔾ₘ^rank → G`, a
finite set of nonzero characters symmetric under `α ↦ -α`, closed root
embeddings `𝔾ₐ → G` on which the torus acts through the given character, and
generation by the torus and root subgroups.  It does **not** assert
smoothness, connected or reductive geometric fibres, maximality of the torus,
that the listed characters are all the roots, existence of coroots / a root
datum, or the open big cell; and it does not exclude a unipotent radical
(`𝔾ₘ ⋉ 𝔾ₐ²` with weights `±1` and commuting root groups admits such a datum).
The strong version is `SplitReductiveSGA3Datum`
(`RequestProject/Concrete/ReductiveGroupSchemeSGA3.lean`).

Every field is an actual condition on actual objects: a split torus of some
rank with an actual closed immersion into `G`, an actual finite set of nonzero
roots symmetric under `α ↦ -α`, actual closed immersions of `𝔾ₐ` as root
subgroups, the actual equality of the conjugation and weight coordinate maps,
and the actual generation statement that no closed subgroup scheme of `G` other
than `G` itself contains the torus and every root subgroup. -/
structure SplitReductiveDatum {k : Type u} [CommRing k] (G : AffineGroupHopf.{u, v} k) where
  /-- Flatness over the base.  This clause restores only the flatness part of
  the standard SGA 3 notion (smoothness is *not* required here), which the
  root-generation presentation alone does not imply over an arbitrary base
  ring. -/
  flat : Module.Flat k G.Coord
  /-- The rank of the split maximal torus. -/
  rank : ℕ
  /-- The split maximal torus `𝔾ₘ^rank → G`. -/
  torusEmb : AffineGroupHopf.Hom (splitTorus k rank) G
  /-- The torus is a closed subgroup: its coordinate map is surjective. -/
  torusEmb_surjective :
    Function.Surjective (torusEmb : G.Coord → (splitTorus k rank).Coord)
  /-- The finite root set, inside the character group `X*(T) = ℤ^rank`. -/
  roots : Finset (Fin rank → ℤ)
  /-- Roots are nonzero characters. -/
  roots_ne_zero : ∀ α ∈ roots, α ≠ 0
  /-- The root set is symmetric. -/
  roots_neg : ∀ α ∈ roots, -α ∈ roots
  /-- The root subgroup `U_α ≅ 𝔾ₐ → G` attached to a root. -/
  rootEmb : ∀ α ∈ roots, AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup k) G
  /-- Each root subgroup is a closed subgroup of `G`. -/
  rootEmb_surjective : ∀ (α : Fin rank → ℤ) (hα : α ∈ roots),
    Function.Surjective (rootEmb α hα : G.Coord → Polynomial k)
  /-- The torus acts on `U_α` through the character `α`. -/
  root_weight : ∀ (α : Fin rank → ℤ) (hα : α ∈ roots),
    AffineGroupHopf.torusConjugationMap torusEmb (rootEmb α hα)
      = AffineGroupHopf.rootWeightMap α (rootEmb α hα)
  /-- The torus and the root subgroups generate `G`: a closed subgroup scheme
  of `G` containing all of them is `G` itself. -/
  generated : ∀ H : G.ClosedSubgroup,
    (∀ a ∈ H.ideal.toIdeal, torusEmb a = 0) →
    (∀ (α : Fin rank → ℤ) (hα : α ∈ roots), ∀ a ∈ H.ideal.toIdeal, rootEmb α hα a = 0) →
    H.ideal.toIdeal = ⊥

/-! ### Transport along an isomorphism -/

/-- The inverse-morphism coordinate map is natural in the ambient group. -/
theorem inverseSchemeHom_comp {G : AffineGroupHopf.{u, v} k}
    {G' : AffineGroupHopf.{u, w} k} {r : ℕ}
    (φ : AffineGroupHopf.Hom G G') (ι : AffineGroupHopf.Hom (splitTorus k r) G) :
    inverseSchemeHom (G := G') (AffineGroupHopf.Hom.comp φ ι)
      = (inverseSchemeHom ι).comp (φ : G'.Coord →ₐ[k] G.Coord) := by
  ext a
  show ι (φ (HopfAlgebra.antipode k a)) = ι (HopfAlgebra.antipode k (φ a))
  have h := LinearMap.congr_fun (bialgHom_comp_antipode (R := k) φ) a
  simp only [LinearMap.comp_apply] at h
  exact congrArg ι h

/-- Conjugation of a root subgroup by the torus is natural in the ambient
group. -/
theorem torusConjugationMap_comp {G : AffineGroupHopf.{u, v} k}
    {G' : AffineGroupHopf.{u, w} k} {r : ℕ}
    (φ : AffineGroupHopf.Hom G G') (ι : AffineGroupHopf.Hom (splitTorus k r) G)
    (u : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup k) G) :
    torusConjugationMap (AffineGroupHopf.Hom.comp φ ι) (AffineGroupHopf.Hom.comp φ u)
      = (torusConjugationMap ι u).comp (φ : G'.Coord →ₐ[k] G.Coord) := by
  show (duplicateTorusFactor k r).comp
      (multiplyThreeMaps (AffineGroupHopf.Hom.comp φ ι).toSchemeHom
        (AffineGroupHopf.Hom.comp φ u).toSchemeHom
        (inverseSchemeHom (AffineGroupHopf.Hom.comp φ ι)))
      = ((duplicateTorusFactor k r).comp
          (multiplyThreeMaps ι.toSchemeHom u.toSchemeHom (inverseSchemeHom ι))).comp
        (φ : G'.Coord →ₐ[k] G.Coord)
  rw [inverseSchemeHom_comp φ ι,
    show ((AffineGroupHopf.Hom.comp φ ι).toSchemeHom)
      = ι.toSchemeHom.comp (φ : G'.Coord →ₐ[k] G.Coord) from rfl,
    show ((AffineGroupHopf.Hom.comp φ u).toSchemeHom)
      = u.toSchemeHom.comp (φ : G'.Coord →ₐ[k] G.Coord) from rfl,
    multiplyThreeMaps_comp_bialgHom]
  rfl

/-- The weight coordinate map is natural in the ambient group. -/
theorem rootWeightMap_comp {G : AffineGroupHopf.{u, v} k}
    {G' : AffineGroupHopf.{u, w} k} {r : ℕ} (α : Fin r → ℤ)
    (φ : AffineGroupHopf.Hom G G')
    (u : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup k) G) :
    rootWeightMap α (AffineGroupHopf.Hom.comp φ u)
      = (rootWeightMap α u).comp (φ : G'.Coord →ₐ[k] G.Coord) := rfl

/-- **Split reductivity transports along an isomorphism of represented
groups.**  This is the stability statement for
`RequestProject/Concrete/AffineGroupTransport.lean`: the transported group has
the transported weighted root-generation datum. -/
noncomputable def SplitReductiveDatum.transport {G : AffineGroupHopf.{u, v} k}
    {G' : AffineGroupHopf.{u, w} k} (D : SplitReductiveDatum G)
    (e : G.Coord ≃ₐc[k] G'.Coord) : SplitReductiveDatum G' where
  flat := by
    letI : Module.Flat k G.Coord := D.flat
    exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  rank := D.rank
  torusEmb := AffineGroupHopf.Hom.comp e.symm.toBialgHom D.torusEmb
  torusEmb_surjective := D.torusEmb_surjective.comp e.symm.surjective
  roots := D.roots
  roots_ne_zero := D.roots_ne_zero
  roots_neg := D.roots_neg
  rootEmb := fun α hα => AffineGroupHopf.Hom.comp e.symm.toBialgHom (D.rootEmb α hα)
  rootEmb_surjective := fun α hα => (D.rootEmb_surjective α hα).comp e.symm.surjective
  root_weight := fun α hα => by
    rw [torusConjugationMap_comp, rootWeightMap_comp, D.root_weight α hα]
  generated := by
    intro H' hT hR
    refine le_antisymm (fun a ha => ?_) bot_le
    have hmap :
        (⟨HopfIdeal.map e.symm.toBialgHom H'.ideal⟩ : G.ClosedSubgroup).ideal.toIdeal = ⊥ := by
      refine D.generated _ (fun b hb => ?_) (fun α hα b hb => ?_)
      · let f : G.Coord →ₐ[k] (splitTorus k D.rank).Coord := D.torusEmb
        show f b = 0
        have hle : (⟨HopfIdeal.map e.symm.toBialgHom H'.ideal⟩ :
            G.ClosedSubgroup).ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
          show Ideal.map _ _ ≤ _
          refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
          simp only [Ideal.mem_comap, RingHom.mem_ker]
          exact hT x hx
        exact RingHom.mem_ker.1 (hle hb)
      · let f : G.Coord →ₐ[k] (AdditiveGroupCoordinate.affineGroup k).Coord :=
          D.rootEmb α hα
        show f b = 0
        have hle : (⟨HopfIdeal.map e.symm.toBialgHom H'.ideal⟩ :
            G.ClosedSubgroup).ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
          show Ideal.map _ _ ≤ _
          refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
          simp only [Ideal.mem_comap, RingHom.mem_ker]
          exact hR α hα x hx
        exact RingHom.mem_ker.1 (hle hb)
    have hmem : e.symm a ∈ Ideal.map (e.symm.toBialgHom : G'.Coord →+* G.Coord) H'.ideal.toIdeal :=
      Ideal.mem_map_of_mem _ ha
    rw [show Ideal.map (e.symm.toBialgHom : G'.Coord →+* G.Coord) H'.ideal.toIdeal = ⊥ from hmap]
      at hmem
    simp only [Ideal.mem_bot] at hmem
    have : a = 0 := e.symm.injective (by simpa using! hmem)
    simpa using! this

/-- **`G` admits a weighted root-generation datum** (`SplitReductiveDatum`).
Despite the name this is *not* SGA 3 split reductivity: smoothness, reductive
geometric fibres and the root-datum condition are absent; see
`IsSplitReductiveSGA3` for the strong notion. -/
def IsSplitReductive (G : AffineGroupHopf.{u, v} k) : Prop :=
  Nonempty (SplitReductiveDatum G)

/-- **`G` is weakly (root-generation) reductive.**  By definition this is
`IsSplitReductive G`, i.e. the existence of a weighted root-generation datum
(`SplitReductiveDatum`).  It is **not** SGA 3 reductivity (the target notion,
Exp. XIX 2.7 / XXII): it does not include smoothness, connected or reductive
geometric fibres, maximality of the torus, coroots / a root datum, and it does
not exclude unipotent radicals (`𝔾ₘ ⋉ 𝔾ₐ²` with weights `±1` satisfies it).
Downstream results using this predicate establish or assume only this weak
property.  The strong predicate is `IsSplitReductiveSGA3`
(`RequestProject/Concrete/ReductiveGroupSchemeSGA3.lean`), which implies this
one (`IsSplitReductiveSGA3.isReductive`).  Non-split (fppf-locally split)
forms are the open item `RequestProject/Open/FppfLocallySplitReductive.lean`. -/
def IsReductive (G : AffineGroupHopf.{u, v} k) : Prop :=
  IsSplitReductive G

theorem IsReductive.of_splitReductiveDatum {G : AffineGroupHopf.{u, v} k}
    (D : SplitReductiveDatum G) : IsReductive G := ⟨D⟩

/-- Weakly reductive represented affine groups are flat over the base (the
datum carries flatness as a field). -/
theorem IsReductive.isFlat {G : AffineGroupHopf.{u, v} k}
    (h : IsReductive G) : G.IsFlat :=
  h.elim fun D => D.flat

theorem isReductive_iff_isSplitReductive (G : AffineGroupHopf.{u, v} k) :
    IsReductive G ↔ IsSplitReductive G := Iff.rfl

/-- **Weak (root-generation) reductivity is stable under transport along an
isomorphism.** -/
theorem IsReductive.transport {G : AffineGroupHopf.{u, v} k}
    {G' : AffineGroupHopf.{u, w} k} (h : IsReductive G)
    (e : G.Coord ≃ₐc[k] G'.Coord) : IsReductive G' :=
  h.elim fun D => ⟨D.transport e⟩

end AffineGroupHopf

/-! ## Positive witness: split tori -/

/-- **Every split torus admits a weighted root-generation datum**, with the identity as its maximal
torus and an empty root set. -/
noncomputable def splitTorusDatum (k : Type u) [CommRing k] (r : ℕ) :
    AffineGroupHopf.SplitReductiveDatum (splitTorus k r) where
  flat := by
    induction r with
    | zero =>
        change Module.Flat k k
        infer_instance
    | succ r ih =>
        change Module.Flat k (LaurentPolynomial k ⊗[k] (splitTorus k r).Coord)
        letI : Module.Flat k (splitTorus k r).Coord := ih
        infer_instance
  rank := r
  torusEmb := AffineGroupHopf.Hom.id (splitTorus k r)
  torusEmb_surjective := fun a => ⟨a, rfl⟩
  roots := ∅
  roots_ne_zero := by simp
  roots_neg := by simp
  rootEmb := fun α hα => absurd hα (by simp)
  rootEmb_surjective := fun α hα => absurd hα (by simp)
  root_weight := fun α hα => absurd hα (by simp)
  generated := by
    intro H hT _
    refine le_antisymm (fun a ha => ?_) bot_le
    simpa using! hT a ha

theorem splitTorus_isReductive (k : Type u) [CommRing k] (r : ℕ) :
    AffineGroupHopf.IsReductive (splitTorus k r) :=
  ⟨splitTorusDatum k r⟩

theorem trivial_isReductive (k : Type u) [CommRing k] :
    AffineGroupHopf.IsReductive (AffineGroupHopf.trivial k) :=
  splitTorus_isReductive k 0

/-- `𝔾ₘ` is a split torus of rank one, hence admits a weighted
root-generation datum (weakly reductive). -/
noncomputable def multiplicativeGroupDatum (k : Type u) [CommRing k] :
    AffineGroupHopf.SplitReductiveDatum (AffineGroupHopf.multiplicativeGroup k) where
  flat := by
    change Module.Flat k (LaurentPolynomial k)
    infer_instance
  rank := 1
  torusEmb := (splitTorusOneEquiv k).symm.toBialgHom
  torusEmb_surjective := (splitTorusOneEquiv k).symm.surjective
  roots := ∅
  roots_ne_zero := by simp
  roots_neg := by simp
  rootEmb := fun α hα => absurd hα (by simp)
  rootEmb_surjective := fun α hα => absurd hα (by simp)
  root_weight := fun α hα => absurd hα (by simp)
  generated := by
    intro H hT _
    refine le_antisymm (fun a ha => ?_) bot_le
    have h0 := hT a ha
    have ha0 : a = 0 := (splitTorusOneEquiv k).symm.injective (h0.trans (map_zero _).symm)
    simpa using! ha0

theorem multiplicativeGroup_isReductive (k : Type u) [CommRing k] :
    AffineGroupHopf.IsReductive (AffineGroupHopf.multiplicativeGroup k) :=
  ⟨multiplicativeGroupDatum k⟩

/-! ## Negative witness: the additive group is not reductive -/

/-- The coordinate `X` of `𝔾ₐ` is a primitive element of `k[X]`. -/
theorem additiveGroup_X_isPrimitive (k : Type u) [CommRing k] :
    IsPrimitiveElt k (A := (AdditiveGroupCoordinate.affineGroup k).Coord)
      (Polynomial.X : Polynomial k) :=
  AdditiveGroupCoordinate.comulAlgHom_X k

/-- A bialgebra homomorphism into the base ring is the counit. -/
theorem bialgHom_to_base_eq_counit {A : Type v} [CommRing A] [Bialgebra k A]
    (f : A →ₐc[k] k) (a : A) : f a = Coalgebra.counit (R := k) a := by
  have h := LinearMap.congr_fun (CoalgHomClass.counit_comp (A := A) (B := k) f) a
  rw [LinearMap.comp_apply] at h
  rw [← h]
  simp [CommSemiring.counit_apply]

/-- **A closed immersion of a positive-rank split torus into `𝔾ₐ` does not
exist.**  Composed with the first coordinate projection of the torus, such an
immersion would be a surjective bialgebra map `k[X] → k[T, T⁻¹]` sending `X` to
a primitive element; a group algebra has no nonzero primitive element, so the
image would be the constants. -/
theorem no_torus_closed_immersion_into_additiveGroup
    (k : Type u) [CommRing k] [Nontrivial k] (r : ℕ)
    (ι : AffineGroupHopf.Hom (splitTorus k (r + 1))
      (AdditiveGroupCoordinate.affineGroup k))
    (hι : Function.Surjective
      (ι : (AdditiveGroupCoordinate.affineGroup k).Coord → (splitTorus k (r + 1)).Coord)) :
    False := by
  set ρ : (AdditiveGroupCoordinate.affineGroup k).Coord →ₐc[k] LaurentPolynomial k :=
    (splitTorusFirstProj k r).comp ι with hρdef
  have hsurj : Function.Surjective ρ := (splitTorusFirstProj_surjective k r).comp hι
  have hzero : ρ (Polynomial.X : Polynomial k) = 0 :=
    -- Mathlib v4.34: Laurent polynomials are `AddMonoidAlgebra k ℤ`, a separate structure.
    AddMonoidAlgebraPrimitive.primitive_eq_zero k ℤ _
      ((additiveGroup_X_isPrimitive k).map ρ)
  let ρ' : (AdditiveGroupCoordinate.affineGroup k).Coord →ₐ[k] LaurentPolynomial k := ρ
  have hρ' : ∀ f, ρ' f = ρ f := fun _ => rfl
  have hcoe : (ρ' : Polynomial k →ₐ[k] LaurentPolynomial k)
      = Polynomial.aeval (0 : LaurentPolynomial k) := by
    apply Polynomial.algHom_ext
    show ρ' Polynomial.X = _
    rw [hρ']
    simpa using! hzero
  obtain ⟨f, hf⟩ := hsurj (LaurentPolynomial.T 1)
  have hval : Polynomial.aeval (0 : LaurentPolynomial k) f = LaurentPolynomial.T 1 := by
    rw [← hcoe]
    show ρ' f = _
    rw [hρ']
    exact hf
  rw [← Polynomial.coeff_zero_eq_aeval_zero' f] at hval
  -- Mathlib v4.34: Laurent polynomials are a structure; read coefficients through `.coeff`.
  have e1 : (LaurentPolynomial.T 1 : LaurentPolynomial k).coeff 1 = 1 := by
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have e2 : ((algebraMap k (LaurentPolynomial k)) (f.coeff 0)).coeff 1 = 0 := by
    rw [LaurentPolynomial.algebraMap_apply, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by decide)]
  have h1 := congrArg (fun g : LaurentPolynomial k => g.coeff 1) hval
  simp only [e1, e2] at h1
  exact one_ne_zero h1.symm

/-- **`𝔾ₐ` is not weakly (root-generation) reductive.**  This is the mandatory
negative witness for the predicate (and a fortiori `𝔾ₐ` is not
`IsSplitReductiveSGA3`). -/
theorem not_isReductive_additiveGroup (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ AffineGroupHopf.IsReductive (AdditiveGroupCoordinate.affineGroup k) := by
  rintro ⟨D⟩
  obtain ⟨-, rank, torusEmb, hsurj, roots, hne, -, rootEmb, -, -, hgen⟩ := D
  cases rank with
  | succ r => exact no_torus_closed_immersion_into_additiveGroup k r torusEmb hsurj
  | zero =>
      -- rank `0`: there are no nonzero characters, so there are no roots, and the
      -- trivial subgroup already contains the whole datum.
      have hroots : roots = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun α hα => ?_
        exact hne α hα (funext fun i => absurd i.2 (by omega))
      have hbot :
          (⟨HopfIdeal.augmentation k (AdditiveGroupCoordinate.affineGroup k).Coord⟩ :
              (AdditiveGroupCoordinate.affineGroup k).ClosedSubgroup).ideal.toIdeal = ⊥ := by
        refine hgen _ (fun a ha => ?_) (fun α hα => absurd hα (by simp [hroots]))
        let f : (AdditiveGroupCoordinate.affineGroup k).Coord →ₐc[k] k := torusEmb
        show f a = 0
        rw [bialgHom_to_base_eq_counit f a]
        exact ha
      have hX :
          (Polynomial.X : (AdditiveGroupCoordinate.affineGroup k).Coord)
            ∈ HopfIdeal.augmentationIdeal k (AdditiveGroupCoordinate.affineGroup k).Coord :=
        (HopfIdeal.mem_augmentationIdeal (k := k)
          (A := (AdditiveGroupCoordinate.affineGroup k).Coord)).mpr
            (AdditiveGroupCoordinate.counitAlgHom_X k)
      have hX' :
          (Polynomial.X : (AdditiveGroupCoordinate.affineGroup k).Coord)
            ∈ (⟨HopfIdeal.augmentation k (AdditiveGroupCoordinate.affineGroup k).Coord⟩ :
                (AdditiveGroupCoordinate.affineGroup k).ClosedSubgroup).ideal.toIdeal := hX
      rw [hbot] at hX'
      simp only [Ideal.mem_bot] at hX'
      have hXzero : (Polynomial.X : Polynomial k) = 0 := hX'
      exact Polynomial.X_ne_zero hXzero

/-! ## Forms of the trivial group, and transport along an actual isomorphism -/

/-- **A represented group whose structure map `k → O(G)` is surjective admits
a weighted root-generation datum.**  Such a `G` is a form of the trivial group `Spec k`: the counit is
a surjective bialgebra map onto the coordinate algebra of the rank-zero split
torus, there are no roots, and a closed subgroup on whose ideal the counit
vanishes is the whole group. -/
noncomputable def splitReductiveDatumOfAlgebraMapSurjective {G : AffineGroupHopf.{u, v} k}
    (h : Function.Surjective (algebraMap k G.Coord)) :
    AffineGroupHopf.SplitReductiveDatum G where
  flat := by
    have hinj : Function.Injective (algebraMap k G.Coord) := by
      intro x y hxy
      have hc := congrArg (Bialgebra.counitAlgHom k G.Coord) hxy
      change Coalgebra.counit (R := k) (algebraMap k G.Coord x) =
        Coalgebra.counit (R := k) (algebraMap k G.Coord y) at hc
      rw [Bialgebra.counit_algebraMap, Bialgebra.counit_algebraMap] at hc
      exact hc
    let e : k ≃ₐ[k] G.Coord :=
      AlgEquiv.ofBijective (Algebra.ofId k G.Coord) ⟨hinj, h⟩
    exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  rank := 0
  torusEmb := Bialgebra.counitBialgHom k G.Coord
  torusEmb_surjective := by
    intro r
    exact ⟨algebraMap k G.Coord r, Bialgebra.counit_algebraMap (A := G.Coord) r⟩
  roots := ∅
  roots_ne_zero := by simp
  roots_neg := by simp
  rootEmb := fun α hα => absurd hα (by simp)
  rootEmb_surjective := fun α hα => absurd hα (by simp)
  root_weight := fun α hα => absurd hα (by simp)
  generated := by
    intro H hT _
    refine le_antisymm (fun a ha => ?_) bot_le
    obtain ⟨r, rfl⟩ := h a
    have hr : (Coalgebra.counit (R := k) (algebraMap k G.Coord r) : k) = 0 := hT _ ha
    rw [Bialgebra.counit_algebraMap (A := G.Coord)] at hr
    simp [hr]

/-- **A represented group whose structure map `k → O(G)` is surjective is
weakly (root-generation) reductive.** -/
theorem isReductive_of_algebraMap_surjective {G : AffineGroupHopf.{u, v} k}
    (h : Function.Surjective (algebraMap k G.Coord)) : AffineGroupHopf.IsReductive G :=
  ⟨splitReductiveDatumOfAlgebraMapSurjective h⟩

/-- **Weak (root-generation) reductivity is invariant under an actual
isomorphism of represented groups.**  This is the step that the derived-centre blueprint used to assume as
an external standard theorem; with `IsReductive` an actual predicate it is a
consequence of `AffineGroupHopf.IsReductive.transport`. -/
theorem AffineGroupHopf.IsReductive.of_isIsomorphism {G H : AffineGroupHopf.{u, v} k}
    {φ : AffineGroupHopf.Hom G H}
    (hφ : φ.IsIsomorphism) (hG : AffineGroupHopf.IsReductive G) :
    AffineGroupHopf.IsReductive H :=
  hG.transport hφ.coordEquiv.symm

end VasiuICM
