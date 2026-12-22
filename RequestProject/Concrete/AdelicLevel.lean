import RequestProject.Concrete.AffineGroupPoints
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search on adic completions and adeles is slower.
set_option synthInstance.maxHeartbeats 400000

/-!
# Local and finite-adelic level carriers

These carriers put the three levels used by the Vasiu production path in
their actual ambient groups:

* `PAdicLevel p hp G` is a subgroup of `G(Q_p)`;
* `AwayFromPLevel p hp G` is a subgroup of `G(A_f^p)`;
* `FiniteAdelicLevel G` is a subgroup of `G(A_f)`.

The compact-open predicates use the topology induced by all coordinate
evaluations.  No topology instance is installed globally on represented point
spaces.
-/

open scoped RestrictedProduct
open IsDedekindDomain

namespace VasiuICM

universe u v w

/-- The finite adele ring of `Q`. -/
noncomputable abbrev RationalFiniteAdeleRing : Type :=
  IsDedekindDomain.FiniteAdeleRing ℤ ℚ

/-- `Q_p`, with the primality witness included in the type abbreviation so
downstream carriers do not need a separate `Fact p.Prime` parameter. -/
noncomputable abbrev RationalPadicField (p : ℕ) (hp : p.Prime) : Type :=
  @Padic p ⟨hp⟩

/-- The finite places of `Q` other than the height-one prime `(p)`. -/
abbrev RationalAwayFromPPlaces (p : ℕ) : Type :=
  {v : HeightOneSpectrum ℤ // v.asIdeal ≠ Ideal.span {(p : ℤ)}}

/-- The finite adeles of `Q` away from `p`, as the restricted product over all
height-one primes other than `(p)`.

This is an opaque carrier, as is Mathlib's full `FiniteAdeleRing`: explicit
algebraic and topological instances below prevent the generic restricted-
product instances from producing incoherent typeclass diamonds. -/
noncomputable def RationalAwayFromPAdeleRing
    (p : ℕ) (_hp : p.Prime) : Type :=
  Πʳ v : RationalAwayFromPPlaces p,
    [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]

noncomputable instance rationalAwayFromPAdeleRingCommRing
    (p : ℕ) (hp : p.Prime) :
    CommRing (RationalAwayFromPAdeleRing p hp) :=
  inferInstanceAs <| CommRing <|
    Πʳ v : RationalAwayFromPPlaces p,
      [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]

noncomputable instance rationalAwayFromPAdeleRingTopologicalSpace
    (p : ℕ) (hp : p.Prime) :
    TopologicalSpace (RationalAwayFromPAdeleRing p hp) :=
  inferInstanceAs <| TopologicalSpace <|
    Πʳ v : RationalAwayFromPPlaces p,
      [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]

@[ext]
theorem rationalAwayFromPAdeleRing_ext
    {p : ℕ} {hp : p.Prime}
    {a b : RationalAwayFromPAdeleRing p hp}
    (h : ∀ v, a.1 v = b.1 v) : a = b :=
  Subtype.ext (funext h)

noncomputable instance rationalAwayFromPAdeleRingDFunLike
    (p : ℕ) (hp : p.Prime) :
    DFunLike (RationalAwayFromPAdeleRing p hp)
      (RationalAwayFromPPlaces p)
      (fun v => v.1.adicCompletion ℚ) where
  coe a := a.1
  coe_injective _ _ h := rationalAwayFromPAdeleRing_ext (congrFun h)

noncomputable instance rationalAwayFromPAdeleRingIsTopologicalRing
    (p : ℕ) (hp : p.Prime) :
    IsTopologicalRing (RationalAwayFromPAdeleRing p hp) :=
  haveI : Fact (∀ v : RationalAwayFromPPlaces p,
      IsOpen (v.1.adicCompletionIntegers ℚ :
        Set (v.1.adicCompletion ℚ))) :=
    ⟨fun _ => Valued.isOpen_valuationSubring _⟩
  RestrictedProduct.isTopologicalRing
    (fun v : RationalAwayFromPPlaces p => v.1.adicCompletion ℚ)

-- Mathlib v4.31: unifying the restricted-product ring instances is slow here.
set_option maxHeartbeats 1600000 in
/-- Restriction of a finite adele to its components away from `p`. -/
noncomputable def rationalFiniteAdeleAwayRestriction
    (p : ℕ) (hp : p.Prime) :
    RationalFiniteAdeleRing →+* RationalAwayFromPAdeleRing p hp :=
  -- Mathlib v4.31: state the map on the bare restricted products first, so the
  -- elaborator does not unfold the carrier definitions while checking the arguments.
  (RestrictedProduct.mapAlongRingHom
    (B₁ := fun v : HeightOneSpectrum ℤ => v.adicCompletionIntegers ℚ)
    (B₂ := fun v : RationalAwayFromPPlaces p => v.1.adicCompletionIntegers ℚ)
    (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
    (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (fun v : RationalAwayFromPPlaces p => v.1.adicCompletion ℚ)
    (fun v : RationalAwayFromPPlaces p => v.1)
    Subtype.val_injective.tendsto_cofinite
    (fun v => RingHom.id (v.1.adicCompletion ℚ))
    (Filter.Eventually.of_forall fun _ _ h => by simpa using h) :
    (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]) →+*
      Πʳ v : RationalAwayFromPPlaces p,
        [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ])

/-- The diagonal `Q`-algebra structure on the away-from-`p` finite adeles. -/
noncomputable instance rationalAwayFromPAdeleRingAlgebra
    (p : ℕ) (hp : p.Prime) : Algebra ℚ (RationalAwayFromPAdeleRing p hp) :=
  (((rationalFiniteAdeleAwayRestriction p hp).comp
    (IsDedekindDomain.FiniteAdeleRing.algebraMap ℤ ℚ)).toAlgebra)

/-- Restriction from all finite adeles to the factors away from `p`, as a
`Q`-algebra homomorphism. -/
noncomputable def rationalFiniteAdeleAwayRestrictionAlgHom
    (p : ℕ) (hp : p.Prime) :
    RationalFiniteAdeleRing →ₐ[ℚ] RationalAwayFromPAdeleRing p hp where
  toRingHom := rationalFiniteAdeleAwayRestriction p hp
  commutes' _ := rfl

namespace AffineGroupHopf.Points

variable {k : Type u} [CommRing k]
variable (G : AffineGroupHopf.{u, v} k)
variable (A : Type w) [CommRing A] [Algebra k A] [TopologicalSpace A]

/-- The topology on represented `A`-points induced by all coordinate
evaluations `G(A) -> A`. -/
noncomputable def evaluationTopology : TopologicalSpace (G.Points A) :=
  TopologicalSpace.induced (fun f : G.Points A => (fun x : G.Coord => f x))
    (inferInstanceAs (TopologicalSpace (G.Coord → A)))

/-- The coordinate-function map is continuous for the evaluation topology. -/
theorem coordinateFunction_continuous :
    @Continuous (G.Points A) (G.Coord → A) (evaluationTopology G A) _
      (fun f => (fun x : G.Coord => f x)) := by
  letI : TopologicalSpace (G.Points A) := evaluationTopology G A
  exact continuous_induced_dom

/-- Every coordinate evaluation is continuous for the evaluation topology. -/
theorem evaluation_continuous (x : G.Coord) :
    @Continuous (G.Points A) A (evaluationTopology G A) _
      (fun f => f x) := by
  letI : TopologicalSpace (G.Points A) := evaluationTopology G A
  exact (continuous_apply x).comp continuous_induced_dom

end AffineGroupHopf.Points

namespace AffineGroupHopf.Hom

/-- A represented group morphism induces a continuous map on point groups
equipped with their coordinate-evaluation topologies. -/
theorem pointsMap_continuous_evaluationTopology
    {k : Type u} [CommRing k]
    {G H : AffineGroupHopf.{u, v} k}
    {A : Type w} [CommRing A] [Algebra k A] [TopologicalSpace A]
    (f : AffineGroupHopf.Hom G H) :
    @Continuous (G.Points A) (H.Points A)
      (AffineGroupHopf.Points.evaluationTopology G A)
      (AffineGroupHopf.Points.evaluationTopology H A)
      (AffineGroupHopf.Hom.pointsMap (A := A) f) := by
  letI : TopologicalSpace (G.Points A) :=
    AffineGroupHopf.Points.evaluationTopology G A
  letI : TopologicalSpace (H.Points A) :=
    AffineGroupHopf.Points.evaluationTopology H A
  rw [continuous_induced_rng]
  exact continuous_pi fun x =>
    AffineGroupHopf.Points.evaluation_continuous G A (f x)

end AffineGroupHopf.Hom

/-- A level subgroup in the actual local point group `G(Q_p)`. -/
structure PAdicLevel (p : ℕ) (hp : p.Prime)
    (G : AffineGroupHopf.{0, v} ℚ) where
  subgroup : Subgroup (G.Points (RationalPadicField p hp))

/-- A level subgroup in the actual prime-to-`p` point group `G(A_f^p)`. -/
structure AwayFromPLevel (p : ℕ) (hp : p.Prime)
    (G : AffineGroupHopf.{0, v} ℚ) where
  subgroup : Subgroup (G.Points (RationalAwayFromPAdeleRing p hp))

/-- A level subgroup in the actual finite-adelic point group `G(A_f)`. -/
structure FiniteAdelicLevel (G : AffineGroupHopf.{0, v} ℚ) where
  subgroup : Subgroup (G.Points RationalFiniteAdeleRing)

namespace PAdicLevel

/-- The unrestricted local level, useful for mathematically degenerate probes
but not admissible as an M1 level. -/
noncomputable def top {p : ℕ} {hp : p.Prime}
    {G : AffineGroupHopf.{0, v} ℚ} : PAdicLevel p hp G :=
  ⟨⊤⟩

/-- A rational group morphism carries one p-adic level into another. -/
def MapsTo {p : ℕ} {hp : p.Prime}
    {G H : AffineGroupHopf.{0, v} ℚ}
    (K : PAdicLevel p hp G) (L : PAdicLevel p hp H)
    (f : AffineGroupHopf.Hom G H) : Prop :=
  K.subgroup.map
    (AffineGroupHopf.Hom.pointsMap (A := RationalPadicField p hp) f) ≤ L.subgroup

/-- Compatibility of local levels composes along represented group
morphisms. -/
theorem mapsTo_comp {p : ℕ} {hp : p.Prime}
    {G H J : AffineGroupHopf.{0, v} ℚ}
    (K : PAdicLevel p hp G) (L : PAdicLevel p hp H)
    (M : PAdicLevel p hp J)
    (f : AffineGroupHopf.Hom G H) (g : AffineGroupHopf.Hom H J)
    (hf : K.MapsTo L f) (hg : L.MapsTo M g) :
    K.MapsTo M (AffineGroupHopf.Hom.comp g f) := by
  rintro y ⟨x, hx, rfl⟩
  have hfx :
      AffineGroupHopf.Hom.pointsMap (A := RationalPadicField p hp) f x ∈
        L.subgroup :=
    hf ⟨x, hx, rfl⟩
  have hgfx :
      AffineGroupHopf.Hom.pointsMap (A := RationalPadicField p hp) g
          (AffineGroupHopf.Hom.pointsMap (A := RationalPadicField p hp) f x) ∈
        M.subgroup :=
    hg ⟨_, hfx, rfl⟩
  simpa [AffineGroupHopf.Hom.pointsMap_comp] using! hgfx

/-- Compact-openness in the coordinate-evaluation topology on `G(Q_p)`. -/
def IsCompactOpen {p : ℕ} {hp : p.Prime}
    {G : AffineGroupHopf.{0, v} ℚ} (K : PAdicLevel p hp G) : Prop :=
  @IsCompact (G.Points (RationalPadicField p hp))
      (AffineGroupHopf.Points.evaluationTopology G (RationalPadicField p hp))
      (K.subgroup : Set (G.Points (RationalPadicField p hp))) ∧
    @IsOpen (G.Points (RationalPadicField p hp))
      (AffineGroupHopf.Points.evaluationTopology G (RationalPadicField p hp))
      (K.subgroup : Set (G.Points (RationalPadicField p hp)))

end PAdicLevel

namespace AwayFromPLevel

/-- The unrestricted away-from-`p` level, for probe constructions only. -/
noncomputable def top {p : ℕ} {hp : p.Prime}
    {G : AffineGroupHopf.{0, v} ℚ} : AwayFromPLevel p hp G :=
  ⟨⊤⟩

/-- A rational group morphism carries one away-from-`p` level into another. -/
def MapsTo {p : ℕ} {hp : p.Prime}
    {G H : AffineGroupHopf.{0, v} ℚ}
    (K : AwayFromPLevel p hp G) (L : AwayFromPLevel p hp H)
    (f : AffineGroupHopf.Hom G H) : Prop :=
  K.subgroup.map
      (AffineGroupHopf.Hom.pointsMap
        (A := RationalAwayFromPAdeleRing p hp) f) ≤ L.subgroup

/-- Compatibility of away-from-`p` levels composes along represented group
morphisms. -/
theorem mapsTo_comp {p : ℕ} {hp : p.Prime}
    {G H J : AffineGroupHopf.{0, v} ℚ}
    (K : AwayFromPLevel p hp G) (L : AwayFromPLevel p hp H)
    (M : AwayFromPLevel p hp J)
    (f : AffineGroupHopf.Hom G H) (g : AffineGroupHopf.Hom H J)
    (hf : K.MapsTo L f) (hg : L.MapsTo M g) :
    K.MapsTo M (AffineGroupHopf.Hom.comp g f) := by
  rintro y ⟨x, hx, rfl⟩
  have hfx :
      AffineGroupHopf.Hom.pointsMap
          (A := RationalAwayFromPAdeleRing p hp) f x ∈ L.subgroup :=
    hf ⟨x, hx, rfl⟩
  have hgfx :
      AffineGroupHopf.Hom.pointsMap
          (A := RationalAwayFromPAdeleRing p hp) g
          (AffineGroupHopf.Hom.pointsMap
            (A := RationalAwayFromPAdeleRing p hp) f x) ∈ M.subgroup :=
    hg ⟨_, hfx, rfl⟩
  simpa [AffineGroupHopf.Hom.pointsMap_comp] using! hgfx

/-- Compact-openness in the coordinate-evaluation topology on `G(A_f^p)`. -/
def IsCompactOpen {p : ℕ} {hp : p.Prime}
    {G : AffineGroupHopf.{0, v} ℚ} (K : AwayFromPLevel p hp G) : Prop :=
  @IsCompact (G.Points (RationalAwayFromPAdeleRing p hp))
      (AffineGroupHopf.Points.evaluationTopology G
        (RationalAwayFromPAdeleRing p hp))
      (K.subgroup : Set (G.Points (RationalAwayFromPAdeleRing p hp))) ∧
    @IsOpen (G.Points (RationalAwayFromPAdeleRing p hp))
      (AffineGroupHopf.Points.evaluationTopology G
        (RationalAwayFromPAdeleRing p hp))
      (K.subgroup : Set (G.Points (RationalAwayFromPAdeleRing p hp)))

end AwayFromPLevel

namespace FiniteAdelicLevel

/-- The unrestricted finite-adelic level, for probe constructions only. -/
noncomputable def top {G : AffineGroupHopf.{0, v} ℚ} : FiniteAdelicLevel G :=
  ⟨⊤⟩

/-- Restrict a full finite-adelic level to its image in the point group away
from `p`. -/
noncomputable def awayRestriction
    {G : AffineGroupHopf.{0, v} ℚ}
    (p : ℕ) (hp : p.Prime) (K : FiniteAdelicLevel G) :
    AwayFromPLevel p hp G :=
  ⟨K.subgroup.map
    (AffineGroupHopf.Points.mapAlg G
      (rationalFiniteAdeleAwayRestrictionAlgHom p hp))⟩

/-- A rational group morphism carries one finite-adelic level into another. -/
def MapsTo {G H : AffineGroupHopf.{0, v} ℚ}
    (K : FiniteAdelicLevel G) (L : FiniteAdelicLevel H)
    (f : AffineGroupHopf.Hom G H) : Prop :=
  K.subgroup.map
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) f) ≤ L.subgroup

/-- Restriction away from `p` preserves compatibility under represented group
morphisms. -/
theorem awayRestriction_mapsTo
    {G H : AffineGroupHopf.{0, v} ℚ}
    (p : ℕ) (hp : p.Prime)
    (K : FiniteAdelicLevel G) (L : FiniteAdelicLevel H)
    (f : AffineGroupHopf.Hom G H)
    (h : K.MapsTo L f) :
    (K.awayRestriction p hp).MapsTo (L.awayRestriction p hp) f := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨a, ha, rfl⟩ := hx
  have hfa :
      AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) f a ∈
        L.subgroup :=
    h ⟨a, ha, rfl⟩
  refine ⟨AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) f a,
    hfa, ?_⟩
  apply AffineGroupHopf.Points.ext
  intro b
  rfl

/-- Compatibility of full finite-adelic levels composes along represented
group morphisms. -/
theorem mapsTo_comp {G H J : AffineGroupHopf.{0, v} ℚ}
    (K : FiniteAdelicLevel G) (L : FiniteAdelicLevel H)
    (M : FiniteAdelicLevel J)
    (f : AffineGroupHopf.Hom G H) (g : AffineGroupHopf.Hom H J)
    (hf : K.MapsTo L f) (hg : L.MapsTo M g) :
    K.MapsTo M (AffineGroupHopf.Hom.comp g f) := by
  rintro y ⟨x, hx, rfl⟩
  have hfx :
      AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) f x ∈
        L.subgroup :=
    hf ⟨x, hx, rfl⟩
  have hgfx :
      AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) g
          (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) f x) ∈
        M.subgroup :=
    hg ⟨_, hfx, rfl⟩
  simpa [AffineGroupHopf.Hom.pointsMap_comp] using! hgfx

/-- Compact-openness in the coordinate-evaluation topology on `G(A_f)`. -/
def IsCompactOpen {G : AffineGroupHopf.{0, v} ℚ}
    (K : FiniteAdelicLevel G) : Prop :=
  @IsCompact (G.Points RationalFiniteAdeleRing)
      (AffineGroupHopf.Points.evaluationTopology G RationalFiniteAdeleRing)
      (K.subgroup : Set (G.Points RationalFiniteAdeleRing)) ∧
    @IsOpen (G.Points RationalFiniteAdeleRing)
      (AffineGroupHopf.Points.evaluationTopology G RationalFiniteAdeleRing)
      (K.subgroup : Set (G.Points RationalFiniteAdeleRing))

end FiniteAdelicLevel

end VasiuICM
