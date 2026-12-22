import RequestProject.Conditional.AE3ContractedQuotientFlatness
import RequestProject.Conditional.AE3PiContractedFactorization
import RequestProject.Conditional.SGA3RepresentedBigCell
import Mathlib.RingTheory.Smooth.Locus

/-!
# A represented root/big-cell smoothness certificate for `H₀'`

The existing normalized-root layer constructs actual morphisms
`Gₐ → GL_n`, their ordered positive and negative products, and the actual
three-factor big-cell coordinate map.  A dense open by itself does not prove
smoothness.  The missing SGA 3 input is that translates of the root-built big
cell give principal open charts of `H₀'`.

This file states that input without a caller-selected smoothness conclusion:
the represented root and torus maps must land in the actual `H₀'`; the
big-cell factorization then follows from its Hopf coideal.  Its maps on a
family of principal localizations must be bijective, and the corresponding
principal opens must cover, expressed concretely by their elements spanning
the unit ideal.  From smoothness of the represented torus, the root parameters
and hence the big-cell domain are smooth; locality then proves the actual
`Algebra.Smooth` property of `O(H₀')`, and therefore the flatness used by the
represented closure construction.
-/

namespace VasiuICM

universe u v w

open AE3NormalizedRootRecoveryData
open PiLocalizationBase PiLocalizedAE3Group
open scoped TensorProduct

namespace AffineGroupHopf

variable {k : Type u} [CommRing k]

/-- Products of smooth represented affine groups are smooth. -/
theorem IsSmooth.prod
    {G : AffineGroupHopf.{u, v} k} {H : AffineGroupHopf.{u, w} k}
    (hG : G.IsSmooth) (hH : H.IsSmooth) : (prod G H).IsSmooth := by
  letI : Algebra.Smooth k G.Coord := hG
  letI : Algebra.Smooth k H.Coord := hH
  change Algebra.Smooth k (G.Coord ⊗[k] H.Coord)
  exact Algebra.Smooth.comp k G.Coord (G.Coord ⊗[k] H.Coord)

/-- The represented additive group is smooth over every base ring. -/
theorem additiveGroup_isSmooth :
    (AdditiveGroupCoordinate.affineGroup k).IsSmooth := by
  change Algebra.Smooth k (Polynomial k)
  exact ⟨inferInstance, inferInstance⟩

/-- Every finite represented power of a smooth affine group is smooth. -/
theorem IsSmooth.pow (G : AffineGroupHopf.{u, u} k) (hG : G.IsSmooth) :
    ∀ m, (AffineGroupHopf.pow G m).IsSmooth
  | 0 => by
      change Algebra.Smooth k k
      exact ⟨inferInstance, inferInstance⟩
  | m + 1 => hG.prod (IsSmooth.pow G hG m)

/-! ### Multiplication preserves factorization through a closed subgroup -/

/-- Two possibly different coordinate maps that annihilate `I` annihilate
`I ⊗ A + A ⊗ I` after tensoring. -/
theorem tensorMap_eq_zero_of_mem_idealTensorSum
    {A : Type v} [CommRing A] [Algebra k A]
    {X : Type w} [CommRing X] [Algebra k X]
    {Y : Type*} [CommRing Y] [Algebra k Y]
    {I : Ideal A} (f : A →ₐ[k] X) (g : A →ₐ[k] Y)
    (hf : ∀ a ∈ I, f a = 0) (hg : ∀ a ∈ I, g a = 0)
    {x : A ⊗[k] A} (hx : x ∈ idealTensorSum k I) :
    TensorProduct.map f.toLinearMap g.toLinearMap x = 0 := by
  have hsubf : f.toLinearMap ∘ₗ ((I.restrictScalars k).subtype) = 0 := by
    ext a
    exact hf a.1 a.2
  have hsubg : g.toLinearMap ∘ₗ ((I.restrictScalars k).subtype) = 0 := by
    ext a
    exact hg a.1 a.2
  have hle : idealTensorSum k I ≤ LinearMap.ker
      (TensorProduct.map f.toLinearMap g.toLinearMap) := by
    refine sup_le (LinearMap.range_le_ker_iff.mpr ?_)
      (LinearMap.range_le_ker_iff.mpr ?_)
    · rw [← TensorProduct.map_comp, hsubf, LinearMap.comp_id,
        TensorProduct.map_zero_left]
    · rw [← TensorProduct.map_comp, hsubg, LinearMap.comp_id,
        TensorProduct.map_zero_right]
  exact hle hx

/-- Multiplying two actual scheme maps that land in a closed subgroup again
lands in that subgroup. -/
theorem multiplyMaps_annihilates
    {G : AffineGroupHopf.{u, v} k}
    {X : AffineGroupHopf.{u, w} k} {Y : AffineGroupHopf.{u, u} k}
    (H : G.ClosedSubgroup)
    (f : AffineGroupHopf.SchemeHom X G)
    (g : AffineGroupHopf.SchemeHom Y G)
    (hf : ∀ a ∈ H.ideal.toIdeal, f a = 0)
    (hg : ∀ a ∈ H.ideal.toIdeal, g a = 0) :
    ∀ a ∈ H.ideal.toIdeal, multiplyMaps f g a = 0 := by
  intro a ha
  exact tensorMap_eq_zero_of_mem_idealTensorSum f g hf hg
    (H.ideal.comul_mem a ha)

/-- An ordered product of actual subgroup-valued maps still lands in the
closed subgroup. -/
theorem orderedProductMaps_annihilates
    {G : AffineGroupHopf.{u, v} k} (U : AffineGroupHopf.{u, u} k)
    (H : G.ClosedSubgroup) :
    ∀ (m : ℕ) (f : Fin m → AffineGroupHopf.SchemeHom U G),
      (∀ i a, a ∈ H.ideal.toIdeal → f i a = 0) →
      ∀ a ∈ H.ideal.toIdeal, orderedProductMaps G U m f a = 0
  | 0, f, hf => by
      intro a ha
      exact H.ideal.counit_zero a ha
  | m + 1, f, hf => by
      intro a ha
      exact multiplyMaps_annihilates H (f 0)
        (orderedProductMaps G U m (fun i ↦ f i.succ))
        (hf 0)
        (orderedProductMaps_annihilates U H m (fun i ↦ f i.succ)
          (fun i ↦ hf i.succ)) a ha

/-- A three-factor product lands in a closed subgroup when every factor does. -/
theorem multiplyThreeMaps_annihilates
    {G : AffineGroupHopf.{u, v} k}
    {X Y Z : AffineGroupHopf.{u, u} k}
    (H : G.ClosedSubgroup)
    (f : AffineGroupHopf.SchemeHom X G)
    (g : AffineGroupHopf.SchemeHom Y G)
    (h : AffineGroupHopf.SchemeHom Z G)
    (hf : ∀ a ∈ H.ideal.toIdeal, f a = 0)
    (hg : ∀ a ∈ H.ideal.toIdeal, g a = 0)
    (hh : ∀ a ∈ H.ideal.toIdeal, h a = 0) :
    ∀ a ∈ H.ideal.toIdeal, multiplyThreeMaps f g h a = 0 :=
  multiplyMaps_annihilates H f (multiplyMaps g h) hf
    (multiplyMaps_annihilates H g h hg hh)

end AffineGroupHopf

namespace H0PrimeRootBigCell

/-! ## A general principal-open smooth cover -/

/-- A concrete principal-open cover on which an affine algebra is smooth.
The cover condition is the unit-ideal equation, rather than an abstract
predicate named `Covers`. -/
structure PrincipalSmoothCover
    (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A] where
  Index : Type w
  element : Index → A
  span_range_eq_top : Ideal.span (Set.range element) = ⊤
  smooth_away : ∀ i, Algebra.Smooth k (Localization.Away (element i))

namespace PrincipalSmoothCover

/-- Smoothness is local on a principal-open cover for a finitely presented
affine algebra. -/
theorem smooth
    {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
    [Algebra.FinitePresentation k A]
    (C : PrincipalSmoothCover.{u, v, w} k A) : Algebra.Smooth k A := by
  refine ⟨(Algebra.smoothLocus_eq_univ_iff.mp ?_), inferInstance⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ : ∃ i, C.element i ∉ x.asIdeal := by
    by_contra h
    push_neg at h
    have hle : Ideal.span (Set.range C.element) ≤ x.asIdeal := by
      rw [Ideal.span_le]
      rintro a ⟨i, rfl⟩
      exact h i
    rw [C.span_range_eq_top] at hle
    exact x.2.ne_top (top_unique hle)
  have hsmooth := C.smooth_away i
  letI : Algebra.Smooth k (Localization.Away (C.element i)) := hsmooth
  have hopen :
      ↑(PrimeSpectrum.basicOpen (C.element i)) ⊆ Algebra.smoothLocus k A :=
    Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr inferInstance
  exact hopen (by simpa using! hi)

/-- Construct a principal smooth cover from actual localized equivalences to
smooth affine charts.  This is the form needed for the SGA3/Vasiu
amalgamated-sum charts: each basic open of the target algebra is identified
with a concrete smooth algebra over the same base. -/
noncomputable def ofLocalizedEquiv
    {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
    {Index : Type w}
    (element : Index → A)
    (span_range_eq_top : Ideal.span (Set.range element) = ⊤)
    (Chart : Index → Type v)
    [∀ i, CommRing (Chart i)]
    [∀ i, Algebra k (Chart i)]
    [∀ i, Algebra.Smooth k (Chart i)]
    (localizedEquiv : ∀ i, Localization.Away (element i) ≃ₐ[k] Chart i) :
    PrincipalSmoothCover k A where
  Index := Index
  element := element
  span_range_eq_top := span_range_eq_top
  smooth_away := by
    intro i
    exact Algebra.Smooth.of_equiv (localizedEquiv i).symm

end PrincipalSmoothCover

/-! ## The root-built big cell factored through an actual closed subgroup -/

variable {k : Type u} [CommRing k]
variable {n : Type u} [Fintype n] [DecidableEq n]
variable {p s : ℕ}

/-- The actual root-built three-factor coordinate map.  This is the map used
by `SGA3RepresentedBigCellData.bigCellMap₁`, exposed here without unfolding
the full dependent big-cell package. -/
noncomputable def rootBuiltBigCellMap
    (D : AE3NormalizedRootRecoveryData p s k n)
    (B : SGA3RepresentedBigCellData D) :
    (GeneralLinearCoordinate.affineGroup n k).Coord →ₐ[k]
      (representedBigCellDomain D B.Torus).Coord :=
  AffineGroupHopf.multiplyThreeMaps D.negativeOrderedRootMap₁
    B.torusFactor₁.toSchemeHom D.positiveOrderedRootMap₁

/-- Factor the actual root-built big-cell map through a closed subgroup when
its coordinate map annihilates that subgroup's Hopf ideal. -/
noncomputable def factoredBigCellMap
    (D : AE3NormalizedRootRecoveryData p s k n)
    (B : SGA3RepresentedBigCellData D)
    (H : (GeneralLinearCoordinate.affineGroup n k).ClosedSubgroup)
    (h : ∀ a ∈ H.ideal.toIdeal, rootBuiltBigCellMap D B a = 0) :
    H.toAffineGroup.Coord →ₐ[k] (representedBigCellDomain D B.Torus).Coord :=
  Ideal.Quotient.liftₐ H.ideal.toIdeal (rootBuiltBigCellMap D B) h

@[simp]
theorem factoredBigCellMap_mk
    (D : AE3NormalizedRootRecoveryData p s k n)
    (B : SGA3RepresentedBigCellData D)
    (H : (GeneralLinearCoordinate.affineGroup n k).ClosedSubgroup)
    (h : ∀ a ∈ H.ideal.toIdeal, rootBuiltBigCellMap D B a = 0) (a :
      (GeneralLinearCoordinate.affineGroup n k).Coord) :
    factoredBigCellMap D B H h (H.ideal.mkAlgHom a) =
      rootBuiltBigCellMap D B a :=
  rfl

/-- The represented root parameter groups in the SGA 3 big cell are smooth. -/
theorem positiveRootParameterGroup_isSmooth
    (D : AE3NormalizedRootRecoveryData p s k n) :
    D.positiveRootParameterGroup.IsSmooth :=
  AffineGroupHopf.IsSmooth.pow (AdditiveGroupCoordinate.affineGroup k)
    AffineGroupHopf.additiveGroup_isSmooth D.positiveRootCount

theorem negativeRootParameterGroup_isSmooth
    (D : AE3NormalizedRootRecoveryData p s k n) :
    D.negativeRootParameterGroup.IsSmooth :=
  AffineGroupHopf.IsSmooth.pow (AdditiveGroupCoordinate.affineGroup k)
    AffineGroupHopf.additiveGroup_isSmooth D.negativeRootCount

/-- A smooth torus factor makes the represented root-built big-cell domain
smooth. -/
theorem representedBigCellDomain_isSmooth
    (D : AE3NormalizedRootRecoveryData p s k n)
    (B : SGA3RepresentedBigCellData D) (hT : B.Torus.IsSmooth) :
    (representedBigCellDomain D B.Torus).IsSmooth :=
  (negativeRootParameterGroup_isSmooth D).prod
    (hT.prod (positiveRootParameterGroup_isSmooth D))

/-- If every represented root morphism and a represented torus morphism land
in `H`, their actual ordered-root three-factor multiplication map lands in
`H`. -/
theorem rootTorusRootMap_annihilates
    (D : AE3NormalizedRootRecoveryData p s k n)
    (H : (GeneralLinearCoordinate.affineGroup n k).ClosedSubgroup)
    {T : AffineGroupHopf.{u, u} k}
    (torus : AffineGroupHopf.Hom T
      (GeneralLinearCoordinate.affineGroup n k))
    (hroot : ∀ α a, a ∈ H.ideal.toIdeal →
      D.representedRootHom₁ α a = 0)
    (htorus : ∀ a ∈ H.ideal.toIdeal, torus a = 0) :
    ∀ a ∈ H.ideal.toIdeal,
      AffineGroupHopf.multiplyThreeMaps D.negativeOrderedRootMap₁
        torus.toSchemeHom D.positiveOrderedRootMap₁ a = 0 := by
  have hneg : ∀ a ∈ H.ideal.toIdeal, D.negativeOrderedRootMap₁ a = 0 := by
    apply AffineGroupHopf.orderedProductMaps_annihilates
    intro i a ha
    exact hroot ((D.negativeRootEquivFin).symm i).1 a ha
  have hpos : ∀ a ∈ H.ideal.toIdeal, D.positiveOrderedRootMap₁ a = 0 := by
    apply AffineGroupHopf.orderedProductMaps_annihilates
    intro i a ha
    exact hroot ((D.positiveRootEquivFin).symm i).1 a ha
  exact AffineGroupHopf.multiplyThreeMaps_annihilates H
    D.negativeOrderedRootMap₁ torus.toSchemeHom
    D.positiveOrderedRootMap₁ hneg htorus hpos

/-- Concrete closed-subgroup containment supplies the root-factorization
hypothesis used by the big-cell certificate.  The ideal direction says that
the represented root subgroup is contained in `H`; no root map is postulated
separately. -/
theorem rootFactors_of_ideal_le_rootSubgroups
    (D : AE3NormalizedRootRecoveryData p s k n)
    (H : (GeneralLinearCoordinate.affineGroup n k).ClosedSubgroup)
    (hle : ∀ α, H.ideal.toIdeal ≤
      (D.representedRootSubgroup₁ α).ideal.toIdeal) :
    ∀ α a, a ∈ H.ideal.toIdeal → D.representedRootHom₁ α a = 0 := by
  intro α a ha
  have hker := hle α ha
  change D.representedRootHom₁ α a = 0 at hker
  exact hker

/-! ## Root-built principal charts on an arbitrary affine algebra -/

/-- A family of actual principal charts modeled by a represented root-built
big-cell domain.  This applies before a contracted ideal has been proved to be
a Hopf ideal: `A` is only a concrete affine algebra, and `coordinateMap` is an
actual algebra homomorphism. -/
structure RootBigCellPrincipalCover
    (A : Type v) [CommRing A] [Algebra k A]
    (D : AE3NormalizedRootRecoveryData p s k n)
    (B : SGA3RepresentedBigCellData D) where
  coordinateMap : A →ₐ[k] (representedBigCellDomain D B.Torus).Coord
  torus_smooth : B.Torus.IsSmooth
  Cover : Type w
  coverElement : Cover → A
  cover_span_eq_top : Ideal.span (Set.range coverElement) = ⊤
  localizedBigCell_bijective : ∀ i, Function.Bijective
    (Localization.awayMapₐ coordinateMap (coverElement i))

namespace RootBigCellPrincipalCover

/-- Every principal chart in a root-built cover is smooth. -/
theorem smooth_away
    {A : Type v} [CommRing A] [Algebra k A]
    {D : AE3NormalizedRootRecoveryData p s k n}
    {B : SGA3RepresentedBigCellData D}
    (C : RootBigCellPrincipalCover.{u, v, w} A D B) (i : C.Cover) :
    Algebra.Smooth k (Localization.Away (C.coverElement i)) := by
  letI : Algebra.Smooth k (representedBigCellDomain D B.Torus).Coord :=
    representedBigCellDomain_isSmooth D B C.torus_smooth
  letI : Algebra (representedBigCellDomain D B.Torus).Coord
      (Localization.Away (C.coordinateMap (C.coverElement i))) := inferInstance
  letI : IsScalarTower k (representedBigCellDomain D B.Torus).Coord
      (Localization.Away (C.coordinateMap (C.coverElement i))) := inferInstance
  letI : Algebra.Smooth (representedBigCellDomain D B.Torus).Coord
      (Localization.Away (C.coordinateMap (C.coverElement i))) :=
    Algebra.Smooth.of_isLocalization_Away
      (C.coordinateMap (C.coverElement i))
  letI : Algebra.Smooth k
      (Localization.Away (C.coordinateMap (C.coverElement i))) :=
    Algebra.Smooth.comp k (representedBigCellDomain D B.Torus).Coord _
  let e : Localization.Away (C.coverElement i) ≃ₐ[k]
      Localization.Away (C.coordinateMap (C.coverElement i)) :=
    AlgEquiv.ofBijective
      (Localization.awayMapₐ C.coordinateMap (C.coverElement i))
      (C.localizedBigCell_bijective i)
  exact Algebra.Smooth.of_equiv e.symm

/-- A root-built principal chart family gives the generic concrete smooth
cover used by the locality theorem. -/
noncomputable def toPrincipalSmoothCover
    {A : Type v} [CommRing A] [Algebra k A]
    {D : AE3NormalizedRootRecoveryData p s k n}
    {B : SGA3RepresentedBigCellData D}
    (C : RootBigCellPrincipalCover.{u, v, w} A D B) :
    PrincipalSmoothCover k A where
  Index := C.Cover
  element := C.coverElement
  span_range_eq_top := C.cover_span_eq_top
  smooth_away := C.smooth_away

/-- If every element of a principal cover maps to zero under an algebra map,
then the target ring is forced to be the zero ring.  Thus a nonzero overlap
cannot receive a unit-ideal component cover whose every principal element
vanishes after restriction. -/
theorem codomain_subsingleton_of_coverElement_maps_zero
    {A : Type v} [CommRing A] [Algebra k A]
    {T : Type*} [CommRing T]
    {D : AE3NormalizedRootRecoveryData p s k n}
    {B : SGA3RepresentedBigCellData D}
    (C : RootBigCellPrincipalCover.{u, v, w} A D B)
    (f : A →+* T)
    (hzero : ∀ i : C.Cover, f (C.coverElement i) = 0) :
    Subsingleton T := by
  have hle :
      Ideal.span (Set.range C.coverElement) ≤ RingHom.ker f := by
    refine Ideal.span_le.mpr ?_
    rintro x ⟨i, rfl⟩
    exact hzero i
  have htop : (⊤ : Ideal A) ≤ RingHom.ker f := by
    rw [← C.cover_span_eq_top]
    exact hle
  have h1 : (1 : T) = 0 := by
    have hf1 : f (1 : A) = 0 := htop trivial
    simpa using! hf1
  exact subsingleton_of_zero_eq_one h1.symm

/-- A root-built principal cover proves actual smoothness of a finitely
presented affine algebra. -/
theorem smooth
    {A : Type v} [CommRing A] [Algebra k A]
    [Algebra.FinitePresentation k A]
    {D : AE3NormalizedRootRecoveryData p s k n}
    {B : SGA3RepresentedBigCellData D}
    (C : RootBigCellPrincipalCover.{u, v, w} A D B) : Algebra.Smooth k A :=
  C.toPrincipalSmoothCover.smooth

end RootBigCellPrincipalCover

/-! ## The source-facing `H₀'` certificate -/

variable (O : Type u) [CommRing O] (pi : O)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]

/-- **Concrete root/big-cell certificate for the actual `H₀'`.**

The localized maps are the canonical maps induced by the factored big-cell
coordinate homomorphism.  Bijectivity therefore says that the corresponding
principal chart of `H₀'` is represented by the actual root-built big-cell
chart; it is not a stored smoothness conclusion. -/
structure Certificate
    (G : PiLocalizedAE3Group.FreeSourceData O pi R₀ M₀) where
  primeBound : ℕ
  rootBound : ℕ
  rootData : AE3NormalizedRootRecoveryData primeBound rootBound
    (R0PiLocalization O pi R₀) G.Index
  bigCell : SGA3RepresentedBigCellData rootData
  subgroup_eq : bigCell.subgroup₁ = G.H0Prime
  root_factors : ∀ α a, a ∈ G.H0Prime.ideal.toIdeal →
    rootData.representedRootHom₁ α a = 0
  torus_factors : ∀ a ∈ G.H0Prime.ideal.toIdeal,
    bigCell.torusFactor₁ a = 0
  torus_smooth : bigCell.Torus.IsSmooth
  Cover : Type u
  coverElement : Cover → G.H0Prime.toAffineGroup.Coord
  cover_span_eq_top : Ideal.span (Set.range coverElement) = ⊤
  localizedBigCell_bijective : ∀ i, Function.Bijective
    (Localization.awayMapₐ
      (factoredBigCellMap rootData bigCell G.H0Prime
        (rootTorusRootMap_annihilates rootData G.H0Prime
          bigCell.torusFactor₁ root_factors torus_factors))
      (coverElement i))

namespace Certificate

variable {O R₀ M₀}
variable {pi : O}
variable {G : PiLocalizedAE3Group.FreeSourceData O pi R₀ M₀}

/-- The actual root-built big-cell coordinate map into `H₀'`. -/
noncomputable def bigCellMap (C : Certificate O pi R₀ M₀ G) :
    G.H0Prime.toAffineGroup.Coord →ₐ[R0PiLocalization O pi R₀]
      (representedBigCellDomain C.rootData C.bigCell.Torus).Coord :=
  factoredBigCellMap C.rootData C.bigCell G.H0Prime
    (rootTorusRootMap_annihilates C.rootData G.H0Prime
      C.bigCell.torusFactor₁ C.root_factors C.torus_factors)

/-- The first represented root morphism, factored as an actual scheme map
into the quotient affine group `H₀'`. -/
noncomputable def rootMapIntoH0Prime
    (C : Certificate O pi R₀ M₀ G) (α : C.rootData.Root) :
    AffineGroupHopf.SchemeHom (AdditiveGroupCoordinate.affineGroup
      (R0PiLocalization O pi R₀)) G.H0Prime.toAffineGroup :=
  Ideal.Quotient.liftₐ G.H0Prime.ideal.toIdeal
    (AlgHomClass.toAlgHom (C.rootData.representedRootHom₁ α))
    (C.root_factors α)

/-- The represented torus morphism, factored as an actual scheme map into
the quotient affine group `H₀'`. -/
noncomputable def torusMapIntoH0Prime
    (C : Certificate O pi R₀ M₀ G) :
    AffineGroupHopf.SchemeHom C.bigCell.Torus G.H0Prime.toAffineGroup :=
  Ideal.Quotient.liftₐ G.H0Prime.ideal.toIdeal
    (AlgHomClass.toAlgHom C.bigCell.torusFactor₁) C.torus_factors

/-- Factoring a root map through `H₀'` recovers the original represented
root morphism after the closed immersion `H₀' → GL`. -/
theorem rootMapIntoH0Prime_comp_inclusion
    (C : Certificate O pi R₀ M₀ G) (α : C.rootData.Root) :
    (C.rootMapIntoH0Prime α).comp
        (AlgHomClass.toAlgHom G.H0Prime.inclusion) =
      AlgHomClass.toAlgHom (C.rootData.representedRootHom₁ α) := by
  ext a
  rfl

/-- Factoring the torus map through `H₀'` recovers its original represented
map after the closed immersion. -/
theorem torusMapIntoH0Prime_comp_inclusion
    (C : Certificate O pi R₀ M₀ G) :
    C.torusMapIntoH0Prime.comp
        (AlgHomClass.toAlgHom G.H0Prime.inclusion) =
      AlgHomClass.toAlgHom C.bigCell.torusFactor₁ := by
  ext a
  rfl

/-- The `H₀'` certificate as a root-built principal cover of its actual
coordinate quotient. -/
noncomputable def toRootBigCellPrincipalCover
    (C : Certificate O pi R₀ M₀ G) :
    RootBigCellPrincipalCover G.H0Prime.toAffineGroup.Coord
      C.rootData C.bigCell where
  coordinateMap := C.bigCellMap
  torus_smooth := C.torus_smooth
  Cover := C.Cover
  coverElement := C.coverElement
  cover_span_eq_top := C.cover_span_eq_top
  localizedBigCell_bijective := C.localizedBigCell_bijective

/-- Every represented normalized root subgroup is an actual closed subgroup
of `H₀'`, expressed by the reverse inclusion of defining ideals in the common
represented `GL`. -/
theorem H0Prime_ideal_le_rootSubgroup
    (C : Certificate O pi R₀ M₀ G) (α : C.rootData.Root) :
    G.H0Prime.ideal.toIdeal ≤
      (C.rootData.representedRootSubgroup₁ α).ideal.toIdeal := by
  intro a ha
  change C.rootData.representedRootHom₁ α a = 0
  exact C.root_factors α a ha

/-- The represented torus factor lands in `H₀'` in the concrete
coordinate-ideal sense. -/
theorem torusFactor_annihilates_H0PrimeIdeal
    (C : Certificate O pi R₀ M₀ G) :
    G.H0Prime.ideal.toIdeal ≤
      RingHom.ker (AlgHomClass.toAlgHom C.bigCell.torusFactor₁).toRingHom := by
  intro a ha
  exact C.torus_factors a ha

/-- If the second represented construction has the same torus factor, the
SGA 3 dense-big-cell comparison identifies the actual `H₀'` closed subgroup
with that second represented subgroup. -/
theorem H0Prime_eq_subgroup₂
    (C : Certificate O pi R₀ M₀ G)
    (commonTorus : C.bigCell.torusFactor₁ = C.bigCell.torusFactor₂) :
    G.H0Prime = C.bigCell.subgroup₂ := by
  calc
    G.H0Prime = C.bigCell.subgroup₁ := C.subgroup_eq.symm
    _ = C.bigCell.subgroup₂ := C.bigCell.closedSubgroups_eq commonTorus

/-- Hopf-ideal form of the identification with the second represented
subgroup. -/
theorem H0PrimeIdeal_eq_subgroup₂Ideal
    (C : Certificate O pi R₀ M₀ G)
    (commonTorus : C.bigCell.torusFactor₁ = C.bigCell.torusFactor₂) :
    G.H0Prime.ideal = C.bigCell.subgroup₂.ideal := by
  rw [C.H0Prime_eq_subgroup₂ commonTorus]

/-- Every chart in the concrete translate cover is smooth. -/
theorem smooth_away (C : Certificate O pi R₀ M₀ G) (i : C.Cover) :
    Algebra.Smooth (R0PiLocalization O pi R₀)
      (Localization.Away (C.coverElement i)) :=
  C.toRootBigCellPrincipalCover.smooth_away i

/-- The principal-localization data extracted from the actual root-built big
cell. -/
noncomputable def principalSmoothCover
    (C : Certificate O pi R₀ M₀ G) :
    PrincipalSmoothCover (R0PiLocalization O pi R₀)
      G.H0Prime.toAffineGroup.Coord where
  Index := C.Cover
  element := C.coverElement
  span_range_eq_top := C.cover_span_eq_top
  smooth_away := C.smooth_away

/-- **The root/big-cell certificate proves actual smoothness of `H₀'`.** -/
theorem H0PrimeSmooth [IsNoetherianRing (R0PiLocalization O pi R₀)]
    (C : Certificate O pi R₀ M₀ G) :
    AE3RepresentedPiClosure.H0PrimeSmooth O pi R₀ M₀ G := by
  letI : Algebra.FinitePresentation (R0PiLocalization O pi R₀)
      G.H0Prime.toAffineGroup.Coord :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact C.principalSmoothCover.smooth

/-- **Consequently the certificate supplies the exact flatness proposition
used by the represented π-closure path.** -/
theorem H0PrimeFlat [IsNoetherianRing (R0PiLocalization O pi R₀)]
    (C : Certificate O pi R₀ M₀ G) :
    AE3RepresentedPiClosure.H0PrimeFlat O pi R₀ M₀ G :=
  AE3RepresentedPiClosure.H0PrimeFlat_of_groupSmooth O pi R₀ M₀ G
    C.H0PrimeSmooth

end Certificate

/-! ## Closing the represented contraction flatness/coideal loop -/

/-- The actual root-built big-cell map on a contracted quotient, derived from
a compatible localized companion.  Thus the integral chart map is not an
extra factorization field: extension--contraction and injectivity of the
target localization construct it. -/
noncomputable def contractedRootBuiltBigCellMap
    (P : PiGenericFibreSubgroupData.{u, v})
    {n : Type u} [Fintype n] [DecidableEq n]
    {p s : ℕ} {D : AE3NormalizedRootRecoveryData p s P.R n}
    {B : SGA3RepresentedBigCellData D}
    (Bπ : Type w) [CommRing Bπ]
    (ambientToGL : P.ambient.Coord →ₐ[P.R]
      (GeneralLinearCoordinate.affineGroup n P.R).Coord)
    (genericMap : P.piGenericGroup.Coord →+* Bπ)
    (localize : (representedBigCellDomain D B.Torus).Coord →+* Bπ)
    (hlocalize : Function.Injective localize)
    (hcompat : localize.comp
        ((rootBuiltBigCellMap D B).comp ambientToGL).toRingHom =
      genericMap.comp P.toPiGeneric.toRingHom)
    (hgeneric : P.genericIdeal.toIdeal ≤ RingHom.ker genericMap) :
    P.closureQuotient →ₐ[P.R]
      (representedBigCellDomain D B.Torus).Coord :=
  P.quotientAlgHomOfLocalized _ _
    ((rootBuiltBigCellMap D B).comp ambientToGL)
    genericMap localize hlocalize hcompat hgeneric

@[simp]
theorem contractedRootBuiltBigCellMap_mk
    (P : PiGenericFibreSubgroupData.{u, v})
    {n : Type u} [Fintype n] [DecidableEq n]
    {p s : ℕ} {D : AE3NormalizedRootRecoveryData p s P.R n}
    {B : SGA3RepresentedBigCellData D}
    (Bπ : Type w) [CommRing Bπ]
    (ambientToGL : P.ambient.Coord →ₐ[P.R]
      (GeneralLinearCoordinate.affineGroup n P.R).Coord)
    (genericMap : P.piGenericGroup.Coord →+* Bπ)
    (localize : (representedBigCellDomain D B.Torus).Coord →+* Bπ)
    (hlocalize : Function.Injective localize)
    (hcompat : localize.comp
        ((rootBuiltBigCellMap D B).comp ambientToGL).toRingHom =
      genericMap.comp P.toPiGeneric.toRingHom)
    (hgeneric : P.genericIdeal.toIdeal ≤ RingHom.ker genericMap)
    (a : P.ambient.Coord) :
    contractedRootBuiltBigCellMap P Bπ ambientToGL genericMap localize
        hlocalize hcompat hgeneric (Ideal.Quotient.mk P.contractedIdeal a) =
      rootBuiltBigCellMap D B (ambientToGL a) :=
  rfl

/-- A root-built principal cover of the actual contracted quotient proves
smoothness and flatness before that quotient has been equipped with any Hopf
structure.  Together with generic quotient flatness, it constructs the
coideal-descent package. -/
noncomputable def flatClosureDataOfRootBigCellCover
    (P : PiGenericFibreSubgroupData.{u, v}) [IsNoetherianRing P.R]
    {n : Type u} [Fintype n] [DecidableEq n]
    {p s : ℕ} {D : AE3NormalizedRootRecoveryData p s P.R n}
    {B : SGA3RepresentedBigCellData D}
    (C : RootBigCellPrincipalCover P.closureQuotient D B)
    (hgeneric : Module.Flat P.piBase
      (P.piGenericGroup.Coord ⧸ P.genericIdeal.toIdeal)) :
    PiFlatClosureGroupData P := by
  have hsmooth : Algebra.Smooth P.R P.closureQuotient := by
    letI : Algebra.FinitePresentation P.R P.closureQuotient :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact C.smooth
  exact P.flatClosureGroupDataOfFlat
    (PiContractedQuotientFlatness.flat_of_smooth P hsmooth) hgeneric

/-- Coideal descent for the contracted ideal, obtained from an actual
root-built principal cover and generic flatness. -/
noncomputable def hasHopfClosureOfRootBigCellCover
    (P : PiGenericFibreSubgroupData.{u, v}) [IsNoetherianRing P.R]
    {n : Type u} [Fintype n] [DecidableEq n]
    {p s : ℕ} {D : AE3NormalizedRootRecoveryData p s P.R n}
    {B : SGA3RepresentedBigCellData D}
    (C : RootBigCellPrincipalCover P.closureQuotient D B)
    (hgeneric : Module.Flat P.piBase
      (P.piGenericGroup.Coord ⧸ P.genericIdeal.toIdeal)) :
    PiContractedClosureData P :=
  (flatClosureDataOfRootBigCellCover P C hgeneric).toPiContractedClosureData

section GlobalClosure

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (pi : O) (hpi : Irreducible pi)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O pi R₀ M₀)
variable [IsNoetherianRing (R0PiLocalization O pi R₀)]

/-- The source and contracted root-built covers together construct the global
Hopf contraction.  No already constructed closed subgroup is an input for the
contracted quotient. -/
noncomputable def representedGlobalHasHopfClosure
    (source : Certificate O pi R₀ M₀ G)
    {p s : ℕ}
    {D : AE3NormalizedRootRecoveryData p s R G.Index}
    {B : SGA3RepresentedBigCellData D}
    (contracted : RootBigCellPrincipalCover
      (AE3RepresentedPiClosure.closureInput O pi hpi R₀ R M₀ G).closureQuotient
      D B) :
    AE3RepresentedPiClosure.HasHopfClosure O pi hpi R₀ R M₀ G :=
  AE3RepresentedPiClosure.hasHopfClosureOfH0PrimeFlatOfSmooth
    O pi hpi R₀ R M₀ G source.H0PrimeFlat (by
      letI : Algebra.FinitePresentation R
          (AE3RepresentedPiClosure.closureInput O pi hpi R₀ R M₀ G).closureQuotient :=
        Algebra.FinitePresentation.of_finiteType.mp inferInstance
      exact contracted.smooth)

end GlobalClosure

section ComponentClosure

open QuotientBaseGeometry ComponentAE3Groups

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (pi : O) (hpi : Irreducible pi)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O pi R₀ M₀)
variable [IsNoetherianRing (R0PiLocalization O pi R₀)]
variable (Chart : Type u) (I : ComponentIdealFamily R Chart)

/-- The same source certificate and a root-built cover of the actual chart
contraction construct the chartwise Hopf-closure evidence. -/
noncomputable def representedComponentHasHopfClosure
    (source : Certificate O pi R₀ M₀ G) (i : Chart)
    {p s : ℕ}
    {D : AE3NormalizedRootRecoveryData p s (componentBase I.ideal i) G.Index}
    {B : SGA3RepresentedBigCellData D}
    (contracted : RootBigCellPrincipalCover
      (AE3RepresentedComponentPiClosure.closureInput
        O pi hpi R₀ R M₀ G Chart I i).closureQuotient D B) :
    AE3RepresentedComponentPiClosure.HasHopfClosure
      O pi hpi R₀ R M₀ G Chart I i :=
  AE3RepresentedComponentPiClosure.hasHopfClosureOfH0PrimeFlatOfSmooth
    O pi hpi R₀ R M₀ G Chart I source.H0PrimeFlat i (by
      letI : Algebra.FinitePresentation (componentBase I.ideal i)
          (AE3RepresentedComponentPiClosure.closureInput
            O pi hpi R₀ R M₀ G Chart I i).closureQuotient :=
        Algebra.FinitePresentation.of_finiteType.mp inferInstance
      exact contracted.smooth)

end ComponentClosure

end H0PrimeRootBigCell

end VasiuICM
