import RequestProject.Concrete.ReductiveGroupSchemeSGA3
import RequestProject.Concrete.SplitTorusBaseChange
import RequestProject.Vasiu.StandardModularTargetGeometricReductivity
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Split tori and `𝔾ₘ` are split reductive in the strong (SGA 3-oriented) sense

For every commutative ring `R : Type` and every `r : ℕ`, the split torus
`splitTorus R r = 𝔾ₘ^r` and the multiplicative group `𝔾ₘ` satisfy
`AffineGroupHopf.IsSplitReductiveSGA3`:

* the weighted root-generation data are `splitTorusDatum R r` and
  `multiplicativeGroupDatum R` (identity torus, no roots);
* smoothness: `R[T^{±1}]` is a localization of `R[T]`, and tensor products of
  smooth algebras are smooth;
* reductive geometric fibres: over an algebraically closed `K`, the fibre is
  identified (`splitTorusBaseChangeEquiv`, `multiplicativeGroupBaseChangeEquiv`)
  with `𝔾ₘ^r` over `K`, whose coordinate ring is an iterated Laurent polynomial
  ring, hence a domain, hence connected.  The character half of intrinsic
  linear unipotence already kills every point of a unipotent subgroup:
  points of `𝔾ₘ^r` are detected by characters
  (`splitTorus_points_eq_one_of_characters`), and a closed subgroup all of
  whose points are trivial is the trivial subgroup
  (`closedSubgroup_eq_trivial_of_points_eq_one`, universal point).  Neither
  smoothness, connectedness nor normality of the subgroup is needed;
* the root datum is the empty root datum, which is reduced.
-/

namespace VasiuICM
namespace SplitTorusSGA3

open scoped TensorProduct
open AffineGroupHopf
open StandardModularClosureGeometricReductivity

/-- A closed subgroup all of whose points are trivial is the trivial subgroup
(universal point argument). -/
theorem closedSubgroup_eq_trivial_of_points_eq_one
    {K : Type} [Field K] {G : AffineGroupHopf.{0, 0} K} (H : G.ClosedSubgroup)
    (h : ∀ (A : Type) [CommRing A] [Algebra K A], ∀ g ∈ H.points A, g = 1) :
    H = AffineGroupHopf.ClosedSubgroup.trivialSubgroup G := by
  let B := H.toAffineGroup.Coord
  let u : H.toAffineGroup.Points B :=
    AffineGroupHopf.Points.ofAlgHom (AlgHom.id K B)
  let q : G.Points B :=
    AffineGroupHopf.Hom.pointsMap (A := B) H.inclusion u
  have hqOne : q = 1 := h B q ⟨u, rfl⟩
  have hqApply (a : G.Coord) :
      H.ideal.mkAlgHom a =
        algebraMap K B (Coalgebra.counit (R := K) a) := by
    have h := congrArg (fun z : G.Points B => z a) hqOne
    simpa [q, u, AffineGroupHopf.Hom.pointsMap_apply,
      AffineGroupHopf.Points.one_apply] using! h
  have hIdeal : H.ideal.toIdeal =
      HopfIdeal.augmentationIdeal K G.Coord := by
    apply le_antisymm
    · intro a ha
      exact HopfIdeal.mem_augmentationIdeal.mpr
        (H.ideal.counit_zero a ha)
    · intro a ha
      have hzero : H.ideal.mkAlgHom a = 0 := by
        rw [hqApply a, HopfIdeal.mem_augmentationIdeal.mp ha, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  apply AffineGroupHopf.ClosedSubgroup.ext
  apply HopfIdeal.ext
  rw [trivialSubgroup_ideal_eq_augmentation]
  exact hIdeal

/-- Points of a split torus are detected by its characters. -/
theorem splitTorus_points_eq_one_of_characters (K : Type) [CommRing K] :
    ∀ (r : ℕ) (A : Type) [CommRing A] [Algebra K A] (g : (splitTorus K r).Points A),
      (∀ chi : AffineGroupHopf.Hom (splitTorus K r) (multiplicativeGroup K),
        AffineGroupHopf.Hom.pointsMap (A := A) chi g = 1) → g = 1
  | 0, A, _, _, g, _ => by
      apply AffineGroupHopf.Points.ext
      intro a
      rw [AffineGroupHopf.Points.one_apply]
      have h := (AffineGroupHopf.Points.toAlgHom g).commutes a
      exact h
  | r + 1, A, _, _, g, hg => by
      have h1 : AffineGroupHopf.Hom.pointsMap (A := A)
          (AffineGroupHopf.fst (multiplicativeGroup K) (splitTorus K r)) g = 1 :=
        hg _
      have h2 : AffineGroupHopf.Hom.pointsMap (A := A)
          (AffineGroupHopf.snd (multiplicativeGroup K) (splitTorus K r)) g = 1 :=
        splitTorus_points_eq_one_of_characters K r A _ fun chi => by
          rw [← AffineGroupHopf.Hom.pointsMap_comp]
          exact hg _
      apply AffineGroupHopf.Points.toAlgHom_injective
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext
        intro a
        have := congrArg (fun z => z a) h1
        simp only [AffineGroupHopf.Hom.pointsMap_apply, AffineGroupHopf.fst_apply,
          AffineGroupHopf.Points.one_apply] at this
        show g (a ⊗ₜ[K] (1 : (splitTorus K r).Coord)) = (1 : (splitTorus K (r + 1)).Points A) (a ⊗ₜ[K] (1 : (splitTorus K r).Coord))
        refine this.trans ?_
        erw [AffineGroupHopf.Points.one_apply]
        simp
      · apply AlgHom.ext
        intro b
        have := congrArg (fun z => z b) h2
        simp only [AffineGroupHopf.Hom.pointsMap_apply, AffineGroupHopf.snd_apply,
          AffineGroupHopf.Points.one_apply] at this
        show g ((1 : LaurentPolynomial K) ⊗ₜ[K] b) = (1 : (splitTorus K (r + 1)).Points A) ((1 : LaurentPolynomial K) ⊗ₜ[K] b)
        refine this.trans ?_
        show _ = algebraMap K A (Coalgebra.counit (R := K)
          ((1 : LaurentPolynomial K) ⊗ₜ[K] b))
        rw [TensorProduct.counit_tmul]
        simp
        rfl

/-- Split tori are smooth over every commutative ring. -/
theorem splitTorus_isSmooth (R : Type) [CommRing R] :
    ∀ r : ℕ, (splitTorus R r).IsSmooth
  | 0 => by
      change Algebra.Smooth R R
      infer_instance
  | r + 1 =>
      directProduct_isSmooth (multiplicativeGroup_isSmooth R) (splitTorus_isSmooth R r)

/-- The coordinate ring of a split torus over a field is an integral domain. -/
theorem splitTorus_coord_isDomain (K : Type) [Field K] :
    ∀ r : ℕ, IsDomain (splitTorus K r).Coord
  | 0 => by
      change IsDomain K
      infer_instance
  | r + 1 => by
      letI : IsDomain (splitTorus K r).Coord := splitTorus_coord_isDomain K r
      let e : (splitTorus K (r + 1)).Coord ≃+* LaurentPolynomial (splitTorus K r).Coord :=
        (Algebra.TensorProduct.comm K (LaurentPolynomial K)
            (splitTorus K r).Coord).toRingEquiv.trans
          (AddMonoidAlgebra.scalarTensorEquiv K (M := ℤ) (splitTorus K r).Coord).toRingEquiv
      exact e.isDomain_iff.mpr inferInstance

/-- **Split tori have reductive geometric fibres.** -/
theorem splitTorus_hasReductiveGeometricFibres (R : Type) [CommRing R] (r : ℕ) :
    HasReductiveGeometricFibres.{0, 0} (splitTorus R r) := by
  intro K _ _ _
  let G := (splitTorus R r).baseChange K
  let e : G.Coord ≃ₐc[K] (splitTorus K r).Coord := splitTorusBaseChangeEquiv R K r
  refine ⟨(splitTorus_isSmooth R r).baseChange K, ?_, ?_⟩
  · letI : IsDomain (splitTorus K r).Coord := splitTorus_coord_isDomain K r
    letI : IsDomain G.Coord :=
      e.toAlgEquiv.toRingEquiv.isDomain_iff.mpr inferInstance
    letI : IrreducibleSpace (PrimeSpectrum G.Coord) :=
      PrimeSpectrum.irreducibleSpace
    exact IrreducibleSpace.connectedSpace _
  · intro H _ _ _ hunipotent
    apply closedSubgroup_eq_trivial_of_points_eq_one H
    intro A _ _ g hg
    let theta : AffineGroupHopf.Hom G (splitTorus K r) := e.symm.toBialgHom
    have h1 : AffineGroupHopf.Hom.pointsMap (A := A) theta g = 1 :=
      splitTorus_points_eq_one_of_characters K r A _ fun chi => by
        rw [← AffineGroupHopf.Hom.pointsMap_comp]
        exact hunipotent.1 A g hg (AffineGroupHopf.Hom.comp chi theta)
    apply (pointsMulEquivOfCoordEquiv e A).injective
    rw [map_one]
    exact h1

/-- **`𝔾ₘ` has reductive geometric fibres.** -/
theorem multiplicativeGroup_hasReductiveGeometricFibres (R : Type) [CommRing R] :
    HasReductiveGeometricFibres.{0, 0} (multiplicativeGroup R) := by
  intro K _ _ _
  let G := (multiplicativeGroup R).baseChange K
  let e : G.Coord ≃ₐc[K] (multiplicativeGroup K).Coord :=
    multiplicativeGroupBaseChangeEquiv R K
  refine ⟨(multiplicativeGroup_isSmooth R).baseChange K, ?_, ?_⟩
  · letI : IsDomain (multiplicativeGroup K).Coord := by
      change IsDomain (LaurentPolynomial K)
      infer_instance
    letI : IsDomain G.Coord :=
      e.toAlgEquiv.toRingEquiv.isDomain_iff.mpr inferInstance
    letI : IrreducibleSpace (PrimeSpectrum G.Coord) :=
      PrimeSpectrum.irreducibleSpace
    exact IrreducibleSpace.connectedSpace _
  · intro H _ _ _ hunipotent
    apply closedSubgroup_eq_trivial_of_points_eq_one H
    intro A _ _ g hg
    let theta : AffineGroupHopf.Hom G (multiplicativeGroup K) := e.symm.toBialgHom
    have h1 : AffineGroupHopf.Hom.pointsMap (A := A) theta g = 1 :=
      hunipotent.1 A g hg theta
    apply (pointsMulEquivOfCoordEquiv e A).injective
    rw [map_one]
    exact h1

instance (R : Type) [CommRing R] :
    IsEmpty ↥(AffineGroupHopf.SplitReductiveDatum.roots (multiplicativeGroupDatum R)) := by
  change IsEmpty ↥(∅ : Finset (Fin 1 → ℤ))
  infer_instance

/-- **The strong split reductive datum of the split torus `𝔾ₘ^r`.** -/
noncomputable def splitTorusSGA3Datum (R : Type) [CommRing R] (r : ℕ) :
    SplitReductiveSGA3Datum.{0, 0} (splitTorus R r) where
  toSplitReductiveDatum := splitTorusDatum R r
  smooth := splitTorus_isSmooth R r
  reductiveGeometricFibres := splitTorus_hasReductiveGeometricFibres R r
  rootDatum := emptyRootDatum _ r
  rootDatum_pairing := rfl
  rootDatum_root := fun i => isEmptyElim i
  rootDatum_reduced := emptyRootDatum_isReduced _ r

/-- **Split tori are split reductive in the strong (SGA 3-oriented) sense.** -/
theorem splitTorus_isSplitReductiveSGA3 (R : Type) [CommRing R] (r : ℕ) :
    IsSplitReductiveSGA3.{0, 0} (splitTorus R r) :=
  ⟨splitTorusSGA3Datum R r⟩

/-- **The strong split reductive datum of `𝔾ₘ`.** -/
noncomputable def multiplicativeGroupSGA3Datum (R : Type) [CommRing R] :
    SplitReductiveSGA3Datum.{0, 0} (multiplicativeGroup R) where
  toSplitReductiveDatum := multiplicativeGroupDatum R
  smooth := multiplicativeGroup_isSmooth R
  reductiveGeometricFibres := multiplicativeGroup_hasReductiveGeometricFibres R
  rootDatum := emptyRootDatum _ 1
  rootDatum_pairing := rfl
  rootDatum_root := fun i => isEmptyElim i
  rootDatum_reduced := emptyRootDatum_isReduced _ 1

/-- **`𝔾ₘ` is split reductive in the strong (SGA 3-oriented) sense.** -/
theorem multiplicativeGroup_isSplitReductiveSGA3 (R : Type) [CommRing R] :
    IsSplitReductiveSGA3.{0, 0} (multiplicativeGroup R) :=
  ⟨multiplicativeGroupSGA3Datum R⟩

end SplitTorusSGA3
end VasiuICM
