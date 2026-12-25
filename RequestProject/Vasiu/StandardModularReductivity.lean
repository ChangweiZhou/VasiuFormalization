import RequestProject.Vasiu.StandardModularZariskiClosure

set_option backward.isDefEq.respectTransparency false

namespace VasiuICM

open scoped TensorProduct

/-! ### A source-faithful rank-one certificate

This is an object-level certificate for the represented group in the exact
field-valued fibre.  Its maps are part of the data and its equations are the
actual coordinate and algebra-valued-point equations.  In particular, this
certificate is not the legacy `AffineGroupHopf.IsReductive` predicate and it
does not silently turn flatness or pointwise factorization into reductivity.
-/
namespace SourceFaithfulSplitRankOne

variable {K : Type} [Field K]

noncomputable def additivePoint {G : AffineGroupHopf K}
    (root : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K) G)
    {A : Type} [CommRing A] [Algebra K A] (x : A) : G.Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) root
    (StandardGL2RankOne.additivePoint K x)

noncomputable def multiplicativePoint {G : AffineGroupHopf K}
    (coroot : AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K) G)
    {A : Type} [CommRing A] [Algebra K A] (t : Aˣ) : G.Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) coroot
    (StandardGL2RankOne.multiplicativePoint K t)

structure Data (G : AffineGroupHopf K) where
  flat : Module.Flat K G.Coord
  torusEmb : AffineGroupHopf.Hom (splitTorus K 2) G
  torusEmb_surjective :
    Function.Surjective (torusEmb : G.Coord → (splitTorus K 2).Coord)
  upperRoot : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K) G
  lowerRoot : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K) G
  upperRoot_surjective :
    Function.Surjective (upperRoot : G.Coord → Polynomial K)
  lowerRoot_surjective :
    Function.Surjective (lowerRoot : G.Coord → Polynomial K)
  upperRoot_weight :
    AffineGroupHopf.torusConjugationMap torusEmb upperRoot =
      AffineGroupHopf.rootWeightMap GL2SplitReductive.upperWeight upperRoot
  lowerRoot_weight :
    AffineGroupHopf.torusConjugationMap torusEmb lowerRoot =
      AffineGroupHopf.rootWeightMap GL2SplitReductive.lowerWeight lowerRoot
  generated : ∀ H : G.ClosedSubgroup,
    (∀ a ∈ H.ideal.toIdeal, torusEmb a = 0) →
    (∀ a ∈ H.ideal.toIdeal, upperRoot a = 0) →
    (∀ a ∈ H.ideal.toIdeal, lowerRoot a = 0) →
    H.ideal.toIdeal = ⊥
  coroot : AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K) G
  coroot_conjugates_upper :
    ∀ {A : Type} [CommRing A] [Algebra K A] (t : Aˣ) (x : A),
      multiplicativePoint coroot t * additivePoint upperRoot x *
          multiplicativePoint coroot (t⁻¹) =
        additivePoint upperRoot ((t : A) ^ 2 * x)
  coroot_conjugates_lower :
    ∀ {A : Type} [CommRing A] [Algebra K A] (t : Aˣ) (x : A),
      multiplicativePoint coroot t * additivePoint lowerRoot x *
          multiplicativePoint coroot (t⁻¹) =
        additivePoint lowerRoot (((t⁻¹ : Aˣ) : A) ^ 2 * x)
  opposite_root_gauss :
    ∀ {A : Type} [CommRing A] [Algebra K A] (u v : A)
      (huv : IsUnit (1 + u * v)),
      additivePoint upperRoot u * additivePoint lowerRoot v =
        additivePoint lowerRoot (v * ((huv.unit⁻¹ : Aˣ) : A)) *
          multiplicativePoint coroot huv.unit *
          additivePoint upperRoot (u * ((huv.unit⁻¹ : Aˣ) : A))
  weyl_coroot_relation :
    ∀ {A : Type} [CommRing A] [Algebra K A] (t : Aˣ),
      additivePoint upperRoot (t : A) *
          additivePoint lowerRoot (-((t⁻¹ : Aˣ) : A)) *
          additivePoint upperRoot (t : A) =
        multiplicativePoint coroot t *
          (additivePoint upperRoot (1 : A) *
            additivePoint lowerRoot (-1 : A) * additivePoint upperRoot (1 : A))

end SourceFaithfulSplitRankOne

/-! A complete rank-one criterion package for a represented group.

The criterion is stated at the level of the represented Hopf object and its
actual algebra-valued points.  In addition to closed torus and root maps and
the Chevalley rank-one identities, it requires the principal big-cell
restriction to be injective and requires factorization over every commutative
algebra.  It is strictly stronger than weighted root generation.  This
package records the hypotheses of the source-faithful rank-one route; it is
not a renamed reductivity predicate and does not claim the missing SGA 3
implication by construction.
-/
namespace SourceFaithfulSplitRankOne

variable {K : Type} [Field K]

structure Criterion (G : AffineGroupHopf K) where
  flat : Module.Flat K G.Coord
  torus : AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K) G
  torus_surjective :
    Function.Surjective (torus : G.Coord → LaurentPolynomial K)
  upperRoot : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K) G
  lowerRoot : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K) G
  upperRoot_surjective :
    Function.Surjective (upperRoot : G.Coord → Polynomial K)
  lowerRoot_surjective :
    Function.Surjective (lowerRoot : G.Coord → Polynomial K)
  torus_conjugates_upper :
    ∀ {A : Type} [CommRing A] [Algebra K A] (t : Aˣ) (x : A),
      multiplicativePoint torus t * additivePoint upperRoot x *
          multiplicativePoint torus (t⁻¹) =
        additivePoint upperRoot ((t : A) ^ 2 * x)
  torus_conjugates_lower :
    ∀ {A : Type} [CommRing A] [Algebra K A] (t : Aˣ) (x : A),
      multiplicativePoint torus t * additivePoint lowerRoot x *
          multiplicativePoint torus (t⁻¹) =
        additivePoint lowerRoot (((t⁻¹ : Aˣ) : A) ^ 2 * x)
  opposite_root_gauss :
    ∀ {A : Type} [CommRing A] [Algebra K A] (u v : A)
      (huv : IsUnit (1 + u * v)),
      additivePoint upperRoot u * additivePoint lowerRoot v =
        additivePoint lowerRoot (v * ((huv.unit⁻¹ : Aˣ) : A)) *
          multiplicativePoint torus huv.unit *
          additivePoint upperRoot (u * ((huv.unit⁻¹ : Aˣ) : A))
  weyl_torus_relation :
    ∀ {A : Type} [CommRing A] [Algebra K A] (t : Aˣ),
      additivePoint upperRoot (t : A) *
          additivePoint lowerRoot (-((t⁻¹ : Aˣ) : A)) *
          additivePoint upperRoot (t : A) =
        multiplicativePoint torus t *
          (additivePoint upperRoot (1 : A) *
            additivePoint lowerRoot (-1 : A) *
            additivePoint upperRoot (1 : A))
  principalCoordinate : G.Coord
  principalCoordinate_mem_nonZeroDivisors :
    principalCoordinate ∈ nonZeroDivisors G.Coord
  bigCell_localization_algebraMap_injective :
    Function.Injective
      (algebraMap G.Coord (Localization.Away principalCoordinate))
  bigCell_factorization :
    ∀ {A : Type} [CommRing A] [Algebra K A] (g : G.Points A),
      IsUnit (g principalCoordinate) →
      ∃ (l u : A) (t : Aˣ),
        g = additivePoint lowerRoot l * multiplicativePoint torus t *
          additivePoint upperRoot u

/-- A complete split root-datum realization of type `A1` inside a represented
group over a field.  The ambient rank-two torus and opposite roots generate
the group, while the named determinant-one subgroup carries the rank-one
Chevalley relations and its principal cell is represented by the expected
Laurent-polynomial coordinate algebra.

Unlike `AffineGroupHopf.SplitReductiveDatum`, this includes the rank-one
relations and the actual open-cell coordinate theorem that rule out the
solvable weighted-root counterexample. -/
structure CompleteA1Datum (G : AffineGroupHopf K) where
  ambient : Data G
  derived : G.ClosedSubgroup
  rankOne : Criterion derived.toAffineGroup
  upper_compat :
    AffineGroupHopf.Hom.comp derived.inclusion rankOne.upperRoot = ambient.upperRoot
  lower_compat :
    AffineGroupHopf.Hom.comp derived.inclusion rankOne.lowerRoot = ambient.lowerRoot
  coroot_compat :
    AffineGroupHopf.Hom.comp derived.inclusion rankOne.torus = ambient.coroot
  principalCellCoordinates :
    Localization.Away rankOne.principalCoordinate ≃ₐ[K]
      MvPolynomial (Fin 2) (LaurentPolynomial K)

/-- A represented affine group scheme has the complete split type-`A1`
presentation used by the modular development when it is smooth, has connected
geometric fibres, and every field-valued fibre carries the explicit datum
above.

This is deliberately not named a reductivity predicate.  The construction is
substantially stronger than the legacy weighted-root condition, but the
project has not yet connected it to an independently established definition
or theorem for reductive group schemes. -/
def HasCompleteSplitA1Presentation
    {R : Type} [CommRing R] (G : AffineGroupHopf R) : Prop :=
  G.IsSmooth ∧ G.HasConnectedFibres ∧
    ∀ (K : Type) [Field K] [Algebra R K],
      Nonempty (CompleteA1Datum (G.baseChange K))

end SourceFaithfulSplitRankOne

open SourceFaithfulSplitRankOne

/-! ### The certificate at the exact represented modular closure fibre -/

namespace StandardModularReductivity

open StandardModularZariskiClosure
open SourceFaithfulSplitRankOne

/-! ### Identification with the actual modular lattice embedding

The represented generic-fibre map is converted to ordinary `GL₂` points by
the actual base-change point equivalence, and then to standard symplectic
similitudes.  This records that the represented closure and the good-lattice
context use the same embedding; it supplies no reductivity conclusion.
-/

noncomputable def representedGenericEmbedding (p : ℕ) (hp : p.Prime) :
    ModularCurveShimura.rationalGroup.Points ℚ →*
      similitudeGroup (standardSymplecticOn ℚ) :=
  (StandardModularZariskiClosure.pointsToSimilitudes ℚ ℚ).comp
    ((GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv
      (Fin 2) (IntLocalizedAt p hp) ℚ ℚ).toMonoidHom.comp
      (AffineGroupHopf.Hom.pointsMap
        (StandardModularZariskiClosure.genericEmbedding p hp)))

theorem representedGenericEmbedding_eq_context (p : ℕ) (hp : p.Prime) :
    representedGenericEmbedding p hp =
      (ModularCurveGoodLattice.context p hp).embedding.f := by
  ext g x i
  have hmatrix :
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) (IntLocalizedAt p hp))
        ((AffineGroupHopf.pointsBaseChangeEquiv
          (StandardModularZariskiClosure.integralSimilitudeGroup p hp)
          ℚ ℚ)
          ((StandardModularZariskiClosure.genericEmbedding p hp).pointsMap g)) =
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv
          (Fin 2) ℚ) g := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change
      ((StandardModularZariskiClosure.genericEmbedding p hp).pointsMap g)
          ((StandardModularZariskiClosure.integralSimilitudeGroup p hp).toBaseChange ℚ
            (GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) i j)) =
        g (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)
    rw [AffineGroupHopf.Hom.pointsMap_apply]
    rw [show (StandardModularZariskiClosure.integralSimilitudeGroup p hp).toBaseChange ℚ
        (GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) i j) =
        (1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
          GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) i j by rfl]
    change
      g ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p hp) ℚ)
        ((1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
          GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) i j)) = _
    rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
      GeneralLinearCoordinate.coordinateMap_entry]
    simp
  have hpoint :
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) ℚ).symm
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv
          (Fin 2) (IntLocalizedAt p hp))
          ((AffineGroupHopf.pointsBaseChangeEquiv
            (StandardModularZariskiClosure.integralSimilitudeGroup p hp)
            ℚ ℚ)
            ((StandardModularZariskiClosure.genericEmbedding p hp).pointsMap g))) = g := by
    apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℚ).injective
    simpa using! hmatrix
  simp only [representedGenericEmbedding, MonoidHom.coe_comp, Function.comp_apply,
    StandardModularZariskiClosure.pointsToSimilitudes,
    StandardModularZariskiClosure.pointsLinearEquiv,
    GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv,
    MulEquiv.trans_apply]
  simpa [StandardModularZariskiClosure.pointsLinearEquiv] using!
    congrArg
      (fun q : ModularCurveShimura.rationalGroup.Points ℚ =>
        (StandardModularZariskiClosure.pointsLinearEquiv ℚ ℚ q) x i) hpoint

variable (p : ℕ) (hp : p.Prime)
variable (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K]

noncomputable local instance : Algebra (input p hp).R K := by
  change Algebra (IntLocalizedAt p hp) K
  infer_instance

noncomputable def torus :
    AffineGroupHopf.Hom (splitTorus K 2)
      ((closureData p hp).closureGroup.baseChange K) :=
  AffineGroupHopf.Hom.comp (closureFibreEquiv p hp K).toBialgHom
    GL2SplitReductive.diagonalTorus

theorem torus_surjective :
    Function.Surjective (torus p hp K :
      ((closureData p hp).closureGroup.baseChange K).Coord →
        (splitTorus K 2).Coord) := by
  exact GL2SplitReductive.diagonalTorus_surjective.comp
    (closureFibreEquiv p hp K).surjective

theorem upper_surjective :
    Function.Surjective (closureFibreUpperRoot p hp K :
      ((closureData p hp).closureGroup.baseChange K).Coord → Polynomial K) := by
  exact GL2SplitReductive.upperRoot_surjective.comp
    (closureFibreEquiv p hp K).surjective

theorem lower_surjective :
    Function.Surjective (closureFibreLowerRoot p hp K :
      ((closureData p hp).closureGroup.baseChange K).Coord → Polynomial K) := by
  exact GL2SplitReductive.lowerRoot_surjective.comp
    (closureFibreEquiv p hp K).surjective

theorem standard_coroot_surjective :
    Function.Surjective (StandardGL2RankOne.coroot K :
      (GeneralLinearCoordinate.affineGroup (Fin 2) K).Coord →
        LaurentPolynomial K) := by
  intro q
  induction q using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨x, hx⟩ := hp
      obtain ⟨y, hy⟩ := hq
      exact ⟨x + y, by rw [map_add, hx, hy]⟩
  | C_mul_T n a =>
      by_cases hn : 0 ≤ n
      · let m : ℕ := n.toNat
        have hnm : (m : ℤ) = n := by
          simpa [m] using! Int.toNat_of_nonneg hn
        refine ⟨algebraMap K
            (GeneralLinearCoordinate.Coordinate (Fin 2) K) a *
            (GeneralLinearCoordinate.entry (Fin 2) K 0 0 :
              GeneralLinearCoordinate.Coordinate (Fin 2) K) ^ m, ?_⟩
        have hscalar : StandardGL2RankOne.coroot K
            (algebraMap K (GeneralLinearCoordinate.Coordinate (Fin 2) K) a) =
              LaurentPolynomial.C a := by
          simpa only [LaurentPolynomial.algebraMap_apply, RingHom.id_apply] using!
            AlgHomClass.commutes (StandardGL2RankOne.coroot K) a
        rw [map_mul, hscalar, map_pow, StandardGL2RankOne.coroot_entry,
          if_pos rfl, if_pos rfl, LaurentPolynomial.T_pow]
        have hmn : (m : ℤ) * 1 = n := by simpa using! hnm
        rw [hmn]
      · let m : ℕ := (-n).toNat
        have hnm : (m : ℤ) = -n := by
          have hneg : 0 ≤ -n := by omega
          simpa [m] using! Int.toNat_of_nonneg hneg
        refine ⟨algebraMap K
            (GeneralLinearCoordinate.Coordinate (Fin 2) K) a *
            (GeneralLinearCoordinate.entry (Fin 2) K 1 1 :
              GeneralLinearCoordinate.Coordinate (Fin 2) K) ^ m, ?_⟩
        have hscalar : StandardGL2RankOne.coroot K
            (algebraMap K (GeneralLinearCoordinate.Coordinate (Fin 2) K) a) =
              LaurentPolynomial.C a := by
          simpa only [LaurentPolynomial.algebraMap_apply, RingHom.id_apply] using!
            AlgHomClass.commutes (StandardGL2RankOne.coroot K) a
        rw [map_mul, hscalar, map_pow, StandardGL2RankOne.coroot_entry,
          if_pos rfl, if_neg (by decide), LaurentPolynomial.T_pow]
        have hmn : (m : ℤ) * (-1) = n := by rw [hnm]; ring
        rw [hmn]

theorem closureFibreUpperRootInSpecialLinear_surjective :
    Function.Surjective (closureFibreUpperRootInSpecialLinear p hp K :
      (closureFibreSpecialLinear p hp K).toAffineGroup.Coord → Polynomial K) := by
  intro x
  obtain ⟨c, hc⟩ := GL2SplitReductive.upperRoot_surjective x
  let a := (closureFibreEquiv p hp K).symm c
  refine ⟨(closureFibreSpecialLinear p hp K).inclusion a, ?_⟩
  have hcomp := congrArg (fun f => f a)
    (closureFibreSpecialLinear_inclusion_comp_upperRoot p hp K)
  calc
    _ = closureFibreUpperRoot p hp K a := by
      simpa [AffineGroupHopf.Hom.comp, BialgHom.comp, Function.comp_apply] using! hcomp
    _ = GL2SplitReductive.upperRoot c := by
      change GL2SplitReductive.upperRoot
        ((closureFibreEquiv p hp K) a) = GL2SplitReductive.upperRoot c
      dsimp [a]
      rw [BialgEquiv.apply_symm_apply]
    _ = x := hc

theorem closureFibreLowerRootInSpecialLinear_surjective :
    Function.Surjective (closureFibreLowerRootInSpecialLinear p hp K :
      (closureFibreSpecialLinear p hp K).toAffineGroup.Coord → Polynomial K) := by
  intro x
  obtain ⟨c, hc⟩ := GL2SplitReductive.lowerRoot_surjective x
  let a := (closureFibreEquiv p hp K).symm c
  refine ⟨(closureFibreSpecialLinear p hp K).inclusion a, ?_⟩
  have hcomp := congrArg (fun f => f a)
    (closureFibreSpecialLinear_inclusion_comp_lowerRoot p hp K)
  calc
    _ = closureFibreLowerRoot p hp K a := by
      simpa [AffineGroupHopf.Hom.comp, BialgHom.comp, Function.comp_apply] using! hcomp
    _ = GL2SplitReductive.lowerRoot c := by
      change GL2SplitReductive.lowerRoot
        ((closureFibreEquiv p hp K) a) = GL2SplitReductive.lowerRoot c
      dsimp [a]
      rw [BialgEquiv.apply_symm_apply]
    _ = x := hc

theorem closureFibreCorootInSpecialLinear_surjective :
    Function.Surjective (closureFibreCorootInSpecialLinear p hp K :
      (closureFibreSpecialLinear p hp K).toAffineGroup.Coord →
        LaurentPolynomial K) := by
  intro x
  obtain ⟨c, hc⟩ := standard_coroot_surjective K x
  let a := (closureFibreEquiv p hp K).symm c
  refine ⟨(closureFibreSpecialLinear p hp K).inclusion a, ?_⟩
  have hcomp := congrArg (fun f => f a)
    (closureFibreSpecialLinear_inclusion_comp_coroot p hp K)
  calc
    _ = closureFibreCoroot p hp K a := by
      simpa [AffineGroupHopf.Hom.comp, BialgHom.comp, Function.comp_apply] using! hcomp
    _ = StandardGL2RankOne.coroot K c := by
      change StandardGL2RankOne.coroot K
        ((closureFibreEquiv p hp K) a) = StandardGL2RankOne.coroot K c
      dsimp [a]
      rw [BialgEquiv.apply_symm_apply]
    _ = x := hc

theorem generated :
    ∀ H : ((closureData p hp).closureGroup.baseChange K).ClosedSubgroup,
      (∀ a ∈ H.ideal.toIdeal, torus p hp K a = 0) →
      (∀ a ∈ H.ideal.toIdeal, closureFibreUpperRoot p hp K a = 0) →
      (∀ a ∈ H.ideal.toIdeal, closureFibreLowerRoot p hp K a = 0) →
      H.ideal.toIdeal = ⊥ := by
  intro H hTorus hUpper hLower
  let e := closureFibreEquiv p hp K
  let Hstd := AffineGroupHopf.ClosedSubgroup.transport e H
  have hTorusStd : ∀ a ∈ Hstd.ideal.toIdeal,
      GL2SplitReductive.diagonalTorus a = 0 := by
    rw [AffineGroupHopf.ClosedSubgroup.transport_ideal]
    intro a ha
    have hle : Ideal.map (RingHomClass.toRingHom e.toAlgEquiv.toAlgHom) H.ideal.toIdeal ≤
        RingHom.ker (RingHomClass.toRingHom GL2SplitReductive.diagonalTorus) := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro a ha
      change torus p hp K a = 0
      exact hTorus a ha
    exact hle ha
  have hUpperStd : ∀ a ∈ Hstd.ideal.toIdeal,
      GL2SplitReductive.upperRoot a = 0 := by
    rw [AffineGroupHopf.ClosedSubgroup.transport_ideal]
    intro a ha
    have hle : Ideal.map (RingHomClass.toRingHom e.toAlgEquiv.toAlgHom) H.ideal.toIdeal ≤
        RingHom.ker (RingHomClass.toRingHom GL2SplitReductive.upperRoot) := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro a ha
      change closureFibreUpperRoot p hp K a = 0
      exact hUpper a ha
    exact hle ha
  have hLowerStd : ∀ a ∈ Hstd.ideal.toIdeal,
      GL2SplitReductive.lowerRoot a = 0 := by
    rw [AffineGroupHopf.ClosedSubgroup.transport_ideal]
    intro a ha
    have hle : Ideal.map (RingHomClass.toRingHom e.toAlgEquiv.toAlgHom) H.ideal.toIdeal ≤
        RingHom.ker (RingHomClass.toRingHom GL2SplitReductive.lowerRoot) := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro a ha
      change closureFibreLowerRoot p hp K a = 0
      exact hLower a ha
    exact hle ha
  have hstd := GL2SplitReductive.generated_by_diagonal_and_roots Hstd
    hTorusStd hUpperStd hLowerStd
  apply bot_unique
  intro a ha
  have ha' : e a ∈ Hstd.ideal.toIdeal := by
    rw [AffineGroupHopf.ClosedSubgroup.transport_ideal]
    exact Ideal.mem_map_of_mem _ ha
  have ha0 : e a = 0 := by
    have : e a ∈ (⊥ : Ideal ((GeneralLinearCoordinate.affineGroup (Fin 2) K).Coord)) :=
      hstd ▸ ha'
    exact (Ideal.mem_bot).mp this
  rw [Ideal.mem_bot]
  exact e.injective (by simpa using! ha0)

/-! This is a concrete certificate for the actual represented object.  The
remaining production step is to prove the independent SGA 3 reductivity
bridge required by the boundary, rather than treating the certificate itself
as that conclusion. -/
noncomputable def exactData :
    Data ((closureData p hp).closureGroup.baseChange K) where
  flat := by
    exact (closureStandardModel p hp).isFlat.baseChange K
  torusEmb := AffineGroupHopf.Hom.comp (closureFibreEquiv p hp K).toBialgHom
    GL2SplitReductive.diagonalTorus
  torusEmb_surjective := by
    exact GL2SplitReductive.diagonalTorus_surjective.comp
      (closureFibreEquiv p hp K).surjective
  upperRoot := AffineGroupHopf.Hom.comp (closureFibreEquiv p hp K).toBialgHom
    GL2SplitReductive.upperRoot
  lowerRoot := AffineGroupHopf.Hom.comp (closureFibreEquiv p hp K).toBialgHom
    GL2SplitReductive.lowerRoot
  upperRoot_surjective := by
    exact GL2SplitReductive.upperRoot_surjective.comp
      (closureFibreEquiv p hp K).surjective
  lowerRoot_surjective := by
    exact GL2SplitReductive.lowerRoot_surjective.comp
      (closureFibreEquiv p hp K).surjective
  upperRoot_weight := by
    rw [AffineGroupHopf.torusConjugationMap_comp,
      AffineGroupHopf.rootWeightMap_comp]
    exact congrArg
      (fun f : (GeneralLinearCoordinate.affineGroup (Fin 2) K).Coord →ₐ[K]
          (splitTorus K 2).Coord ⊗[K] Polynomial K =>
        f.comp ((closureFibreEquiv p hp K).toAlgEquiv.toAlgHom))
      (GL2SplitReductive.upperRoot_weight (R := K))
  lowerRoot_weight := by
    rw [AffineGroupHopf.torusConjugationMap_comp,
      AffineGroupHopf.rootWeightMap_comp]
    exact congrArg
      (fun f : (GeneralLinearCoordinate.affineGroup (Fin 2) K).Coord →ₐ[K]
          (splitTorus K 2).Coord ⊗[K] Polynomial K =>
        f.comp ((closureFibreEquiv p hp K).toAlgEquiv.toAlgHom))
      (GL2SplitReductive.lowerRoot_weight (R := K))
  generated := generated p hp K
  coroot := AffineGroupHopf.Hom.comp (closureFibreEquiv p hp K).toBialgHom
    (StandardGL2RankOne.coroot K)
  coroot_conjugates_upper := by
    intro A _ _ t x
    exact closureFibre_coroot_conjugates_upper_points p hp K t x
  coroot_conjugates_lower := by
    intro A _ _ t x
    exact closureFibre_coroot_conjugates_lower_points p hp K t x
  opposite_root_gauss := by
    intro A _ _ u v huv
    exact closureFibre_opposite_root_gauss_points p hp K u v huv
  weyl_coroot_relation := by
    intro A _ _ t
    exact closureFibre_weyl_coroot_relation_points p hp K t

/-! The complete rank-one criterion is now instantiated by the exact
determinant-one subgroup of the represented closure fibre.  Every map in this
object is transported from the represented standard `SL₂`; the localization
field is the already proved exact principal big-cell injection. -/
noncomputable def exactRankOneCriterion :
    SourceFaithfulSplitRankOne.Criterion
      (closureFibreSpecialLinear p hp K).toAffineGroup where
  flat := by infer_instance
  torus := closureFibreCorootInSpecialLinear p hp K
  torus_surjective := closureFibreCorootInSpecialLinear_surjective p hp K
  upperRoot := closureFibreUpperRootInSpecialLinear p hp K
  lowerRoot := closureFibreLowerRootInSpecialLinear p hp K
  upperRoot_surjective := closureFibreUpperRootInSpecialLinear_surjective p hp K
  lowerRoot_surjective := closureFibreLowerRootInSpecialLinear_surjective p hp K
  torus_conjugates_upper := by
    intro A _ _ t x
    exact closureFibreSpecialLinear_coroot_conjugates_upper p hp K t x
  torus_conjugates_lower := by
    intro A _ _ t x
    exact closureFibreSpecialLinear_coroot_conjugates_lower p hp K t x
  opposite_root_gauss := by
    intro A _ _ u v huv
    exact closureFibreSpecialLinear_opposite_root_gauss p hp K u v huv
  weyl_torus_relation := by
    intro A _ _ t
    exact closureFibreSpecialLinear_weyl_coroot_relation p hp K t
  principalCoordinate :=
    ClosureFibreBigCellCoordinate.closureFibreUpperLeft p hp K
  principalCoordinate_mem_nonZeroDivisors := by
    letI : IsDomain
        ((closureFibreSpecialLinear p hp K).toAffineGroup.Coord) :=
      ClosureFibreBigCellCoordinate.coord_isDomain p hp K
    exact mem_nonZeroDivisors_of_ne_zero
      (ClosureFibreBigCellCoordinate.upperLeft_ne_zero p hp K)
  bigCell_localization_algebraMap_injective :=
    ClosureFibreBigCellCoordinate.localization_algebraMap_injective p hp K
  bigCell_factorization := by
    intro A _ _ g ha
    have hcoord :
        g (ClosureFibreBigCellCoordinate.closureFibreUpperLeft p hp K) =
          closureFibreSpecialLinearMatrix p hp K g 0 0 := by
      rfl
    have ha' : IsUnit (closureFibreSpecialLinearMatrix p hp K g 0 0) := by
      rw [← hcoord]
      exact ha
    refine ⟨
      closureFibreSpecialLinearMatrix p hp K g 1 0 *
        ((ha'.unit⁻¹ : Aˣ) : A),
      closureFibreSpecialLinearMatrix p hp K g 0 1 *
        ((ha'.unit⁻¹ : Aˣ) : A),
      ha'.unit, ?_⟩
    simpa [additivePoint, multiplicativePoint] using!
      (closureFibreSpecialLinear_bigCell_factorization p hp K g ha')

/-- The complete split type-`A1` root datum on every exact modular closure
fibre.  The compatibility equations show that the rank-one maps on the
determinant kernel are the restrictions of the ambient roots and coroot. -/
noncomputable def exactCompleteA1Datum :
    SourceFaithfulSplitRankOne.CompleteA1Datum
      ((closureData p hp).closureGroup.baseChange K) where
  ambient := exactData p hp K
  derived := closureFibreSpecialLinear p hp K
  rankOne := exactRankOneCriterion p hp K
  upper_compat :=
    closureFibreSpecialLinear_inclusion_comp_upperRoot p hp K
  lower_compat :=
    closureFibreSpecialLinear_inclusion_comp_lowerRoot p hp K
  coroot_compat :=
    closureFibreSpecialLinear_inclusion_comp_coroot p hp K
  principalCellCoordinates :=
    ClosureFibreBigCellCoordinate.closureFibreBigCellAlgEquiv p hp K

/-- The actual represented modular closure is smooth, has connected geometric
fibres, and its exact base change to every field carries the complete split
type-`A1` presentation constructed above.  No reductivity conclusion is
claimed until this criterion is connected to a genuine reductive-group-scheme
theorem. -/
theorem exactClosure_hasCompleteSplitA1Presentation (p : ℕ) (hp : p.Prime) :
    HasCompleteSplitA1Presentation
      (StandardModularZariskiClosure.closureData p hp).closureGroup := by
  refine ⟨closureGroup_isSmooth p hp, closureGroup_hasConnectedFibres p hp, ?_⟩
  intro K _ _
  letI : Algebra (IntLocalizedAt p hp) K := by
    change Algebra (StandardModularZariskiClosure.input p hp).R K
    infer_instance
  exact ⟨exactCompleteA1Datum p hp K⟩

end StandardModularReductivity
end VasiuICM
