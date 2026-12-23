import RequestProject.Vasiu.StandardModularClosureGeometricReductivity
import RequestProject.Vasiu.StandardModularToricTargetGeometry
import RequestProject.Concrete.GeometricReductiveFibres
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Geometric reductivity of the exact modular toric target

The modular target uses the represented integral group `GL₂ × Gₘ`.  In its
faithful block representation, a unipotent point has unipotent `GL₂`
component and trivial `Gₘ` component.  A normal subgroup with this property
projects to a normal unipotent subgroup of `GL₂`; the characteristic-free
commutator theorem therefore kills the first component, while unipotence kills
the second.

Applying this argument to the universal point of a smooth closed subgroup
proves that every smooth normal unipotent subgroup is the actual trivial
closed subgroup.  Together with the explicit smooth coordinate algebra and
the integral-domain proof for the product coordinate ring, this gives honest
reductive geometric fibres for the exact target model over `ℤ_(p)`.
-/

namespace VasiuICM

open scoped TensorProduct

namespace StandardModularTargetGeometricReductivity

open StandardModularGL2GeometricReductivity
open StandardModularClosureGeometricReductivity



noncomputable local instance integralGL2Hopf (p : ℕ) (hp : p.Prime) :
    HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp)) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) (IntLocalizedAt p hp)

/-- The represented field-valued target `GL₂ × Gₘ`. -/
noncomputable abbrev StandardTarget (K : Type) [CommRing K] :
    AffineGroupHopf K :=
  AffineGroupHopf.directProduct
    (StandardGL2 K) (AffineGroupHopf.multiplicativeGroup K)

/-- Points of the represented target are an actual pair consisting of an
invertible two-by-two matrix and a multiplicative-group point. -/
noncomputable def targetPointsEquiv
    (K : Type) [CommRing K]
    (A : Type) [CommRing A] [Algebra K A] :
    (StandardTarget K).Points A ≃*
      GL2Point A × (AffineGroupHopf.multiplicativeGroup K).Points A :=
  AffineGroupHopf.pointsDirectProductEquiv.trans
    (MulEquiv.prodCongr
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) K)
      (MulEquiv.refl _))

/-- Unipotence in the faithful block representation of a group identified
with `GL₂ × Gₘ`.  The first block is matrix-unipotent and the
one-dimensional block is the identity, on every test algebra. -/
def IsNaturallyUnipotentVia
    {K : Type} [Field K] {G : AffineGroupHopf K}
    (e : G.Coord ≃ₐc[K] (StandardTarget K).Coord)
    (H : G.ClosedSubgroup) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra K A],
    ∀ g ∈ H.points A,
      let z := targetPointsEquiv K A
        (pointsMulEquivOfCoordEquiv e A g)
      MatrixIsUnipotent z.1 ∧ z.2 = 1

/-- A smooth functorially normal unipotent closed subgroup of any represented
group actually identified with `GL₂ × Gₘ` is the trivial subgroup. -/
theorem smooth_normal_unipotent_closedSubgroup_eq_trivial_via
    {K : Type} [Field K] {G : AffineGroupHopf K}
    (e : G.Coord ≃ₐc[K] (StandardTarget K).Coord)
    (H : G.ClosedSubgroup)
    (hsmooth : H.toAffineGroup.IsSmooth)
    (hnormal : IsFunctoriallyNormal H)
    (hunipotent : IsNaturallyUnipotentVia e H) :
    H = AffineGroupHopf.ClosedSubgroup.trivialSubgroup G := by
  let B := H.toAffineGroup.Coord
  letI : Algebra.Smooth K B := hsmooth
  letI : IsReduced B := SmoothReduced.isReduced_of_smooth K B
  let M : G.Points B ≃*
      GL2Point B × (AffineGroupHopf.multiplicativeGroup K).Points B :=
    (pointsMulEquivOfCoordEquiv e B).trans (targetPointsEquiv K B)
  let pr :
      (GL2Point B × (AffineGroupHopf.multiplicativeGroup K).Points B) →*
        GL2Point B := MonoidHom.fst _ _
  let f : G.Points B →* GL2Point B := pr.comp M.toMonoidHom
  let S : Subgroup (GL2Point B) := (H.points B).map f
  have hf : Function.Surjective f := by
    intro g
    refine ⟨M.symm (g, 1), ?_⟩
    simp [f, pr]
  have hSNormal : S.Normal :=
    Subgroup.Normal.map (hnormal B) f hf
  have hSUnipotent :
      ∀ g : GL2Point B, g ∈ S → MatrixIsUnipotent g := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := hg
    exact (hunipotent B q hq).1
  have hS : S = ⊥ :=
    subgroup_eq_bot_of_normal_matrixIsUnipotent S hSNormal hSUnipotent

  let u : H.toAffineGroup.Points B :=
    AffineGroupHopf.Points.ofAlgHom (AlgHom.id K B)
  let q : G.Points B :=
    AffineGroupHopf.Hom.pointsMap (A := B) H.inclusion u
  have hqMem : q ∈ H.points B := ⟨u, rfl⟩
  have hfirstMem : (M q).1 ∈ S := ⟨q, hqMem, rfl⟩
  have hfirst : (M q).1 = 1 := by
    have : (M q).1 ∈ (⊥ : Subgroup (GL2Point B)) := hS ▸ hfirstMem
    simpa using! this
  have hsecond : (M q).2 = 1 := (hunipotent B q hqMem).2
  have hMqOne : M q = 1 := by
    apply Prod.ext
    · exact hfirst
    · exact hsecond
  have hqOne : q = 1 := by
    apply M.injective
    simpa using! hMqOne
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

/-- The product coordinate ring `K[GL₂] ⊗ K[Gₘ]` is an integral
domain.  It is a Laurent-polynomial ring over the determinant-localized
polynomial domain `K[GL₂]`. -/
theorem standardTarget_coord_isDomain (K : Type) [Field K] :
    IsDomain (StandardTarget K).Coord := by
  let A := (StandardGL2 K).Coord
  letI : IsDomain A := by
    change IsDomain (Localization.Away
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
    exact IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Submonoid.powers
        (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
      (S := Localization.Away
        (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
      (powers_le_nonZeroDivisors_of_noZeroDivisors
        GL2SplitReductive.universalDeterminant_ne_zero)
  let e : (StandardTarget K).Coord ≃+* LaurentPolynomial A :=
    (AddMonoidAlgebra.scalarTensorEquiv K A).toRingEquiv
  exact e.isDomain_iff.mpr inferInstance

/-- The represented product is connected over every field. -/
theorem standardTarget_isConnected (K : Type) [Field K] :
    (StandardTarget K).IsConnected := by
  letI : IsDomain (StandardTarget K).Coord :=
    standardTarget_coord_isDomain K
  letI : IrreducibleSpace (PrimeSpectrum (StandardTarget K).Coord) :=
    PrimeSpectrum.irreducibleSpace
  exact IrreducibleSpace.connectedSpace _

/-- Every field-valued fibre of the exact integral target model is identified
with the represented product `GL₂ × Gₘ` over that field. -/
noncomputable def targetFibreEquiv
    (p : ℕ) (hp : p.Prime) (K : Type) [Field K]
    [Algebra (IntLocalizedAt p hp) K] :
    (((FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
      p hp).model.baseChange K).Coord) ≃ₐc[K]
      (StandardTarget K).Coord :=
  (tensorBaseChangeBialgEquiv (IntLocalizedAt p hp) K
    (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp))
    (LaurentPolynomial (IntLocalizedAt p hp))).trans
    (tensorBialgEquivCongr
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p hp) K)
      (multiplicativeGroupBaseChangeEquiv (IntLocalizedAt p hp) K))

/-- Honest reductive geometric fibres for the exact represented integral
target. -/
noncomputable def ExactTargetHasReductiveGeometricFibres
    (p : ℕ) (hp : p.Prime) : Prop :=
  ∀ (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] [IsAlgClosed K],
    let G := (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
      p hp).model.baseChange K
    G.IsSmooth ∧ G.IsConnected ∧
      ∀ H : G.ClosedSubgroup,
        H.toAffineGroup.IsSmooth →
        H.toAffineGroup.IsConnected →
        IsFunctoriallyNormal H →
        IsNaturallyUnipotentVia (targetFibreEquiv p hp K) H →
        H = AffineGroupHopf.ClosedSubgroup.trivialSubgroup G

set_option maxHeartbeats 200000 in
/-- The exact integral target `GL₂ × Gₘ/ℤ_(p)` has smooth connected
reductive geometric fibres. -/
theorem exactTarget_hasReductiveGeometricFibres
    (p : ℕ) (hp : p.Prime) :
    ExactTargetHasReductiveGeometricFibres p hp := by
  intro K _ _ _
  let G := (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
    p hp).model.baseChange K
  refine ⟨(standardToricTargetModel_isSmooth p hp).baseChange K, ?_, ?_⟩
  · letI : IsDomain G.Coord :=
      (targetFibreEquiv p hp K).toAlgEquiv.toRingEquiv.isDomain_iff.mpr
        (standardTarget_coord_isDomain K)
    letI : IrreducibleSpace (PrimeSpectrum G.Coord) :=
      PrimeSpectrum.irreducibleSpace
    exact IrreducibleSpace.connectedSpace _
  · intro H hsmooth _ hnormal hunipotent
    exact smooth_normal_unipotent_closedSubgroup_eq_trivial_via
      (targetFibreEquiv p hp K) H hsmooth hnormal hunipotent

/-- The exact target satisfies the generic, representation-theoretic
geometric-fibre reductivity predicate used by integral-model carriers. The
two product projections turn intrinsic linear unipotence into the existing
`GL₂`-block and `Gₘ`-character calculation. -/
theorem exactTarget_hasIntrinsicReductiveGeometricFibres
    (p : ℕ) (hp : p.Prime) :
    (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
      p hp).model.HasReductiveGeometricFibres := by
  intro K _ _ _
  let G := (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
    p hp).model.baseChange K
  have hExact := exactTarget_hasReductiveGeometricFibres p hp K
  refine ⟨hExact.1, hExact.2.1, ?_⟩
  intro H hsmooth hconnected hnormal hunipotent
  apply hExact.2.2 H hsmooth hconnected hnormal
  intro A _ _ g hg
  let e := targetFibreEquiv p hp K
  let theta : AffineGroupHopf.Hom G (StandardTarget K) :=
    e.symm.toBialgHom
  let rho : AffineGroupHopf.Hom G (StandardGL2 K) :=
    AffineGroupHopf.Hom.comp
      (AffineGroupHopf.directProductFst (StandardGL2 K)
        (AffineGroupHopf.multiplicativeGroup K)) theta
  let chi : AffineGroupHopf.Hom G
      (AffineGroupHopf.multiplicativeGroup K) :=
    AffineGroupHopf.Hom.comp
      (AffineGroupHopf.directProductSnd (StandardGL2 K)
        (AffineGroupHopf.multiplicativeGroup K)) theta
  constructor
  · have h := hunipotent.2 (Fin 2) A g hg rho
    simpa [rho, theta, e, AffineGroupHopf.Hom.pointsMap_comp,
      targetPointsEquiv, MatrixIsUnipotent] using! h
  · have h := hunipotent.1 A g hg chi
    simpa [chi, theta, e, AffineGroupHopf.Hom.pointsMap_comp,
      targetPointsEquiv] using! h

end StandardModularTargetGeometricReductivity
end VasiuICM
