import RequestProject.Vasiu.StandardModularGL2GeometricReductivity
import RequestProject.Vasiu.StandardModularReductivity

/-!
# Geometric reductivity of the exact modular Zariski closure

The represented modular closure is not merely abstractly known to have a
rank-one presentation: each field-valued fibre has an actual coordinate Hopf
algebra equivalence with represented `GL₂`.  This file uses that equivalence
as the faithful rank-two representation and transports the point-level
normal-unipotent argument directly to the universal point of a closed
subgroup of the closure fibre.

The resulting theorem states the standard geometric-fibre condition:
smoothness, connectedness, and triviality of every smooth connected normal
unipotent closed subgroup over every algebraically closed field-valued fibre.
It is independent of the legacy weighted-root-generation predicate and does
not carry the conclusion as data.
-/

namespace VasiuICM

open scoped TensorProduct

namespace StandardModularClosureGeometricReductivity

open StandardModularGL2GeometricReductivity
open StandardModularZariskiClosure

/-- A coordinate Hopf-algebra equivalence induces the corresponding
equivalence of point groups in the affine-group direction. -/
noncomputable def pointsMulEquivOfCoordEquiv
    {k : Type} [CommRing k] {G G' : AffineGroupHopf k}
    (e : G.Coord ≃ₐc[k] G'.Coord)
    (A : Type) [CommRing A] [Algebra k A] :
    G.Points A ≃* G'.Points A := by
  let theta : AffineGroupHopf.Hom G G' := e.symm.toBialgHom
  exact (show theta.IsIsomorphism from e.symm.bijective).pointsMulEquiv A

@[simp]
theorem pointsMulEquivOfCoordEquiv_apply_e
    {k : Type} [CommRing k] {G G' : AffineGroupHopf k}
    (e : G.Coord ≃ₐc[k] G'.Coord)
    (A : Type) [CommRing A] [Algebra k A]
    (g : G.Points A) (a : G.Coord) :
    pointsMulEquivOfCoordEquiv e A g (e a) = g a := by
  change g (e.symm (e a)) = g a
  rw [e.symm_apply_apply]

/-- The identity closed subgroup is cut out by exactly the augmentation
ideal. -/
theorem trivialSubgroup_ideal_eq_augmentation
    {k : Type} [CommRing k] (G : AffineGroupHopf k) :
    (AffineGroupHopf.ClosedSubgroup.trivialSubgroup G).ideal.toIdeal =
      HopfIdeal.augmentationIdeal k G.Coord := by
  change Ideal.map (AffineGroupHopf.Hom.id G)
      (HopfIdeal.augmentationIdeal k G.Coord) =
    HopfIdeal.augmentationIdeal k G.Coord
  change Ideal.map (RingHom.id G.Coord)
      (HopfIdeal.augmentationIdeal k G.Coord) =
    HopfIdeal.augmentationIdeal k G.Coord
  exact Ideal.map_id _

/-- Unipotence of a closed subgroup of a represented group whose coordinate
Hopf algebra is identified with `K[GL₂]`.  The condition is tested in that
actual faithful rank-two representation on every commutative `K`-algebra. -/
def IsNaturallyUnipotentVia
    {K : Type} [Field K] {G : AffineGroupHopf K}
    (e : G.Coord ≃ₐc[K] (StandardGL2 K).Coord)
    (H : G.ClosedSubgroup) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra K A],
    ∀ g ∈ H.points A,
      MatrixIsUnipotent
        (((pointsMulEquivOfCoordEquiv e A).trans
          (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) K)) g)

/-- A smooth functorially normal unipotent closed subgroup of any represented
group actually identified with `GL₂/K` is the augmentation-ideal trivial
subgroup of that represented group itself. -/
theorem smooth_normal_unipotent_closedSubgroup_eq_trivial_via
    {K : Type} [Field K] {G : AffineGroupHopf K}
    (e : G.Coord ≃ₐc[K] (StandardGL2 K).Coord)
    (H : G.ClosedSubgroup)
    (hsmooth : H.toAffineGroup.IsSmooth)
    (hnormal : IsFunctoriallyNormal H)
    (hunipotent : IsNaturallyUnipotentVia e H) :
    H = AffineGroupHopf.ClosedSubgroup.trivialSubgroup G := by
  let B := H.toAffineGroup.Coord
  letI : Algebra.Smooth K B := hsmooth
  letI : IsReduced B := SmoothReduced.isReduced_of_smooth K B
  let M : G.Points B ≃* GL2Point B :=
    (pointsMulEquivOfCoordEquiv e B).trans
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) K)
  let S : Subgroup (GL2Point B) := (H.points B).map M.toMonoidHom
  have hSNormal : S.Normal := by
    apply Subgroup.Normal.map (hnormal B) M.toMonoidHom
    exact M.surjective
  have hSUnipotent :
      ∀ g : GL2Point B, g ∈ S → MatrixIsUnipotent g := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := hg
    exact hunipotent B q hq
  have hS : S = ⊥ :=
    subgroup_eq_bot_of_normal_matrixIsUnipotent S hSNormal hSUnipotent

  let u : H.toAffineGroup.Points B :=
    AffineGroupHopf.Points.ofAlgHom (AlgHom.id K B)
  let q : G.Points B :=
    AffineGroupHopf.Hom.pointsMap (A := B) H.inclusion u
  have hqMem : q ∈ H.points B := ⟨u, rfl⟩
  have hMqMem : M q ∈ S := ⟨q, hqMem, rfl⟩
  have hMqOne : M q = 1 := by
    have : M q ∈ (⊥ : Subgroup (GL2Point B)) := hS ▸ hMqMem
    simpa using! this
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

/-- The algebra structure expected by the closure construction, recovered
from the literal identification of its base with `ℤ_(p)`. -/
noncomputable def inputAlgebraAt
    (p : ℕ) (hp : p.Prime) (K : Type) [Field K]
    [Algebra (IntLocalizedAt p hp) K] : Algebra (input p hp).R K := by
  change Algebra (IntLocalizedAt p hp) K
  infer_instance

/-- Honest reductive geometric fibres for the exact represented modular
closure.  The connected-normal-unipotent subgroup is quantified at the actual
dependent closure fibre, not at a proxy standard object. -/
noncomputable def ExactClosureHasReductiveGeometricFibres
    (p : ℕ) (hp : p.Prime) : Prop :=
  ∀ (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] [IsAlgClosed K],
    letI : Algebra (input p hp).R K := inputAlgebraAt p hp K
    let G := (closureData p hp).closureGroup.baseChange K
    G.IsSmooth ∧ G.IsConnected ∧
      ∀ H : G.ClosedSubgroup,
        H.toAffineGroup.IsSmooth →
        H.toAffineGroup.IsConnected →
        IsFunctoriallyNormal H →
        IsNaturallyUnipotentVia (closureFibreEquiv p hp K) H →
        H = AffineGroupHopf.ClosedSubgroup.trivialSubgroup G

set_option maxHeartbeats 200000 in
/-- The exact modular closure has smooth connected reductive geometric
fibres.  Triviality of the smooth connected normal unipotent radical follows
from the characteristic-free `GL₂` commutator calculation. -/
theorem exactClosure_hasReductiveGeometricFibres
    (p : ℕ) (hp : p.Prime) :
    ExactClosureHasReductiveGeometricFibres p hp := by
  intro K _ _ _
  letI : Algebra (input p hp).R K := inputAlgebraAt p hp K
  let G := (closureData p hp).closureGroup.baseChange K
  refine ⟨(closureGroup_isSmooth p hp).baseChange K, ?_, ?_⟩
  · exact closureGroup_hasConnectedFibres p hp K
  · intro H hsmooth _ hnormal hunipotent
    let e := closureFibreEquiv p hp K
    exact smooth_normal_unipotent_closedSubgroup_eq_trivial_via
      (K := K) (G := G) e H hsmooth hnormal hunipotent

end StandardModularClosureGeometricReductivity
end VasiuICM
