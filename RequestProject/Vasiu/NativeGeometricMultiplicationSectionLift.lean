import RequestProject.Vasiu.NativeInvertibleMultiplicationSurjective
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Literal geometric-field sections lift through actual invertible native
multiplication. The rational lift is produced from a closed point of the
nonempty scheme fibre, not assumed from topological surjectivity alone. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian
namespace VasiuICM

 theorem exists_geometricPoint_lift_of_finite_surjective
    {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Surjective f]
    (p : Spec (.of K) ⟶ Y) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ f = p := by
  let Z := pullback f p
  let s : Z ⟶ Spec (.of K) := pullback.snd f p
  obtain ⟨x,hx⟩ := s.surjective (IsLocalRing.closedPoint K)
  letI : Nonempty Z := ⟨x⟩
  letI : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨z,hz,hclosed⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set Z).Nonempty) isOpen_univ.isLocallyClosed
  let q := pointOfClosedPoint s z hclosed
  have hq : q ≫ s = 𝟙 _ := pointOfClosedPoint_comp s z hclosed
  refine ⟨q ≫ pullback.fst f p, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  change (q ≫ s) ≫ p = p
  rw [hq, Category.id_comp]

namespace WeierstrassCubic
variable {K : Type u} [Field K] [IsAlgClosed K]

 theorem nativeMultiplication_exists_section_lift
    (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) (hn : IsUnit (n : K))
    (P : SchemeHomOver (𝟙 (Spec (.of K))) (projectiveCommGroupScheme W).hom) :
    ∃ Q : SchemeHomOver (𝟙 (Spec (.of K))) (projectiveCommGroupScheme W).hom,
      Q.val ≫ (projectiveCommGroupScheme W).mulByN n = P.val := by
  let f := (projectiveCommGroupScheme W).mulByN n
  letI : IsFinite f := nativeMultiplication_isFinite W n hn
  letI : Surjective f := nativeMultiplication_surjective W n hn
  obtain ⟨q,hq⟩ := exists_geometricPoint_lift_of_finite_surjective f P.val
  have ho : q ≫ (projectiveCommGroupScheme W).hom = 𝟙 _ := by
    rw [← (projectiveCommGroupScheme W).mulByN_comp_hom n,
      ← Category.assoc, hq]
    exact P.property
  exact ⟨⟨q,ho⟩,hq⟩

end WeierstrassCubic
end VasiuICM
#print axioms VasiuICM.exists_geometricPoint_lift_of_finite_surjective
#print axioms VasiuICM.WeierstrassCubic.nativeMultiplication_exists_section_lift
