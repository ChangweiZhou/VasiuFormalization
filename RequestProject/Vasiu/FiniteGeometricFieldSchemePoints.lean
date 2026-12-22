import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Actual finite schemes over an algebraically closed field are detected by
their field-valued sections. All underlying points are proved closed; the
native closed-point equivalence then provides both existence and uniqueness.
This is used for the actual finite torsion schemes, not as a rank assumption. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM

 theorem finiteFieldScheme_isClosed_singleton
    {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsFinite f] (x : X) : IsClosed ({x} : Set X) := by
  have hpre : f ⁻¹' {IsLocalRing.closedPoint K} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact Subsingleton.elim _ _
  have hf := f.finite_preimage_singleton (IsLocalRing.closedPoint K)
  rw [hpre] at hf
  letI : Finite X := Set.finite_univ_iff.mp hf
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  exact isClosed_singleton

 theorem finiteGeometricFieldScheme_exists_section_at
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsFinite f] (x : X) :
    ∃ p : Spec (.of K) ⟶ X, p ≫ f = 𝟙 _ ∧ p (IsLocalRing.closedPoint K) = x := by
  let hx := finiteFieldScheme_isClosed_singleton f x
  exact ⟨pointOfClosedPoint f x hx, pointOfClosedPoint_comp f x hx,
    pointOfClosedPoint_apply f x hx _⟩

 theorem geometricFieldScheme_section_ext
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (p q : Spec (.of K) ⟶ X) (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _)
    (he : p (IsLocalRing.closedPoint K) = q (IsLocalRing.closedPoint K)) : p = q := by
  have hh : (pointEquivClosedPoint f) ⟨p,hp⟩ = (pointEquivClosedPoint f) ⟨q,hq⟩ :=
    Subtype.ext he
  exact congrArg Subtype.val ((pointEquivClosedPoint f).injective hh)

end VasiuICM
#print axioms VasiuICM.finiteFieldScheme_isClosed_singleton
#print axioms VasiuICM.finiteGeometricFieldScheme_exists_section_at
#print axioms VasiuICM.geometricFieldScheme_section_ext
