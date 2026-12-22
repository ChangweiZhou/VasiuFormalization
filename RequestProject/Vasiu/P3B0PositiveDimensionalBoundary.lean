import RequestProject.Crystalline.AbelianSchemeCore
import RequestProject.Crystalline.LieTangent

/-!
# P3B-0 positive-dimensional abelian boundary

The crystalline tier currently has an actual `AbelianSchemeCore` carrier but
only the zero-dimensional example is constructed.  This boundary records the
missing source object using its intrinsic tangent module: a witness is an
actual abelian scheme together with a genuine nontriviality proof for
`Lie(A)`.  It contains no target conclusion and cannot be filled by the
trivial abelian scheme merely by choosing a proposition.
-/

namespace VasiuICM

open AlgebraicGeometry
open CategoryTheory

universe u

structure PositiveDimensionalAbelianSchemeWitness
    (R : Type u) [CommRing R] where
  abelianScheme : AbelianSchemeCore (Spec (CommRingCat.of R))
  lie_nontrivial : Nontrivial
    (Va3.Lie.LieTangent (CommRingCat.of R)
      abelianScheme.toCommGroupSchemeOver)

namespace PositiveDimensionalAbelianSchemeWitness

variable {R : Type u} [CommRing R]

abbrev lie (W : PositiveDimensionalAbelianSchemeWitness R) : Type u :=
  Va3.Lie.LieTangent (CommRingCat.of R)
    W.abelianScheme.toCommGroupSchemeOver

def actual_abelian_scheme
    (W : PositiveDimensionalAbelianSchemeWitness R) :
    AbelianSchemeCore (Spec (CommRingCat.of R)) :=
  W.abelianScheme

theorem exposes_nontrivial_intrinsic_lie
    (W : PositiveDimensionalAbelianSchemeWitness R) :
    Nontrivial W.lie :=
  W.lie_nontrivial

/-! The constructed trivial abelian scheme cannot accidentally discharge the
positive-dimensional gate: its target is terminal in `Over`, so every actual
dual-number point and hence every intrinsic tangent vector is equal. -/
theorem trivial_lie_tangent_subsingleton
    {R : Type u} [CommRing R] :
    Subsingleton
      (Va3.Lie.LieTangent (CommRingCat.of R)
        (CommGroupSchemeOver.trivial
          (Spec (CommRingCat.of R)))) := by
  constructor
  intro v w
  apply Va3.Lie.LieTangent.ext
  apply Over.OverMorphism.ext
  have hv : v.hom.left = (Va3.Lie.dPt (CommRingCat.of R)).hom := by
    simpa using! Over.w v.hom
  have hw : w.hom.left = (Va3.Lie.dPt (CommRingCat.of R)).hom := by
    simpa using! Over.w w.hom
  rw [hv, hw]

end PositiveDimensionalAbelianSchemeWitness

end VasiuICM
