import RequestProject.Conditional.AE3NormalizedRootRecovery
import RequestProject.Concrete.AffineGroupSchemeMaps

/-!
# Represented common-ambient SGA 3 big cells

This module strengthens the carrier at the remaining SGA 3 boundary.  The
ambient linear group is the actual Hopf-algebraic `GL_n`; the two groups being
compared are actual closed subgroups (hence actual Hopf ideals); the positive
and negative root-product parameters are the finite powers of `𝔾ₐ` built
from the normalized root data; and every map is an algebraic coordinate map.

What remains external is precisely the geometric theorem: the image of the
big-cell map is open and schematically dense in each reductive subgroup, so a
common image forces equality of the two closed subgroup schemes.
-/

namespace VasiuICM

universe uR uN uA uH uT uO

variable {R : Type uR} [CommRing R]
variable {n : Type uN} [Fintype n] [DecidableEq n]

open AE3NormalizedRootRecoveryData

/-- The represented domain `U⁻ × T × U⁺` of the common big cell. -/
noncomputable def representedBigCellDomain {p s : ℕ}
    (D : AE3NormalizedRootRecoveryData p s R n)
    (T : AffineGroupHopf.{uR, uT} R) : AffineGroupHopf R :=
  AffineGroupHopf.prod D.negativeRootParameterGroup
    (AffineGroupHopf.prod T D.positiveRootParameterGroup)

/-- **The exact represented SGA 3 boundary used after normalized-root
recovery.**  No arbitrary `Group : Type` or set-valued embedding occurs here:
both candidates are closed subgroup schemes of the same represented `GL_n`.

The big-cell maps are algebra homomorphisms rather than affine-group
homomorphisms: multiplication `U⁻ × T × U⁺ → G` is a scheme morphism but
is not a group homomorphism for a noncommutative reductive group. -/
structure SGA3RepresentedBigCellData {p s : ℕ}
    (D : AE3NormalizedRootRecoveryData p s R n) where
  subgroup₁ : (GeneralLinearCoordinate.affineGroup n R).ClosedSubgroup
  subgroup₂ : (GeneralLinearCoordinate.affineGroup n R).ClosedSubgroup
  Torus : AffineGroupHopf.{uR, uT} R
  torusFactor₁ : AffineGroupHopf.Hom Torus
    (GeneralLinearCoordinate.affineGroup n R)
  torusFactor₂ : AffineGroupHopf.Hom Torus
    (GeneralLinearCoordinate.affineGroup n R)
  OpenImage : Type uO
  imageOf :
    ((GeneralLinearCoordinate.affineGroup n R).Coord →ₐ[R]
      (representedBigCellDomain D Torus).Coord) → OpenImage
  image₁ : OpenImage
  image₂ : OpenImage
  image₁_spec : image₁ = imageOf (AffineGroupHopf.multiplyThreeMaps
    D.negativeOrderedRootMap₁ torusFactor₁.toSchemeHom
      D.positiveOrderedRootMap₁)
  image₂_spec : image₂ = imageOf (AffineGroupHopf.multiplyThreeMaps
    D.negativeOrderedRootMap₂ torusFactor₂.toSchemeHom
      D.positiveOrderedRootMap₂)
  SchematicallyDenseIn : OpenImage →
    (GeneralLinearCoordinate.affineGroup n R).ClosedSubgroup → Prop
  dense₁ : SchematicallyDenseIn image₁ subgroup₁
  dense₂ : SchematicallyDenseIn image₂ subgroup₂
  closedSubgroups_eq_of_commonDenseOpen :
    image₁ = image₂ →
    SchematicallyDenseIn image₁ subgroup₁ →
    SchematicallyDenseIn image₂ subgroup₂ →
    subgroup₁ = subgroup₂

namespace SGA3RepresentedBigCellData

/-- A factorwise comparison of represented big-cell domains over the same base.
Contravariantly, maps on the negative-root parameter, torus, and positive-root
parameter coordinate algebras combine to a map on
`U^- × T × U^+`.  The quotient-indexed AE.3 global comparison still needs the
source theorem that supplies such factor maps across the quotient bases, but
the tensor-product construction itself is canonical. -/
noncomputable def representedBigCellDomainMap {p₁ s₁ p₂ s₂ : ℕ}
    (D₁ : AE3NormalizedRootRecoveryData p₁ s₁ R n)
    (D₂ : AE3NormalizedRootRecoveryData p₂ s₂ R n)
    (T₁ T₂ : AffineGroupHopf R)
    (negativeMap :
      D₁.negativeRootParameterGroup.Coord →ₐ[R]
        D₂.negativeRootParameterGroup.Coord)
    (torusMap : T₁.Coord →ₐ[R] T₂.Coord)
    (positiveMap :
      D₁.positiveRootParameterGroup.Coord →ₐ[R]
        D₂.positiveRootParameterGroup.Coord) :
    (representedBigCellDomain D₁ T₁).Coord →ₐ[R]
      (representedBigCellDomain D₂ T₂).Coord :=
  Algebra.TensorProduct.map negativeMap
    (Algebra.TensorProduct.map torusMap positiveMap)

@[simp]
theorem representedBigCellDomainMap_tmul {p₁ s₁ p₂ s₂ : ℕ}
    (D₁ : AE3NormalizedRootRecoveryData p₁ s₁ R n)
    (D₂ : AE3NormalizedRootRecoveryData p₂ s₂ R n)
    (T₁ T₂ : AffineGroupHopf R)
    (negativeMap :
      D₁.negativeRootParameterGroup.Coord →ₐ[R]
        D₂.negativeRootParameterGroup.Coord)
    (torusMap : T₁.Coord →ₐ[R] T₂.Coord)
    (positiveMap :
      D₁.positiveRootParameterGroup.Coord →ₐ[R]
        D₂.positiveRootParameterGroup.Coord)
    (u : D₁.negativeRootParameterGroup.Coord)
    (t : T₁.Coord)
    (v : D₁.positiveRootParameterGroup.Coord) :
    representedBigCellDomainMap D₁ D₂ T₁ T₂ negativeMap torusMap positiveMap
        (u ⊗ₜ[R] (t ⊗ₜ[R] v)) =
      negativeMap u ⊗ₜ[R] (torusMap t ⊗ₜ[R] positiveMap v) := by
  rfl

/-- A factorwise comparison of a represented big-cell domain with an arbitrary
`R`-algebra target.  This is the cross-base form needed after a component
ideal has been proved to act trivially on the target: the quotient-base algebra
structure supplies the scalar ring, and source-supplied maps on the negative
root parameter, torus, and positive root parameter combine into the whole
`U^- × T × U^+` coordinate map. -/
noncomputable def representedBigCellDomainMapToAlgebra {p s : ℕ}
    (D : AE3NormalizedRootRecoveryData p s R n)
    (T : AffineGroupHopf R)
    {A : Type uA} [CommRing A] [Algebra R A]
    (negativeMap : D.negativeRootParameterGroup.Coord →ₐ[R] A)
    (torusMap : T.Coord →ₐ[R] A)
    (positiveMap : D.positiveRootParameterGroup.Coord →ₐ[R] A) :
    (representedBigCellDomain D T).Coord →ₐ[R] A :=
  Algebra.TensorProduct.lift negativeMap
    (Algebra.TensorProduct.lift torusMap positiveMap
      (fun _ _ => Commute.all _ _))
    (fun _ _ => Commute.all _ _)

@[simp]
theorem representedBigCellDomainMapToAlgebra_tmul {p s : ℕ}
    (D : AE3NormalizedRootRecoveryData p s R n)
    (T : AffineGroupHopf R)
    {A : Type uA} [CommRing A] [Algebra R A]
    (negativeMap : D.negativeRootParameterGroup.Coord →ₐ[R] A)
    (torusMap : T.Coord →ₐ[R] A)
    (positiveMap : D.positiveRootParameterGroup.Coord →ₐ[R] A)
    (u : D.negativeRootParameterGroup.Coord)
    (t : T.Coord)
    (v : D.positiveRootParameterGroup.Coord) :
    representedBigCellDomainMapToAlgebra D T negativeMap torusMap positiveMap
        (u ⊗ₜ[R] (t ⊗ₜ[R] v)) =
      negativeMap u * (torusMap t * positiveMap v) := by
  rfl

/-- The first big-cell coordinate map, constructed from its three represented
factors rather than stored as caller data. -/
noncomputable def bigCellMap₁ {p s : ℕ}
    {D : AE3NormalizedRootRecoveryData p s R n}
    (B : SGA3RepresentedBigCellData D) :
    (GeneralLinearCoordinate.affineGroup n R).Coord →ₐ[R]
      (representedBigCellDomain D B.Torus).Coord :=
  AffineGroupHopf.multiplyThreeMaps D.negativeOrderedRootMap₁
    B.torusFactor₁.toSchemeHom D.positiveOrderedRootMap₁

/-- The second big-cell coordinate map, constructed from its three represented
factors rather than stored as caller data. -/
noncomputable def bigCellMap₂ {p s : ℕ}
    {D : AE3NormalizedRootRecoveryData p s R n}
    (B : SGA3RepresentedBigCellData D) :
    (GeneralLinearCoordinate.affineGroup n R).Coord →ₐ[R]
      (representedBigCellDomain D B.Torus).Coord :=
  AffineGroupHopf.multiplyThreeMaps D.negativeOrderedRootMap₂
    B.torusFactor₂.toSchemeHom D.positiveOrderedRootMap₂

/-- Equality of the actual coordinate maps defining the two big cells. -/
theorem bigCellMap_eq {p s : ℕ}
    {D : AE3NormalizedRootRecoveryData p s R n}
    (B : SGA3RepresentedBigCellData D)
    (torus : B.torusFactor₁ = B.torusFactor₂) :
    B.bigCellMap₁ = B.bigCellMap₂ := by
  unfold bigCellMap₁ bigCellMap₂
  exact AffineGroupHopf.multiplyThreeMaps_congr
    D.negativeOrderedRootMaps_equal
    (congrArg AffineGroupHopf.Hom.toSchemeHom torus)
    D.positiveOrderedRootMaps_equal

/-- Equality of the two separately constructed image opens. -/
theorem image_eq {p s : ℕ}
    {D : AE3NormalizedRootRecoveryData p s R n}
    (B : SGA3RepresentedBigCellData D)
    (maps : B.bigCellMap₁ = B.bigCellMap₂) : B.image₁ = B.image₂ := by
  calc
    B.image₁ = B.imageOf B.bigCellMap₁ := by
      simpa [bigCellMap₁] using! B.image₁_spec
    _ = B.imageOf B.bigCellMap₂ := congrArg B.imageOf maps
    _ = B.image₂ := by
      simpa [bigCellMap₂] using! B.image₂_spec.symm

/-- **Represented overlap recovery from the SGA 3 big cell.**  The conclusion
is equality of actual closed subgroup schemes of `GL_n`, equivalently equality
of their defining Hopf ideals. -/
theorem closedSubgroups_eq {p s : ℕ}
    {D : AE3NormalizedRootRecoveryData p s R n}
    (B : SGA3RepresentedBigCellData D)
    (torus : B.torusFactor₁ = B.torusFactor₂) :
    B.subgroup₁ = B.subgroup₂ := by
  apply B.closedSubgroups_eq_of_commonDenseOpen
  · exact B.image_eq (B.bigCellMap_eq torus)
  · exact B.dense₁
  · exact B.dense₂

/-- Hopf-ideal form of represented overlap recovery. -/
theorem hopfIdeals_eq {p s : ℕ}
    {D : AE3NormalizedRootRecoveryData p s R n}
    (B : SGA3RepresentedBigCellData D)
    (torus : B.torusFactor₁ = B.torusFactor₂) :
    B.subgroup₁.ideal = B.subgroup₂.ideal := by
  rw [B.closedSubgroups_eq torus]

end SGA3RepresentedBigCellData
end VasiuICM
