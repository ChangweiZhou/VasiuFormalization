import RequestProject.Conditional.AE3ModuleBaseChange
import RequestProject.Concrete.AffineGroupBaseChange
import RequestProject.Concrete.GeneralLinearBaseChange

/-!
# The `H₀' → H'` π-localized group spine of corrected AE.3

This module is Prompt 5 of the Target-O architecture inversion.  It implements
the source identity from Vasiu §4.3.6(3)

```text
H₀'  over R₀[1/π]
 │
 └─ base change along R₀[1/π] → R[1/π]
 ▼
H'   over R[1/π].
```

The ambient affine group over `R₀[1/π]` and its closed subgroup `H₀'` are
source data.  Their pullbacks to `R[1/π]` are constructions using
`AffineGroupHopf.baseChange` and `ClosedSubgroup.baseChange`; in particular
there is no independently selectable field named `HPrime` or `AmbientPrime`.

The generic `SourceData` interface retains an arbitrary represented ambient
for compatibility with the existing AE.3 spine.  For a finite free source
module, `FreeSourceData` instead constructs the ambient as the actual
determinant-localized coordinate Hopf algebra of `GL`, and the results below
identify its scalar extension with the direct `GL` construction on points.
This module does not manufacture a caller-selected predicate called
"reductive"; it establishes the exact represented objects against which the
later source theorem interface must be indexed.

The module side reuses `AE3ModuleBaseChange`.  `M₀[1/π]`, `M[1/π]`, the
two-route comparison, and the projector on the scalar-extended endomorphism
carrier are all definitions.  Idempotence after both localization steps is
proved from `LinearMap.baseChange_mul`.
-/

namespace VasiuICM

universe u

namespace PiLocalizedAE3Group

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase ModuleBaseChange

variable (O : Type u) [CommRing O] (pi : O)
variable (R0 : Type u) [CommRing R0] [Algebra O R0]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R0 R]
variable [IsScalarTower O R0 R]
variable (M0 : Type u) [AddCommGroup M0] [Module R0 M0]

/-! ## 1. Source data over `R₀[1/π]` -/

/-- **The source-facing `H₀'` package.**  `Ambient0` is an actual represented
affine group over `R₀[1/π]`, and `H0Prime` is an actual closed subgroup of it.

The projector is placed on the integral endomorphism carrier
`End_{R₀}(M₀)`.  Its localized incarnations below are obtained by scalar
extension and are not additional fields. -/
structure SourceData where
  Ambient0 : AffineGroupHopf.{u, u} (R0PiLocalization O pi R0)
  H0Prime : Ambient0.ClosedSubgroup
  projector0 : Module.End R0 (Module.End R0 M0)
  projector0_idempotent : projector0 * projector0 = projector0

/-- **Source data with the ambient constructed as the actual general linear
group of a finite free module.**

The basis is genuine data identifying `M₀` with a finite coordinate module.
The represented ambient is then the newly constructed `GL_Index` over
`R₀[1/π]`; it is not a caller-selected affine group.  A closed subgroup and
the source projector remain the mathematical inputs of corrected AE.3. -/
structure FreeSourceData where
  Index : Type u
  [fintypeIndex : Fintype Index]
  [decidableEqIndex : DecidableEq Index]
  basis0 : Module.Basis Index R0 M0
  H0Prime : (GeneralLinearCoordinate.affineGroup Index
    (R0PiLocalization O pi R0)).ClosedSubgroup
  projector0 : Module.End R0 (Module.End R0 M0)
  projector0_idempotent : projector0 * projector0 = projector0

namespace FreeSourceData

attribute [instance] fintypeIndex decidableEqIndex

variable (D : FreeSourceData O pi R0 M0)

/-- Forgetting the chosen basis retains source data whose ambient is
definitionally the represented general linear group. -/
noncomputable def toSourceData : SourceData O pi R0 M0 where
  Ambient0 := GeneralLinearCoordinate.affineGroup D.Index
    (R0PiLocalization O pi R0)
  H0Prime := D.H0Prime
  projector0 := D.projector0
  projector0_idempotent := D.projector0_idempotent

@[simp]
theorem toSourceData_Ambient0 :
    D.toSourceData.Ambient0 = GeneralLinearCoordinate.affineGroup D.Index
      (R0PiLocalization O pi R0) := rfl

end FreeSourceData

/-! ## 2. Constructed modules and projector interfaces -/

/-- The source module after inverting `pi` over `R0`. -/
abbrev M0Pi : Type u := R0PiLocalizedModule R0 M0 O pi

namespace FreeSourceData

variable (D : FreeSourceData O pi R0 M0)

/-- The chosen integral basis, extended to the localized module
`M₀[1/π]`. -/
noncomputable def basis0Pi :
    Module.Basis D.Index (R0PiLocalization O pi R0) (M0Pi O pi R0 M0) :=
  D.basis0.baseChange (R0PiLocalization O pi R0)

/-- The base-valued points of the constructed ambient are exactly the linear
automorphisms of the localized source module, via the localized basis. -/
noncomputable def ambientBasePointsEquiv :
    D.toSourceData.Ambient0.Points (R0PiLocalization O pi R0) ≃
      LinearMap.GeneralLinearGroup (R0PiLocalization O pi R0) (M0Pi O pi R0 M0) :=
  (GeneralLinearCoordinate.affineGroupPointsEquiv D.Index
      (R0PiLocalization O pi R0)).trans
    (Matrix.GeneralLinearGroup.toLin' D.basis0Pi).toEquiv

end FreeSourceData

/-- The scalar extension `M := R ⊗[R0] M0`. -/
abbrev M : Type u := BaseChangedModule R0 R M0

/-- The source module after extension to `R` and inversion of `pi`. -/
abbrev MPi : Type u := RPiLocalizedModule R0 R M0 O pi

/-- The canonical comparison between the two routes from `M0` to
`R[1/pi]`: localize first or extend to `R` first. -/
noncomputable def moduleComparison :
    TensorProduct (R0PiLocalization O pi R0) (RPiLocalization O pi R)
        (M0Pi O pi R0 M0)
      ≃ₗ[RPiLocalization O pi R] MPi O pi R0 R M0 :=
  localizedBaseChangeEquiv R0 R M0 O pi

/-- The endomorphism carrier of `M0`, extended to `R0[1/pi]`.  This is the
correct target of scalar extension of the integral projector; identifying it
with all endomorphisms of `M0Pi` is a separate finite-projective comparison and
is not assumed here. -/
abbrev End0PiCarrier : Type u :=
  TensorProduct R0 (R0PiLocalization O pi R0) (Module.End R0 M0)

/-- The projector on the constructed `R0[1/pi]` endomorphism carrier. -/
noncomputable def projector0Pi (D : SourceData O pi R0 M0) :
    Module.End (R0PiLocalization O pi R0) (End0PiCarrier O pi R0 M0) :=
  D.projector0.baseChange (R0PiLocalization O pi R0)

/-- Projector idempotence survives the first localization. -/
theorem projector0Pi_idempotent (D : SourceData O pi R0 M0) :
    projector0Pi O pi R0 M0 D * projector0Pi O pi R0 M0 D =
      projector0Pi O pi R0 M0 D := by
  change D.projector0.baseChange (R0PiLocalization O pi R0) *
      D.projector0.baseChange (R0PiLocalization O pi R0) =
    D.projector0.baseChange (R0PiLocalization O pi R0)
  rw [← LinearMap.baseChange_mul, D.projector0_idempotent]

/-- The localized projector-defined Lie carrier over `R0[1/pi]`. -/
noncomputable abbrev ProjectorLie0Pi (D : SourceData O pi R0 M0) :
    Submodule (R0PiLocalization O pi R0) (End0PiCarrier O pi R0 M0) :=
  LinearMap.range (projector0Pi O pi R0 M0 D)

/-! ## 3. `H'` and its ambient over `R[1/π]`, by construction -/

/-- **The ambient group over `R[1/pi]`, constructed by base change.** -/
noncomputable def AmbientPrime (D : SourceData O pi R0 M0) :
    AffineGroupHopf.{u, u} (RPiLocalization O pi R) :=
  D.Ambient0.baseChange (RPiLocalization O pi R)

namespace FreeSourceData

variable (D : FreeSourceData O pi R0 M0)

/-- For finite free source data, the base-changed AE.3 ambient and the direct
represented `GL_Index/R[1/π]` have canonically equivalent point groups. -/
noncomputable def ambientPrimePointsEquiv
    (B : Type u) [CommRing B]
    [Algebra (RPiLocalization O pi R) B]
    [Algebra (R0PiLocalization O pi R0) B]
    [IsScalarTower (R0PiLocalization O pi R0)
      (RPiLocalization O pi R) B] :
    (AmbientPrime O pi R0 R M0 D.toSourceData).Points B ≃*
      (GeneralLinearCoordinate.affineGroup D.Index
        (RPiLocalization O pi R)).Points B :=
  GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv
    D.Index (R0PiLocalization O pi R0) (RPiLocalization O pi R) B

/-- The preceding comparison followed by the functor-of-points theorem:
the constructed localized ambient has exactly the invertible matrices over
every compatible target algebra. -/
noncomputable def ambientPrimeMatrixPointsEquiv
    (B : Type u) [CommRing B]
    [Algebra (RPiLocalization O pi R) B]
    [Algebra (R0PiLocalization O pi R0) B]
    [IsScalarTower (R0PiLocalization O pi R0)
      (RPiLocalization O pi R) B] :
    (AmbientPrime O pi R0 R M0 D.toSourceData).Points B ≃*
      Matrix.GeneralLinearGroup D.Index B :=
  (ambientPrimePointsEquiv O pi R0 R M0 D B).trans
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv D.Index
      (RPiLocalization O pi R))

end FreeSourceData

/-- **`H' := H0'.baseChange (R[1/pi])`.**  This is the source identity made
definitionally into a construction; `HPrime` is not a structure field. -/
noncomputable def HPrime (D : SourceData O pi R0 M0) :
    (AmbientPrime O pi R0 R M0 D).ClosedSubgroup :=
  D.H0Prime.baseChange (RPiLocalization O pi R)

@[simp]
theorem HPrime_ideal (D : SourceData O pi R0 M0) :
    (HPrime O pi R0 R M0 D).ideal =
      HopfIdeal.baseChange (RPiLocalization O pi R) D.H0Prime.ideal :=
  rfl

/-- The point-level universal property of the constructed `H'`: an
`R[1/pi]`-algebra point lies in `H'` exactly when its restriction lies in
`H0'`. -/
theorem mem_HPrime_points_iff (D : SourceData O pi R0 M0)
    (B : Type u) [CommRing B] [Algebra (RPiLocalization O pi R) B]
    [Algebra (R0PiLocalization O pi R0) B]
    [IsScalarTower (R0PiLocalization O pi R0) (RPiLocalization O pi R) B]
    (f : (AmbientPrime O pi R0 R M0 D).Points B) :
    f ∈ (HPrime O pi R0 R M0 D).points B ↔
      AffineGroupHopf.pointsBaseChangeEquiv D.Ambient0
          (RPiLocalization O pi R) B f ∈ D.H0Prime.points B :=
  AffineGroupHopf.ClosedSubgroup.mem_baseChange_points_iff
    D.H0Prime (RPiLocalization O pi R) B f

/-- The `R[1/pi]` endomorphism carrier obtained by extending the already
localized `R0[1/pi]` carrier. -/
abbrev EndPrimeCarrier : Type u :=
  TensorProduct (R0PiLocalization O pi R0) (RPiLocalization O pi R)
    (End0PiCarrier O pi R0 M0)

/-- The projector transported along the same localization map as `H0' -> H'`.
It is a construction from `projector0Pi`, not a caller-selected compatibility
field. -/
noncomputable def projectorPrime (D : SourceData O pi R0 M0) :
    Module.End (RPiLocalization O pi R) (EndPrimeCarrier O pi R0 R M0) :=
  (projector0Pi O pi R0 M0 D).baseChange (RPiLocalization O pi R)

/-- Projector idempotence survives the same base change that constructs `H'`. -/
theorem projectorPrime_idempotent (D : SourceData O pi R0 M0) :
    projectorPrime O pi R0 R M0 D * projectorPrime O pi R0 R M0 D =
      projectorPrime O pi R0 R M0 D := by
  change (projector0Pi O pi R0 M0 D).baseChange (RPiLocalization O pi R) *
      (projector0Pi O pi R0 M0 D).baseChange (RPiLocalization O pi R) =
    (projector0Pi O pi R0 M0 D).baseChange (RPiLocalization O pi R)
  rw [← LinearMap.baseChange_mul, projector0Pi_idempotent]

/-- The projector-defined Lie carrier transported to `R[1/pi]`. -/
noncomputable abbrev ProjectorLiePrime (D : SourceData O pi R0 M0) :
    Submodule (RPiLocalization O pi R) (EndPrimeCarrier O pi R0 R M0) :=
  LinearMap.range (projectorPrime O pi R0 R M0 D)

end PiLocalizedAE3Group

end VasiuICM
