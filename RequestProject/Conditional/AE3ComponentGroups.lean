import RequestProject.Conditional.AE3PiLocalizedGroup

/-!
# Component groups over `R/I_i` in corrected AE.3

This module is Prompt 6 of the Target-O architecture inversion.  It connects
the three already constructed layers

```text
H' over R[1/pi]
        |
        v
H'_(R/I_i)[1/pi]                         (constructed)

H_i' over R/I_i                          (source closure datum)
        |
        v
(H_i')_(R/I_i)[1/pi] = H'_(R/I_i)[1/pi] (typed comparison)
```

to the load-bearing `ComponentIdealFamily` of Vasiu §4.3.6(3).  The family
contains the actual chart ideals, the concrete codimension-zero-prime
condition on every ideal, and the literal equation `iInf I_i = bottom`.

The component generic ambient and subgroup are definitions obtained by base
change along the canonical map `R[1/pi] -> (R/I_i)[1/pi]`.  The integral local
ambient and closure live over the actual quotient ring `R/I_i`; they remain
source data because the project has neither a coordinate-Hopf constructor for
`GL(M)` nor a first-principles Zariski-closure construction over this reduced
base.  Their localized comparison is an equality of actual Hopf ideals after
transport across an actual bialgebra equivalence, not a bare proposition about
unrelated group carriers.
-/

namespace VasiuICM

universe u

namespace ComponentAE3Groups

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry

variable (O : Type u) [CommRing O] (pi : O)
variable (R0 : Type u) [CommRing R0] [Algebra O R0]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R0 R]
variable [IsScalarTower O R0 R]
variable (M0 : Type u) [AddCommGroup M0] [Module R0 M0]
variable (Index : Type u)

/-! ## 1. Load-bearing component family and localization map -/

variable (I : ComponentIdealFamily R Index)

/-- The source cover equation, exposed from the load-bearing family rather
than restated as a caller-supplied field. -/
theorem component_iInf_eq_bot : ⨅ i, I.ideal i = ⊥ :=
  I.iInf_ideal_eq_bot

/-- Every chart ideal has the literal source condition: it is an intersection
of minimal (codimension-zero) primes. -/
theorem componentIdeal_isCodimensionZero (i : Index) :
    IsCodimensionZeroComponentIdeal (I.ideal i) :=
  I.ideal_isCodimensionZeroComponent i

/-- The canonical `R[1/pi]`-algebra structure on `(R/I_i)[1/pi]`, obtained
from `rToComponentPiLocalization`.  This is the algebra structure consumed by
affine-group base change; the transition map is not a field of any structure. -/
noncomputable instance algebraRPiComponentPi (i : Index) :
    Algebra (RPiLocalization O pi R)
      (componentPiLocalization O pi I.ideal i) :=
  (rToComponentPiLocalization O pi I.ideal i).toAlgebra

/-- The algebra map installed above is exactly the previously constructed
localization map. -/
theorem algebraMap_RPi_componentPi_eq (i : Index) :
    algebraMap (RPiLocalization O pi R)
        (componentPiLocalization O pi I.ideal i) =
      rToComponentPiLocalization O pi I.ideal i :=
  rfl

/-! ## 2. The component generic group, by construction -/

variable (G : PiLocalizedAE3Group.SourceData O pi R0 M0)

/-- The ambient group over `(R/I_i)[1/pi]`, constructed from the Prompt-5
ambient over `R[1/pi]`. -/
noncomputable def ComponentGenericAmbient (i : Index) :
    AffineGroupHopf.{u, u} (componentPiLocalization O pi I.ideal i) :=
  (AmbientPrime O pi R0 R M0 G).baseChange
    (componentPiLocalization O pi I.ideal i)

/-- `H'` pulled back to `(R/I_i)[1/pi]`, constructed as a closed-subgroup base
change.  It is never accepted as independent component data. -/
noncomputable def ComponentGenericGroup (i : Index) :
    (ComponentGenericAmbient O pi R0 R M0 Index I G i).ClosedSubgroup :=
  (HPrime O pi R0 R M0 G).baseChange
    (componentPiLocalization O pi I.ideal i)

@[simp]
theorem ComponentGenericGroup_ideal (i : Index) :
    (ComponentGenericGroup O pi R0 R M0 Index I G i).ideal =
      HopfIdeal.baseChange (componentPiLocalization O pi I.ideal i)
        (HPrime O pi R0 R M0 G).ideal :=
  rfl

/-! ## 3. Local closures over the actual quotient rings -/

/-- **The component-local closure package.**  For every chart, `LocalAmbient`
and `HLocal` are actual affine-group objects over `R/I_i`.  On inverting `pi`,
the ambient is identified with the constructed component generic ambient, and
the base-changed Hopf ideal of `HLocal` is identified with the constructed
component generic subgroup.

The two comparison fields are the explicit Target-O closure boundary.  They
are indexed by the actual quotient ring, actual represented groups, and actual
Hopf ideals; no bare group type, set, or detached closure predicate occurs. -/
structure ComponentClosureData where
  LocalAmbient : (i : Index) -> AffineGroupHopf.{u, u} (componentBase I.ideal i)
  HLocal : (i : Index) -> (LocalAmbient i).ClosedSubgroup
  ambientGenericEquiv : (i : Index) ->
    ((LocalAmbient i).baseChange
        (componentPiLocalization O pi I.ideal i)).Coord
      ≃ₐc[componentPiLocalization O pi I.ideal i]
    (ComponentGenericAmbient O pi R0 R M0 Index I G i).Coord
  localGenericIdeal_eq : (i : Index) ->
    HopfIdeal.map (ambientGenericEquiv i).toBialgHom
        ((HLocal i).baseChange
          (componentPiLocalization O pi I.ideal i)).ideal =
      (ComponentGenericGroup O pi R0 R M0 Index I G i).ideal

variable (D : ComponentClosureData O pi R0 R M0 Index I G)

/-- The localized local ambient over `(R/I_i)[1/pi]`. -/
noncomputable def LocalGenericAmbient (i : Index) :
    AffineGroupHopf.{u, u} (componentPiLocalization O pi I.ideal i) :=
  (D.LocalAmbient i).baseChange (componentPiLocalization O pi I.ideal i)

/-- The localized local closure, before transport to the constructed generic
ambient. -/
noncomputable def LocalGenericGroup (i : Index) :
    (LocalGenericAmbient O pi R0 R M0 Index I G D i).ClosedSubgroup :=
  (D.HLocal i).baseChange (componentPiLocalization O pi I.ideal i)

/-- The local closure's generic Hopf ideal transported into the coordinate
algebra of the constructed component generic ambient. -/
noncomputable def transportedLocalGenericIdeal (i : Index) :
    HopfIdeal (componentPiLocalization O pi I.ideal i)
      (ComponentGenericAmbient O pi R0 R M0 Index I G i).Coord :=
  HopfIdeal.map (D.ambientGenericEquiv i).toBialgHom
    (LocalGenericGroup O pi R0 R M0 Index I G D i).ideal

/-- The transported local generic ideal is exactly the ideal of the
constructed pullback of `H'`. -/
theorem transportedLocalGenericIdeal_eq (i : Index) :
    transportedLocalGenericIdeal O pi R0 R M0 Index I G D i =
      (ComponentGenericGroup O pi R0 R M0 Index I G i).ideal :=
  D.localGenericIdeal_eq i

/-- The coordinate algebra of the local closure `H_i'`, now over the correct
component base `R/I_i`.  Its `CommRing`, `Algebra (R/I_i)`, Hopf-algebra, and
finite-type instances are inherited from the represented affine group; no
parallel coordinate-algebra carrier or compatibility field is supplied. -/
abbrev LocalCoordinateAlgebra (i : Index) : Type u :=
  (D.HLocal i).toAffineGroup.Coord

end ComponentAE3Groups

end VasiuICM
