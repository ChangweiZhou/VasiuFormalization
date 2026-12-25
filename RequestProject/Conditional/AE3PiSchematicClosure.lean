import RequestProject.Concrete.PiLocalizedFibre
import RequestProject.Conditional.AE3PiLocalizationBase

set_option backward.isDefEq.respectTransparency false

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000

/-!
# The `π`-localized schematic-closure layer of Vasiu §4.3.6(3)

This module is the **§4.3.6(3)** closure architecture.  It is the exact
counterpart of the §4.3.7(3) fraction-field architecture of
`RequestProject/Open/FlatSchematicClosureTarget.lean`, and the two must not be
confused:

| layer | base | generic object | file |
|---|---|---|---|
| §4.3.7(3) | an **integral domain** `A` | `F = Frac(A)` | `Open/FlatSchematicClosureTarget.lean` |
| §4.3.6(3) | the **reduced** local ring `R` | `R[1/π]` | this file |

In §4.3.6(3) the ring `R` is the strict henselization of the noetherian
*integral* local `O`-algebra `R₀`; `R` itself is only **reduced** — it generally
has several minimal primes, which is precisely what the chart ideals `I_i`
describe — and therefore has **no fraction field at all**.  The source's
"generic" objects at this point are obtained by inverting the uniformizer `π` of
the discrete valuation ring `O`:

```text
H₀' lives over R₀[1/π];      H' is its pullback to R[1/π].
```

Accordingly nothing in this file assumes `IsDomain R`, `Field K` or
`IsFractionRing R K`, and the generic fibre used here is the *base change along
`R → R[1/π]`* — never `AffineGroupHopf.genericFibre`.

Contents:

* `PiGenericFibreSubgroupData` — the input datum: the `O`-algebra `R` with the
  uniformizer acting as a non-zero-divisor, the ambient affine group over `R`,
  and a Hopf ideal of the coordinate algebra of the **constructed** `π`-localized
  fibre `ambient ×_R R[1/π]`;
* the contracted ideal `I = O(G_R) ∩ J` (the schematic closure) with the
  recovery theorem `map_contractedIdeal_eq`, the counit and antipode conditions,
  and the minimality theorem `eq_contractedIdeal_of_flat`;
* the two closure layers `PiContractedClosureData` and
  `PiFlatClosureGroupData`, together with a proof that flatness of the closure
  and generic subgroup derives the coideal condition, and anti-vacuity
  witnesses.

`H₀' → H'` itself — the actual construction of `H'` as the base change of a
group over `R₀[1/π]` — is **not** in this file; that is the next round's work.
What is fixed here is only the *base* over which the §4.3.6(3) generic objects
live.
-/

namespace VasiuICM

universe u v

open TensorProduct nonZeroDivisors

/-- **The input datum of Vasiu §4.3.6(3)'s schematic-closure construction.**

The `π`-localized analogue of `VasiuICM.GenericFibreSubgroupData`.  The base `R`
is a noetherian **reduced** local `O`-algebra — *not* a domain — and the generic
object lives over `R[1/π] = R0PiLocalization`-style `Localization.Away`, the
canonical construction of `RequestProject/Conditional/AE3PiLocalizationBase.lean`.

The only arithmetic hypothesis is that the image of the uniformizer is a
non-zero-divisor of `R`; in the source situation this is a *theorem*, not an
extra assumption, because `R` is faithfully flat over the discrete valuation
ring `O` (see
`VasiuICM.PiLocalizationBase.pi_mem_nonZeroDivisors_of_flat`). -/
structure PiGenericFibreSubgroupData where
  /-- The discrete valuation ring `O` of Vasiu §4.3.4 (only its ring structure
  and the chosen element `π` are needed for the localization itself). -/
  O : Type u
  [commRingO : CommRing O]
  /-- The uniformizer `π ∈ O`. -/
  π : O
  /-- The base of §4.3.6(3): reduced, noetherian — and deliberately **not** an
  integral domain. -/
  R : Type u
  [commRingR : CommRing R]
  [algebraOR : Algebra O R]
  [reducedR : IsReduced R]
  [noetherianR : IsNoetherianRing R]
  /-- The image of the uniformizer is a non-zero-divisor of `R`.  Derivable from
  flatness of `R` over `O`; see `PiLocalizationBase.pi_mem_nonZeroDivisors_of_flat`. -/
  pi_mem_nonZeroDivisors : algebraMap O R π ∈ nonZeroDivisors R
  /-- The ambient affine group over the base. -/
  ambient : AffineGroupHopf.{u, v} R
  /-- The Hopf ideal of `O(G_{R[1/π]})` cutting out the `π`-localized subgroup,
  where `G_{R[1/π]}` is the *constructed* base change `ambient ×_R R[1/π]`. -/
  genericIdeal : HopfIdeal (PiLocalizationBase.RPiLocalization O π R)
    (ambient.baseChange (PiLocalizationBase.RPiLocalization O π R)).Coord

namespace PiGenericFibreSubgroupData

/-- Construct the π-localized schematic-closure input directly from the
source's flatness hypothesis.  In particular, regularity of the image of `π`
is proved by flat base change and is not caller-supplied data. -/
noncomputable def ofFlat
    (O : Type u) [CommRing O] [IsDomain O] (π : O) (hπ : π ≠ 0)
    (R : Type u) [CommRing R] [Algebra O R] [IsReduced R]
    [IsNoetherianRing R] [Module.Flat O R]
    (ambient : AffineGroupHopf.{u, v} R)
    (genericIdeal : HopfIdeal (PiLocalizationBase.RPiLocalization O π R)
      (ambient.baseChange (PiLocalizationBase.RPiLocalization O π R)).Coord) :
    PiGenericFibreSubgroupData.{u, v} where
  O := O
  π := π
  R := R
  pi_mem_nonZeroDivisors :=
    PiLocalizationBase.pi_mem_nonZeroDivisors_of_flat hπ R
  ambient := ambient
  genericIdeal := genericIdeal

attribute [instance] commRingO commRingR algebraOR reducedR noetherianR

variable (D : PiGenericFibreSubgroupData.{u, v})

/-- **`R[1/π]`**, the source's generic base of §4.3.6(3).  It is the canonical
`Localization.Away (algebraMap O R π)` of the base spine, and it is *not* a
fraction field: `R` has none. -/
noncomputable abbrev piBase : Type u := PiLocalizationBase.RPiLocalization D.O D.π D.R

/-- The localizing submonoid `{1, π, π², …} ⊆ R`. -/
noncomputable abbrev piPowers : Submonoid D.R :=
  Submonoid.powers (algebraMap D.O D.R D.π)

/-- `R[1/π]` is the localization of `R` at the powers of `π`. -/
theorem isLocalization_piBase : IsLocalization D.piPowers D.piBase := inferInstance

/-- The powers of the uniformizer are non-zero-divisors. -/
theorem piPowers_le_nonZeroDivisors : D.piPowers ≤ nonZeroDivisors D.R :=
  Submonoid.powers_le.mpr D.pi_mem_nonZeroDivisors

/-- **`R → R[1/π]` is injective.**  This replaces the fraction-field layer's use
of `IsFractionRing.injective`, and it is where the non-zero-divisor hypothesis
on the uniformizer is used. -/
theorem algebraMap_piBase_injective : Function.Injective (algebraMap D.R D.piBase) :=
  IsLocalization.injective _ D.piPowers_le_nonZeroDivisors

/-- **The `π`-localized fibre `G_{R[1/π]}` as an actual affine group.**  It is
the base change `ambient ×_R R[1/π]`, never `AffineGroupHopf.genericFibre`. -/
noncomputable abbrev piGenericGroup : AffineGroupHopf.{u, max u v} D.piBase :=
  D.ambient.baseChange D.piBase

/-- **The comparison map `O(G_R) → O(G_{R[1/π]})`**, the canonical base-change
map `a ↦ 1 ⊗ a`. -/
noncomputable abbrev toPiGeneric : D.ambient.Coord →ₐ[D.R] D.piGenericGroup.Coord :=
  D.ambient.toBaseChange D.piBase

/-- The comparison map is compatible with the counits. -/
theorem counit_toPiGeneric (a : D.ambient.Coord) :
    Coalgebra.counit (R := D.piBase) (D.toPiGeneric a)
      = algebraMap D.R D.piBase (Coalgebra.counit (R := D.R) a) :=
  D.ambient.counit_toBaseChange D.piBase a

/-- The comparison map is compatible with the antipodes. -/
theorem antipode_toPiGeneric (a : D.ambient.Coord) :
    HopfAlgebra.antipode D.piBase (D.toPiGeneric a)
      = D.toPiGeneric (HopfAlgebra.antipode D.R a) :=
  D.ambient.antipode_toBaseChange D.piBase a

/-- **The contracted ideal `I = O(G_R) ∩ J`**: the schematic closure of the
`π`-localized subgroup, as an ordinary ideal.  As in the fraction-field layer it
is deliberately not packaged as a `HopfIdeal`: the coideal condition is exactly
what does not descend without an exactness input. -/
noncomputable def contractedIdeal : Ideal D.ambient.Coord :=
  Ideal.comap D.toPiGeneric D.genericIdeal.toIdeal

theorem mem_contractedIdeal {a : D.ambient.Coord} :
    a ∈ D.contractedIdeal ↔ D.toPiGeneric a ∈ D.genericIdeal.toIdeal := Iff.rfl

/-- The coordinate algebra of the schematic closure, as a plain `R`-algebra. -/
noncomputable abbrev closureQuotient : Type v := D.ambient.Coord ⧸ D.contractedIdeal

/-- The extension of the contracted ideal back to the `π`-localized fibre is
contained in the given ideal; the reverse inclusion is
`map_contractedIdeal_eq`. -/
theorem map_contractedIdeal_le :
    Ideal.map D.toPiGeneric D.contractedIdeal ≤ D.genericIdeal.toIdeal :=
  Ideal.map_comap_le

/-- **Generic-fibre recovery in the `π`-localized setting: `I·O(G_{R[1/π]}) = J`.**

The schematic closure has exactly the prescribed `π`-localized fibre.  It is the
extension–contraction identity for the localization `R → R[1/π]`, proved in
`VasiuICM.PiLocalizedFibre.map_comap_eq` — the localization-at-a-submonoid
theorem, not the fraction-field one. -/
theorem map_contractedIdeal_eq :
    Ideal.map D.toPiGeneric D.contractedIdeal = D.genericIdeal.toIdeal :=
  PiLocalizedFibre.map_comap_eq D.piPowers D.piBase D.ambient.Coord D.genericIdeal.toIdeal

/-- **The counit condition contracts formally.**  It needs only injectivity of
`R → R[1/π]`, i.e. regularity of the uniformizer — no exactness or flatness. -/
theorem counit_eq_zero_of_mem_contractedIdeal (a : D.ambient.Coord)
    (ha : a ∈ D.contractedIdeal) : Coalgebra.counit (R := D.R) a = 0 := by
  have h := D.genericIdeal.counit_zero _ ha
  erw [D.counit_toPiGeneric] at h
  apply D.algebraMap_piBase_injective
  rw [h, map_zero]

/-- **The antipode condition contracts formally**: naturality of the antipode
along the comparison map. -/
theorem antipode_mem_contractedIdeal (a : D.ambient.Coord)
    (ha : a ∈ D.contractedIdeal) :
    HopfAlgebra.antipode D.R a ∈ D.contractedIdeal := by
  have h := D.genericIdeal.antipode_mem _ ha
  erw [D.antipode_toPiGeneric] at h
  exact h

/-- **The contracted ideal is saturated with respect to the uniformizer**, i.e.
`O(G_R)/I` has no `π`-torsion. -/
theorem smul_mem_contractedIdeal_iff (s : D.piPowers) (a : D.ambient.Coord) :
    (s : D.R) • a ∈ D.contractedIdeal ↔ a ∈ D.contractedIdeal := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units (M := D.piPowers) D.piBase s
  have hsmul : D.toPiGeneric ((s : D.R) • a)
      = algebraMap D.piBase D.piGenericGroup.Coord (algebraMap D.R D.piBase (s : D.R))
        * D.toPiGeneric a := by
    rw [map_smul, Algebra.smul_def,
      IsScalarTower.algebraMap_apply D.R D.piBase D.piGenericGroup.Coord]
  constructor
  · intro h
    rw [mem_contractedIdeal, hsmul, ← hu] at h
    have hinvmem :
        algebraMap D.piBase D.piGenericGroup.Coord ((u⁻¹ : (D.piBase)ˣ) : D.piBase)
          * (algebraMap D.piBase D.piGenericGroup.Coord ((u : (D.piBase)ˣ) : D.piBase)
            * D.toPiGeneric a) ∈ D.genericIdeal.toIdeal := Ideal.mul_mem_left _ _ h
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hinvmem
    exact hinvmem
  · intro h
    rw [mem_contractedIdeal, hsmul]
    exact Ideal.mul_mem_left _ _ h

/-- **Schematic-closure minimality in the `π`-localized setting.**

If `I'` is any ideal of `O(G_R)` with the same `π`-localized fibre and `R`-flat
quotient, then `I'` is the contraction `I`. -/
theorem eq_contractedIdeal_of_flat (I' : Ideal D.ambient.Coord)
    [Module.Flat D.R (D.ambient.Coord ⧸ I')]
    (hgen : Ideal.map D.toPiGeneric I' = D.genericIdeal.toIdeal) :
    I' = D.contractedIdeal := by
  have hsat : ∀ (s : D.piPowers) (a : D.ambient.Coord), (s : D.R) • a ∈ I' → a ∈ I' :=
    PiLocalizedFibre.saturated_of_flat_quotient D.ambient.Coord
      D.piPowers_le_nonZeroDivisors I'
  have hcm := PiLocalizedFibre.comap_map_eq_of_saturated D.piPowers D.piBase
    D.ambient.Coord I' hsat
  rw [contractedIdeal, ← hgen]
  exact hcm.symm

/-- The induced map of quotients `O(G_R)/I → O(G_{R[1/π]})/J`. -/
noncomputable def closureQuotientMap :
    D.closureQuotient →+* (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
  Ideal.quotientMap D.genericIdeal.toIdeal
    (D.toPiGeneric : D.ambient.Coord →+* D.piGenericGroup.Coord) le_rfl

/-- **The closure quotient injects into the `π`-localized quotient**, immediate
from `I = J ∩ O(G_R)`. -/
theorem closureQuotientMap_injective : Function.Injective D.closureQuotientMap :=
  Ideal.quotientMap_injective

/-- The quotient comparison as an `R`-algebra homomorphism. -/
noncomputable def closureQuotientMapAlgHom :
    D.closureQuotient →ₐ[D.R]
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal) where
  __ := D.closureQuotientMap
  commutes' r := by
    change (Ideal.Quotient.mk D.genericIdeal.toIdeal)
        (D.toPiGeneric (algebraMap D.R D.ambient.Coord r)) =
      (Ideal.Quotient.mk D.genericIdeal.toIdeal)
        (algebraMap D.R D.piGenericGroup.Coord r)
    exact congrArg (Ideal.Quotient.mk D.genericIdeal.toIdeal)
      (D.toPiGeneric.commutes r)

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 20000 in
/-- The actual localized quotient tensor comparison, checked on pure tensors. -/
theorem closure_tensor_compat (t : D.ambient.Coord ⊗[D.R] D.ambient.Coord) :
  let qK := D.genericIdeal.mkAlgHom
  let g : D.ambient.Coord →ₗ[D.R]
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
    (qK.restrictScalars D.R).toLinearMap ∘ₗ D.toPiGeneric.toLinearMap
  let Q := TensorProduct.map qK.toLinearMap qK.toLinearMap
  let E := IsLocalization.moduleTensorEquiv D.piPowers D.piBase
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal)
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal)
  let T := AlgebraTensorModule.tensorTensorTensorComm
    D.R D.piBase D.R D.piBase D.piBase D.piBase
    D.ambient.Coord D.ambient.Coord
  let G := TensorProduct.map g g
  let oneTensor : D.piBase ⊗[D.piBase] D.piBase :=
    (1 : D.piBase) ⊗ₜ[D.piBase] (1 : D.piBase)
  E (Q (T (oneTensor ⊗ₜ[D.R] t))) = G t := by
  dsimp only
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
  | tmul x y => rfl
  | add p q hp hq =>
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hp, hq]

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 20000 in
theorem closure_pi_comul_readback (a : D.ambient.Coord) :
  let T := AlgebraTensorModule.tensorTensorTensorComm
    D.R D.piBase D.R D.piBase D.piBase D.piBase
    D.ambient.Coord D.ambient.Coord
  let oneTensor : D.piBase ⊗[D.piBase] D.piBase :=
    (1 : D.piBase) ⊗ₜ[D.piBase] (1 : D.piBase)
  Coalgebra.comul (R := D.piBase) (D.toPiGeneric a) =
    T (oneTensor ⊗ₜ[D.R] Coalgebra.comul (R := D.R) a) := rfl

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 20000 in
theorem closure_tensor_generic_comul_zero (a : D.ambient.Coord) (ha : a ∈ D.contractedIdeal) :
  let qK := D.genericIdeal.mkAlgHom
  let g : D.ambient.Coord →ₗ[D.R]
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
    (qK.restrictScalars D.R).toLinearMap ∘ₗ D.toPiGeneric.toLinearMap
  TensorProduct.map g g (Coalgebra.comul (R := D.R) a) = 0 := by
  dsimp only
  let qK := D.genericIdeal.mkAlgHom
  let g : D.ambient.Coord →ₗ[D.R]
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
    (qK.restrictScalars D.R).toLinearMap ∘ₗ D.toPiGeneric.toLinearMap
  change TensorProduct.map g g (Coalgebra.comul (R := D.R) a) = 0
  have haK : D.toPiGeneric a ∈ D.genericIdeal.toIdeal :=
    (D.mem_contractedIdeal).mp ha
  let Q := TensorProduct.map qK.toLinearMap qK.toLinearMap
  have hzeroK : Q (Coalgebra.comul (R := D.piBase) (D.toPiGeneric a)) = 0 := by
    rw [← D.genericIdeal.comul_mk,
      D.genericIdeal.mkAlgHom_eq_zero haK, map_zero]
  let E := IsLocalization.moduleTensorEquiv D.piPowers D.piBase
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal)
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal)
  let T := AlgebraTensorModule.tensorTensorTensorComm
    D.R D.piBase D.R D.piBase D.piBase D.piBase
    D.ambient.Coord D.ambient.Coord
  let G := TensorProduct.map g g
  let oneTensor : D.piBase ⊗[D.piBase] D.piBase :=
    (1 : D.piBase) ⊗ₜ[D.piBase] (1 : D.piBase)
  calc
    G (Coalgebra.comul (R := D.R) a) =
        E (Q (T (oneTensor ⊗ₜ[D.R] Coalgebra.comul (R := D.R) a))) :=
      (D.closure_tensor_compat (Coalgebra.comul (R := D.R) a)).symm
    _ = E (Q (Coalgebra.comul (R := D.piBase) (D.toPiGeneric a))) :=
      congrArg (fun t => E (Q t)) (D.closure_pi_comul_readback a).symm
    _ = E 0 := congrArg E hzeroK
    _ = 0 := E.toLinearMap.map_zero

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 20000 in
/-- **Flatness descends the π-generic Hopf coideal condition.**

If the contracted quotient is flat over `R` and the prescribed generic
subgroup is flat over `R[1/π]`, the relevant tensor-square comparison is
injective.  The generic Hopf-ideal identity can therefore be checked after
inverting `π` and reflected back to `R`.

The second flatness hypothesis is automatic over a fraction field but not over
the ring `R[1/π]`; in Vasiu's application it is supplied by reductivity of
`H'`. -/
theorem closure_comul_stable_of_flat
    [Module.Flat D.R D.closureQuotient]
    [Module.Flat D.piBase
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal)] :
    ∀ a ∈ D.contractedIdeal,
      Coalgebra.comul (R := D.R) a ∈
        idealTensorSum D.R D.contractedIdeal := by
  intro a ha
  rw [mem_idealTensorSum_iff_map_quotient_eq_zero]
  let qR := Ideal.Quotient.mkₐ D.R D.contractedIdeal
  let qK := D.genericIdeal.mkAlgHom
  let f := D.closureQuotientMapAlgHom
  have hf : Function.Injective f := D.closureQuotientMap_injective
  letI : Module.Flat D.R D.piBase := IsLocalization.flat D.piBase D.piPowers
  letI : Module.Flat D.R
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
    Module.Flat.trans D.R D.piBase _
  have hff : Function.Injective
      (TensorProduct.map f.toLinearMap f.toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat _ _ hf hf
  apply hff
  simp only [map_zero]
  change (TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ
      TensorProduct.map qR.toLinearMap qR.toLinearMap)
      (Coalgebra.comul (R := D.R) a) = 0
  rw [← TensorProduct.map_comp]
  let g : D.ambient.Coord →ₗ[D.R]
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
    (qK.restrictScalars D.R).toLinearMap ∘ₗ D.toPiGeneric.toLinearMap
  have hcomp : f.toLinearMap ∘ₗ qR.toLinearMap = g := by
    ext x
    rfl
  rw [hcomp]
  exact D.closure_tensor_generic_comul_zero a ha

end PiGenericFibreSubgroupData

/-! ## The two closure layers

Coideal descent and flatness remain separately expressible, but the theorem
above constructs the coideal layer from flatness of the contracted quotient
and of the prescribed generic subgroup.
-/

/-- **Layer 1: coideal descent** for the `π`-localized closure.  Only the
comultiplication condition is a field; the counit and antipode conditions are
theorems of `PiGenericFibreSubgroupData`. -/
structure PiContractedClosureData (D : PiGenericFibreSubgroupData.{u, v}) : Prop where
  /-- The contracted ideal is a coideal. -/
  closure_comul_stable : ∀ a ∈ D.contractedIdeal,
    Coalgebra.comul (R := D.R) a ∈ idealTensorSum D.R D.contractedIdeal

/-- Construct the Hopf-closure layer from flatness of the integral and generic
coordinate rings. -/
noncomputable def PiGenericFibreSubgroupData.contractedClosureDataOfFlat
    (D : PiGenericFibreSubgroupData.{u, v})
    [Module.Flat D.R D.closureQuotient]
    [Module.Flat D.piBase
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal)] :
    PiContractedClosureData D where
  closure_comul_stable := D.closure_comul_stable_of_flat

namespace PiContractedClosureData

variable {D : PiGenericFibreSubgroupData.{u, v}} (h : PiContractedClosureData D)

/-- **The contracted ideal as an actual Hopf ideal.** -/
noncomputable def toHopfIdeal : HopfIdeal D.R D.ambient.Coord where
  toIdeal := D.contractedIdeal
  comul_mem := h.closure_comul_stable
  counit_zero := D.counit_eq_zero_of_mem_contractedIdeal
  antipode_mem := D.antipode_mem_contractedIdeal

/-- The schematic closure as an actual closed subgroup of the ambient affine
group. -/
noncomputable def toClosedSubgroup : D.ambient.ClosedSubgroup := ⟨h.toHopfIdeal⟩

/-- **The schematic closure as an actual affine group over `R`**, with
coordinate algebra `O(G_R)/I`. -/
noncomputable def closureGroup : AffineGroupHopf.{u, v} D.R :=
  h.toClosedSubgroup.toAffineGroup

@[simp]
theorem closureGroup_Coord : h.closureGroup.Coord = D.closureQuotient := rfl

end PiContractedClosureData

/-- **Layer 2: flatness** of the `π`-localized closure.  As in §4.3.7(3),
flatness is a separate requirement over these bases. -/
structure PiFlatClosureGroupData (D : PiGenericFibreSubgroupData.{u, v}) : Prop
    extends PiContractedClosureData D where
  /-- The closure is `R`-flat. -/
  closure_flat : Module.Flat D.R D.closureQuotient

/-- Build the complete π-localized flat-closure package from the two flatness
statements; coideal stability is now a theorem. -/
noncomputable def PiGenericFibreSubgroupData.flatClosureGroupDataOfFlat
    (D : PiGenericFibreSubgroupData.{u, v})
    (hclosure : Module.Flat D.R D.closureQuotient)
    (hgeneric : Module.Flat D.piBase
      (D.piGenericGroup.Coord ⧸ D.genericIdeal.toIdeal)) :
    PiFlatClosureGroupData D := by
  letI := hclosure
  letI := hgeneric
  exact
    { toPiContractedClosureData := D.contractedClosureDataOfFlat
      closure_flat := hclosure }

namespace PiFlatClosureGroupData

variable {D : PiGenericFibreSubgroupData.{u, v}} (h : PiFlatClosureGroupData D)

/-- The schematic closure as an affine group, for a flat closure datum. -/
noncomputable def closureGroup : AffineGroupHopf.{u, v} D.R :=
  h.toPiContractedClosureData.closureGroup

/-- **The flat closure is the unique flat closed subscheme with the prescribed
`π`-localized fibre.** -/
theorem unique_of_same_generic_fibre (I' : Ideal D.ambient.Coord)
    (hflat : Module.Flat D.R (D.ambient.Coord ⧸ I'))
    (hgen : Ideal.map D.toPiGeneric I' = D.genericIdeal.toIdeal) :
    I' = D.contractedIdeal :=
  letI := hflat
  D.eq_contractedIdeal_of_flat I' hgen

end PiFlatClosureGroupData

/-! ## Anti-vacuity -/

section TrivialInstance

variable (O : Type u) [CommRing O] (π : O) (R : Type u) [CommRing R] [Algebra O R]
  [IsReduced R] [IsNoetherianRing R]

/-- **The `π`-localized datum is inhabited**: the trivial affine group over `R`
with the zero Hopf ideal.  This is the easiest instance and exists only so that
`PiGenericFibreSubgroupData` is not a vacuous requirement type; in particular it
uses a *reduced, non-domain-valued* base, which the fraction-field datum
`trivialGenericFibreData` cannot. -/
noncomputable def trivialPiGenericFibreData
    (hπ : algebraMap O R π ∈ nonZeroDivisors R) :
    PiGenericFibreSubgroupData.{u, u} where
  O := O
  π := π
  R := R
  pi_mem_nonZeroDivisors := hπ
  ambient := AffineGroupHopf.trivial R
  genericIdeal := ⊥

/-- For the trivial datum the contraction of the zero ideal is zero: `R → R[1/π]`
is injective, so no torsion is created. -/
theorem trivialPiGenericFibreData_contractedIdeal
    (hπ : algebraMap O R π ∈ nonZeroDivisors R) :
    (trivialPiGenericFibreData O π R hπ).contractedIdeal = ⊥ := by
  set D := trivialPiGenericFibreData O π R hπ with hD
  refine le_antisymm (fun a ha => ?_) bot_le
  have h0 : D.toPiGeneric a = 0 := Ideal.mem_bot.1 ha
  have h1 : ((1 : D.piBase) ⊗ₜ[D.R] a : D.piBase ⊗[D.R] D.ambient.Coord) = 0 := h0
  obtain ⟨s, hs⟩ :=
    (PiLocalizedFibre.one_tmul_eq_zero_iff D.piPowers D.piBase D.ambient.Coord (a := a)).1 h1
  have hs0 : (s : D.R) ∈ nonZeroDivisors D.R := D.piPowers_le_nonZeroDivisors s.2
  have key : ∀ r b : R, r ∈ nonZeroDivisors R → r • b = 0 → b = 0 := by
    intro r b hr hrb
    rw [smul_eq_mul] at hrb
    exact (mem_nonZeroDivisors_iff.1 hr).1 b hrb
  exact Ideal.mem_bot.2 (key (s : D.R) a hs0 hs)

/-- **The coideal-descent layer is inhabited** (for the trivial datum only). -/
theorem trivialPiContractedClosureData
    (hπ : algebraMap O R π ∈ nonZeroDivisors R) :
    PiContractedClosureData (trivialPiGenericFibreData O π R hπ) where
  closure_comul_stable := by
    intro a ha
    rw [trivialPiGenericFibreData_contractedIdeal, Ideal.mem_bot] at ha
    subst ha
    simp

/-- **The flat-closure layer is inhabited** (for the trivial datum only). -/
theorem trivialPiFlatClosureGroupData
    (hπ : algebraMap O R π ∈ nonZeroDivisors R) :
    PiFlatClosureGroupData (trivialPiGenericFibreData O π R hπ) where
  toPiContractedClosureData := trivialPiContractedClosureData O π R hπ
  closure_flat := by
    show Module.Flat R (R ⧸ (trivialPiGenericFibreData O π R hπ).contractedIdeal)
    exact Module.Flat.of_linearEquiv
      (Submodule.quotEquivOfEqBot (R := R) (M := R) _
        (trivialPiGenericFibreData_contractedIdeal O π R hπ))

end TrivialInstance

end VasiuICM

#print axioms VasiuICM.PiGenericFibreSubgroupData.closure_comul_stable_of_flat
#print axioms VasiuICM.PiGenericFibreSubgroupData.flatClosureGroupDataOfFlat
#print axioms VasiuICM.PiFlatClosureGroupData.unique_of_same_generic_fibre
