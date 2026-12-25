import RequestProject.Concrete.GenericFibreLocalization
import Mathlib.RingTheory.Flat.TorsionFree

set_option backward.isDefEq.respectTransparency false

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000

/-!
# Integral fraction-field schematic closure — Vasiu §4.3.7(3)

This file implements the general integral-domain fraction-field closure
criterion of Vasiu §4.3.7(3).  It is a standalone library, not the generic
object layer of corrected AE.3 §4.3.6(3): the latter works over a reduced,
possibly reducible base and uses π-localizations.  The accompanying prose is
`AE3_FLAT_SCHEMATIC_CLOSURE_TARGET.md`, the error it repairs is recorded in
`SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md`, and the present retyping is
reported in `FLAT_SCHEMATIC_CLOSURE_TARGET_RETYPE_REPORT.md`.

## What the source actually says

Vasiu, `arXiv-math0307098v1`, §4.3.7(3) warns explicitly that

```text
the Zariski closure of a generic-fibre subgroup is not always a group
subscheme;
flatness of the closure is a separate requirement;
to prove reductivity one must prove (a) flatness and (b) reductivity of
fibres.
```

In particular the closure is **not** automatically flat, and — the point an
earlier feasibility report got wrong — `R`-torsion-freeness of the quotient does
**not** imply `R`-flatness over the noetherian local bases of §4.3.6–4.3.7.

## The generic fibre is now a construction, not a datum

The input datum `GenericFibreSubgroupData` carries only

```text
R, K, ambient : AffineGroupHopf R, genericIdeal : HopfIdeal K O(G_K).
```

The generic fibre `G_K`, its coordinate algebra `O(G_K)`, the comparison map
`O(G_R) → O(G_K)` and the counit/antipode compatibilities are **derived** from
`AffineGroupHopf.genericFibre`, i.e. from the actual base change
`O(G_K) = K ⊗[R] O(G_R)` built in
`RequestProject/Concrete/AffineGroupBaseChange.lean`.  Nothing about the generic
fibre is caller-supplied any more.

## What is proved here

For the contraction `I := O(G_R) ∩ J` the following are **theorems**, not
fields:

* `ε(I) = 0` — `counit_eq_zero_of_mem_contractedIdeal`;
* `S(I) ⊆ I` — `antipode_mem_contractedIdeal`;
* `O(G_R)/I` is `R`-torsion-free — `smul_mem_contractedIdeal_iff`;
* `O(G_R)/I ↪ O(G_K)/J` — `closureQuotientMap_injective`;
* `O(G_K)/J` is the localization of `O(G_R)/I` —
  `closureQuotientMap_isLocalization`;
* **generic-fibre recovery** `I·O(G_K) = J` — `map_contractedIdeal_eq`, from the
  localization identity of
  `RequestProject/Concrete/GenericFibreLocalization.lean`;
* **minimality** — `eq_contractedIdeal_of_flat`: any ideal `I'` with the same
  generic fibre and `R`-flat quotient equals `I`.
* **coideal descent under flatness** — `closure_comul_stable_of_flat`.
* over a Dedekind domain (hence over a DVR), the contracted quotient is
  automatically flat and therefore defines the flat schematic closure group.

## What is *not* proved here, and must not be assumed

Without a flatness/exactness hypothesis, the coideal condition

```text
Δ_R(I) ⊆ I ⊗ O(G_R) + O(G_R) ⊗ I
```

does **not** follow formally from `Δ_K(J) ⊆ J ⊗ O(G_K) + O(G_K) ⊗ J`.
The theorem `closure_comul_stable_of_flat` supplies the required exactness once
the quotient is flat.  Thus the genuinely open source inputs over a general
noetherian base are flatness of the closure and reductivity of its closed
fibres.  The intermediate `ContractedClosureData` structure is retained as a
useful standalone interface, but it is automatically constructed from
flatness:

```text
ContractedClosureData   -- standalone coideal interface
FlatClosureGroupData    -- R-flatness, which derives the coideal condition
ReductiveClosureTarget  -- + fibre reductivity (closure_fibre_reductive)
```

Reductivity is still an *external* predicate, because the project has no
definition of a reductive group scheme; but it is now a predicate of an actual
`AffineGroupHopf (R ⧸ m)` — the base change of the actual closure group to the
residue field — rather than of a raw `Type`.
-/

namespace VasiuICM

universe u v

open TensorProduct nonZeroDivisors

/-! ## The generic-fibre input -/

/-- **The input datum of Vasiu's schematic-closure construction.**

`R` is a noetherian integral base with fraction field `K`, exactly the setting
of Vasiu §4.3.7(3).  It must not be instantiated with the reduced
strict-henselian ring called `R` in §4.3.6(3).  `ambient` is
the ambient affine group over `R`, and `genericIdeal` is the Hopf ideal of the
coordinate algebra of the **constructed** generic fibre
`ambient.genericFibre K = ambient ×_R K` describing the generic-fibre subgroup.

Compare the previous version of this datum, which additionally supplied
`genericCoord`, `toGeneric`, `counit_toGeneric` and `antipode_toGeneric`.  All
four are now derived; see `toGeneric`, `counit_toGeneric`,
`antipode_toGeneric`. -/
structure GenericFibreSubgroupData where
  /-- The integral base ring. -/
  R : Type u
  [commRingR : CommRing R]
  [domainR : IsDomain R]
  [noetherianR : IsNoetherianRing R]
  /-- The fraction field of the base. -/
  K : Type u
  [fieldK : Field K]
  [algebraRK : Algebra R K]
  [fractionRingRK : IsFractionRing R K]
  /-- The ambient affine group over the base. -/
  ambient : AffineGroupHopf.{u, v} R
  /-- The Hopf ideal of `O(G_K)` cutting out the generic-fibre subgroup, where
  `G_K` is the *constructed* generic fibre `ambient.genericFibre K`. -/
  genericIdeal : HopfIdeal K (ambient.genericFibre K).Coord

namespace GenericFibreSubgroupData

attribute [instance] commRingR domainR noetherianR fieldK algebraRK fractionRingRK

variable (D : GenericFibreSubgroupData.{u, v})

/-- **The generic fibre `G_K` as an actual affine group over `K`.**

This is the base change `ambient ×_R K` of
`RequestProject/Concrete/AffineGroupBaseChange.lean`, not a supplied Hopf
algebra. -/
noncomputable abbrev genericGroup : AffineGroupHopf.{u, max u v} D.K :=
  D.ambient.genericFibre D.K

/-- **The comparison map `O(G_R) → O(G_K)`**, derived as the canonical
base-change map `a ↦ 1 ⊗ a`. -/
noncomputable abbrev toGeneric : D.ambient.Coord →ₐ[D.R] D.genericGroup.Coord :=
  D.ambient.toGenericFibre D.K

/-- **The comparison map is compatible with the counits.**  Formerly a field of
the datum; now a theorem about the actual base change. -/
theorem counit_toGeneric (a : D.ambient.Coord) :
    Coalgebra.counit (R := D.K) (D.toGeneric a)
      = algebraMap D.R D.K (Coalgebra.counit (R := D.R) a) :=
  D.ambient.counit_toBaseChange D.K a

/-- **The comparison map is compatible with the antipodes.**  Formerly a field
of the datum; now a theorem about the actual base change. -/
theorem antipode_toGeneric (a : D.ambient.Coord) :
    HopfAlgebra.antipode D.K (D.toGeneric a) = D.toGeneric (HopfAlgebra.antipode D.R a) :=
  D.ambient.antipode_toBaseChange D.K a

/-- **The contracted ideal `I = O(G_R) ∩ J`.**

This is an *ordinary* ideal.  It is deliberately not packaged as a
`VasiuICM.HopfIdeal`: the coideal condition is precisely the statement that does
not descend without an exactness input. -/
noncomputable def contractedIdeal : Ideal D.ambient.Coord :=
  Ideal.comap D.toGeneric D.genericIdeal.toIdeal

theorem mem_contractedIdeal {a : D.ambient.Coord} :
    a ∈ D.contractedIdeal ↔ D.toGeneric a ∈ D.genericIdeal.toIdeal := Iff.rfl

/-- The quotient of the ambient coordinate algebra by the contracted ideal: the
coordinate algebra of the schematic closure, as a plain `R`-algebra. -/
noncomputable abbrev closureQuotient : Type v := D.ambient.Coord ⧸ D.contractedIdeal

/-! ### What is unconditionally true -/

/-- The extension of the contracted ideal back to the generic fibre is contained
in the generic ideal.  The reverse inclusion is `map_contractedIdeal_eq`. -/
theorem map_contractedIdeal_le :
    Ideal.map D.toGeneric D.contractedIdeal ≤ D.genericIdeal.toIdeal :=
  Ideal.map_comap_le

/-- **Generic-fibre recovery.**

`I·O(G_K) = J`: the schematic closure has exactly the prescribed generic fibre.

This was a field (`closure_generic_fibre`) of the previous open target.  Now
that `O(G_K)` is the actual base change `K ⊗[R] O(G_R)`, it is the standard
extension–contraction identity for a localization, proved in
`VasiuICM.GenericFibreLocalization.map_comap_eq`. -/
theorem map_contractedIdeal_eq :
    Ideal.map D.toGeneric D.contractedIdeal = D.genericIdeal.toIdeal :=
  GenericFibreLocalization.map_comap_eq (R := D.R) D.K D.ambient.Coord D.genericIdeal.toIdeal

/-- **The counit condition contracts formally.**  It needs only injectivity of
`R → K`, no exactness or flatness. -/
theorem counit_eq_zero_of_mem_contractedIdeal (a : D.ambient.Coord)
    (ha : a ∈ D.contractedIdeal) : Coalgebra.counit (R := D.R) a = 0 := by
  have h := D.genericIdeal.counit_zero _ ha
  erw [D.counit_toGeneric] at h
  have hinj : Function.Injective (algebraMap D.R D.K) := IsFractionRing.injective D.R D.K
  apply hinj
  rw [h, map_zero]

/-- **The antipode condition contracts formally.**  It is naturality of the
antipode along the comparison map, again with no exactness input. -/
theorem antipode_mem_contractedIdeal (a : D.ambient.Coord)
    (ha : a ∈ D.contractedIdeal) :
    HopfAlgebra.antipode D.R a ∈ D.contractedIdeal := by
  have h := D.genericIdeal.antipode_mem _ ha
  erw [D.antipode_toGeneric] at h
  exact h

/-- **The contracted ideal is saturated with respect to nonzero scalars**, i.e.
`O(G_R)/I` is `R`-torsion-free.

This is the statement the earlier feasibility report mistakenly upgraded to
flatness.  Torsion-freeness implies flatness over a Prüfer domain (in particular
over a PID or a DVR), but **not** over the general noetherian bases of Vasiu
§4.3.6–4.3.7. -/
theorem smul_mem_contractedIdeal_iff {r : D.R} (hr : r ≠ 0) (a : D.ambient.Coord) :
    r • a ∈ D.contractedIdeal ↔ a ∈ D.contractedIdeal := by
  have hinj : Function.Injective (algebraMap D.R D.K) := IsFractionRing.injective D.R D.K
  have hu : algebraMap D.R D.K r ≠ 0 := fun hcon => hr (hinj (by rw [hcon, map_zero]))
  have hsmul : D.toGeneric (r • a)
      = algebraMap D.K D.genericGroup.Coord (algebraMap D.R D.K r) * D.toGeneric a := by
    rw [map_smul, Algebra.smul_def,
      IsScalarTower.algebraMap_apply D.R D.K D.genericGroup.Coord]
  constructor
  · intro h
    rw [mem_contractedIdeal, hsmul] at h
    have hinvmem :
        algebraMap D.K D.genericGroup.Coord (algebraMap D.R D.K r)⁻¹
          * (algebraMap D.K D.genericGroup.Coord (algebraMap D.R D.K r) * D.toGeneric a)
          ∈ D.genericIdeal.toIdeal := Ideal.mul_mem_left _ _ h
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul] at hinvmem
    exact hinvmem
  · intro h
    rw [mem_contractedIdeal, hsmul]
    exact Ideal.mul_mem_left _ _ h

/-- **Schematic-closure minimality.**

If `I'` is any ideal of `O(G_R)` with the *same* generic fibre and `R`-flat
quotient, then `I'` is the contraction `I`.

This was a field (`closure_minimal`) of the previous open target.  The proof is
the intended one: flatness of `O(G_R)/I'` makes `I'` saturated with respect to
nonzero divisors of `R` (`GenericFibreLocalization.saturated_of_flat_quotient`),
and a saturated ideal is recovered from its extension
(`GenericFibreLocalization.comap_map_eq_of_saturated`). -/
theorem eq_contractedIdeal_of_flat (I' : Ideal D.ambient.Coord)
    [Module.Flat D.R (D.ambient.Coord ⧸ I')]
    (hgen : Ideal.map D.toGeneric I' = D.genericIdeal.toIdeal) :
    I' = D.contractedIdeal := by
  have hsat : ∀ (r : (D.R)⁰) (a : D.ambient.Coord), (r : D.R) • a ∈ I' → a ∈ I' :=
    GenericFibreLocalization.saturated_of_flat_quotient (R := D.R) D.ambient.Coord I'
  have hcm := GenericFibreLocalization.comap_map_eq_of_saturated
    (R := D.R) D.K D.ambient.Coord I' hsat
  rw [contractedIdeal, ← hgen]
  exact hcm.symm

/-- The induced map of quotients `O(G_R)/I → O(G_K)/J`. -/
noncomputable def closureQuotientMap :
    D.closureQuotient →+* (D.genericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
  Ideal.quotientMap D.genericIdeal.toIdeal
    (D.toGeneric : D.ambient.Coord →+* D.genericGroup.Coord) le_rfl

/-- **The closure quotient injects into the generic quotient.**  This is
immediate from `I = J ∩ O(G_R)`. -/
theorem closureQuotientMap_injective : Function.Injective D.closureQuotientMap :=
  Ideal.quotientMap_injective

/-- The quotient comparison as an `R`-algebra homomorphism. -/
noncomputable def closureQuotientMapAlgHom :
    D.closureQuotient →ₐ[D.R]
      (D.genericGroup.Coord ⧸ D.genericIdeal.toIdeal) where
  __ := D.closureQuotientMap
  commutes' r := by
    change (Ideal.Quotient.mk D.genericIdeal.toIdeal)
        (D.toGeneric (algebraMap D.R D.ambient.Coord r)) =
      (Ideal.Quotient.mk D.genericIdeal.toIdeal)
        (algebraMap D.R D.genericGroup.Coord r)
    exact congrArg (Ideal.Quotient.mk D.genericIdeal.toIdeal) (D.toGeneric.commutes r)

/-- **The generic quotient is the localization of the contracted quotient.**

After giving `O(G_K)/J` its evident algebra structure over `O(G_R)/I`, the
map `closureQuotientMap` localizes at the images of the nonzero scalars of
`R`.  This packages the exact generic-fibre compatibility needed for descent
arguments on the quotient, rather than merely recording an injective map. -/
theorem closureQuotientMap_isLocalization :
    letI : Algebra D.closureQuotient
        (D.genericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
      D.closureQuotientMap.toAlgebra
    IsLocalization
      (Submonoid.map (Ideal.Quotient.mk D.contractedIdeal)
        (Algebra.algebraMapSubmonoid D.ambient.Coord (D.R)⁰))
      (D.genericGroup.Coord ⧸ D.genericIdeal.toIdeal) := by
  letI : Algebra D.closureQuotient
      (D.genericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
    D.closureQuotientMap.toAlgebra
  let M : Submonoid D.ambient.Coord :=
    Algebra.algebraMapSubmonoid D.ambient.Coord (D.R)⁰
  letI : Algebra D.ambient.Coord D.genericGroup.Coord :=
    Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization M D.genericGroup.Coord :=
    IsLocalization.tensorRight D.K (D.R)⁰
  apply IsLocalization.of_surjective M D.genericGroup.Coord
    (Ideal.Quotient.mk D.contractedIdeal)
    Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk D.genericIdeal.toIdeal)
    Ideal.Quotient.mk_surjective
  · ext a
    rfl
  · simp only [Ideal.mk_ker]
    change D.genericIdeal.toIdeal ≤ Ideal.map D.toGeneric D.contractedIdeal
    rw [D.map_contractedIdeal_eq]

/-- **The contracted closure quotient is torsion-free over the base domain.**

This is the module-level form of `smul_mem_contractedIdeal_iff`.  It is useful
over one-dimensional arithmetic bases because torsion-freeness then upgrades
to flatness (see `closureQuotient_flat_of_isDedekindDomain` below). -/
theorem closureQuotient_isTorsionFree :
    Module.IsTorsionFree D.R D.closureQuotient := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r q hrq
  by_cases hr : r = 0
  · exact Or.inl hr
  · refine Or.inr ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (D.smul_mem_contractedIdeal_iff hr a).mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa using! hrq

/-- **Over a Dedekind domain, the contracted closure is automatically flat.**

The general noetherian closure problem genuinely needs a separate flatness
argument.  Over a Dedekind domain (in particular over a DVR), however, a module
is flat exactly when it is torsion-free, so the contraction construction itself
supplies flatness. -/
theorem closureQuotient_flat_of_isDedekindDomain [IsDedekindDomain D.R] :
    Module.Flat D.R D.closureQuotient := by
  letI : Module.IsTorsionFree D.R D.closureQuotient := D.closureQuotient_isTorsionFree
  infer_instance

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 20000 in
/-- **Flatness descends the generic Hopf coideal condition.**

If the contracted quotient is flat over `R`, then its tensor square is
torsion-free.  The generic Hopf-ideal identity can therefore be checked after
passing to the fraction field and reflected back to `R`.  Consequently the
contracted ideal is a coideal; this is the exactness step required in the
schematic-closure construction. -/
theorem closure_comul_stable_of_flat [Module.Flat D.R D.closureQuotient] :
    ∀ a ∈ D.contractedIdeal,
      Coalgebra.comul (R := D.R) a ∈ idealTensorSum D.R D.contractedIdeal := by
  intro a ha
  rw [mem_idealTensorSum_iff_map_quotient_eq_zero]
  let qR := Ideal.Quotient.mkₐ D.R D.contractedIdeal
  let qK := D.genericIdeal.mkAlgHom
  let f := D.closureQuotientMapAlgHom
  have hf : Function.Injective f := D.closureQuotientMap_injective
  letI : Module.Flat D.R D.K := IsLocalization.flat D.K (D.R)⁰
  letI : Module.Flat D.R
      (D.genericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
    Module.Flat.trans D.R D.K _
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
      (D.genericGroup.Coord ⧸ D.genericIdeal.toIdeal) :=
    (qK.restrictScalars D.R).toLinearMap ∘ₗ D.toGeneric.toLinearMap
  have hcomp : f.toLinearMap ∘ₗ qR.toLinearMap = g := by
    ext x
    rfl
  rw [hcomp]
  have haK : D.toGeneric a ∈ D.genericIdeal.toIdeal :=
    (D.mem_contractedIdeal).mp ha
  have hzeroK : TensorProduct.map qK.toLinearMap qK.toLinearMap
      (Coalgebra.comul (R := D.K) (D.toGeneric a)) = 0 := by
    rw [← D.genericIdeal.comul_mk, D.genericIdeal.mkAlgHom_eq_zero haK, map_zero]
  let E := IsLocalization.moduleTensorEquiv (D.R)⁰ D.K
      (D.genericGroup.Coord ⧸ D.genericIdeal.toIdeal)
      (D.genericGroup.Coord ⧸ D.genericIdeal.toIdeal)
  have hcompat (t : D.ambient.Coord ⊗[D.R] D.ambient.Coord) :
      E (TensorProduct.map qK.toLinearMap qK.toLinearMap
        ((AlgebraTensorModule.tensorTensorTensorComm D.R D.K D.R D.K
          D.K D.K D.ambient.Coord D.ambient.Coord)
          (((1 : D.K) ⊗ₜ[D.K] (1 : D.K)) ⊗ₜ[D.R] t))) =
        TensorProduct.map g g t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    | tmul x y => rfl
    | add p q hp hq =>
        simp only [tmul_add, LinearEquiv.map_add, LinearMap.map_add]
        exact congrArg₂ (fun x y ↦ x + y) hp hq
  rw [← hcompat]
  have hcomul : Coalgebra.comul (R := D.K) (D.toGeneric a) =
      (AlgebraTensorModule.tensorTensorTensorComm D.R D.K D.R D.K
        D.K D.K D.ambient.Coord D.ambient.Coord)
        (((1 : D.K) ⊗ₜ[D.K] (1 : D.K)) ⊗ₜ[D.R]
          Coalgebra.comul (R := D.R) a) := rfl
  rw [← hcomul, hzeroK, map_zero]

end GenericFibreSubgroupData

/-! ## Anti-vacuity of the datum -/

/-- **The datum type is inhabited.**

The trivial affine group `Spec R` over an integral base, with its *constructed*
generic fibre `Spec (K ⊗[R] R)` and the zero Hopf ideal, is a
`GenericFibreSubgroupData`.  This is deliberately the *easiest* instance: it
shows that the open targets below are statements about a nonempty class of
inputs, not statements about nothing.  It is of course not an instance in which
the closure problem has any content; the source situation of Vasiu §4.3.6–4.3.7
is a reductive subgroup of `GL` over a noetherian local base, and constructing
that instance is part of the open work listed in
`AE3_FLAT_SCHEMATIC_CLOSURE_TARGET.md`. -/
noncomputable def trivialGenericFibreData (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] :
    GenericFibreSubgroupData.{u, u} where
  R := R
  K := K
  ambient := AffineGroupHopf.trivial R
  genericIdeal := ⊥

/-! ## Closure packages -/

/-- **The standalone coideal layer.**

This interface can be supplied independently, but for a flat quotient it is
constructed by `GenericFibreSubgroupData.contractedClosureDataOfFlat`.  The
counit and antipode conditions are always theorems and are not fields here. -/
structure ContractedClosureData (D : GenericFibreSubgroupData.{u, v}) : Prop where
  /-- The contracted ideal is a coideal: the step that does **not** descend from
  the generic fibre without an exactness input. -/
  closure_comul_stable : ∀ a ∈ D.contractedIdeal,
    Coalgebra.comul (R := D.R) a ∈ idealTensorSum D.R D.contractedIdeal

/-- A flat contracted quotient carries the coideal structure automatically. -/
noncomputable def GenericFibreSubgroupData.contractedClosureDataOfFlat
    (D : GenericFibreSubgroupData.{u, v}) [Module.Flat D.R D.closureQuotient] :
    ContractedClosureData D where
  closure_comul_stable := D.closure_comul_stable_of_flat

namespace ContractedClosureData

variable {D : GenericFibreSubgroupData.{u, v}} (h : ContractedClosureData D)

/-- **The contracted ideal as an actual Hopf ideal.**

Only `closure_comul_stable` is supplied; the counit and antipode conditions are
theorems of `GenericFibreSubgroupData`. -/
noncomputable def toHopfIdeal : HopfIdeal D.R D.ambient.Coord where
  toIdeal := D.contractedIdeal
  comul_mem := h.closure_comul_stable
  counit_zero := D.counit_eq_zero_of_mem_contractedIdeal
  antipode_mem := D.antipode_mem_contractedIdeal

/-- The schematic closure as an actual closed subgroup of the ambient affine
group. -/
noncomputable def toClosedSubgroup : D.ambient.ClosedSubgroup := ⟨h.toHopfIdeal⟩

/-- **The schematic closure as an actual affine group over `R`**, with
coordinate algebra `O(G_R)/I`.  This is the object whose fibres the reductivity
condition below talks about. -/
noncomputable def closureGroup : AffineGroupHopf.{u, v} D.R :=
  h.toClosedSubgroup.toAffineGroup

@[simp]
theorem closureGroup_Coord : h.closureGroup.Coord = D.closureQuotient := rfl

end ContractedClosureData

/-- **The flat closure package.**

Vasiu §4.3.7(3): flatness of the closure is a separate requirement over a
general noetherian base.  Once supplied, it also derives the inherited coideal
condition. -/
structure FlatClosureGroupData (D : GenericFibreSubgroupData.{u, v}) : Prop
    extends ContractedClosureData D where
  /-- The closure is `R`-flat. -/
  closure_flat : Module.Flat D.R D.closureQuotient

/-- Build the complete flat closure package from flatness alone; coideal
stability is supplied by `closure_comul_stable_of_flat`. -/
noncomputable def GenericFibreSubgroupData.flatClosureGroupDataOfFlat
    (D : GenericFibreSubgroupData.{u, v})
    (hflat : Module.Flat D.R D.closureQuotient) : FlatClosureGroupData D := by
  letI := hflat
  exact
    { toContractedClosureData := D.contractedClosureDataOfFlat
      closure_flat := hflat }

/-- Over a Dedekind domain, extension–contraction constructs the complete flat
schematic closure group without any extra coideal or flatness datum. -/
noncomputable def GenericFibreSubgroupData.flatClosureGroupDataOfDedekind
    (D : GenericFibreSubgroupData.{u, v}) [IsDedekindDomain D.R] :
    FlatClosureGroupData D :=
  D.flatClosureGroupDataOfFlat D.closureQuotient_flat_of_isDedekindDomain

namespace FlatClosureGroupData

variable {D : GenericFibreSubgroupData.{u, v}} (h : FlatClosureGroupData D)

/-- The schematic closure as an affine group, for a flat closure datum. -/
noncomputable def closureGroup : AffineGroupHopf.{u, v} D.R :=
  h.toContractedClosureData.closureGroup

/-- **The flat closure is the unique flat closed subscheme with the prescribed
generic fibre.**  Derived from `GenericFibreSubgroupData.eq_contractedIdeal_of_flat`;
formerly the field `closure_minimal`. -/
theorem unique_of_same_generic_fibre (I' : Ideal D.ambient.Coord)
    (hflat : Module.Flat D.R (D.ambient.Coord ⧸ I'))
    (hgen : Ideal.map D.toGeneric I' = D.genericIdeal.toIdeal) :
    I' = D.contractedIdeal :=
  letI := hflat
  D.eq_contractedIdeal_of_flat I' hgen

end FlatClosureGroupData

namespace ContractedClosureData

variable {D : GenericFibreSubgroupData.{u, v}} (h : ContractedClosureData D)

/-- A contracted Hopf closure over a Dedekind domain is automatically a flat
closure group.  Thus, for DVR-based applications, coideal descent is the only
remaining algebraic closure obligation. -/
noncomputable def toFlatClosureGroupDataOfDedekind [IsDedekindDomain D.R] :
    FlatClosureGroupData D where
  toContractedClosureData := h
  closure_flat := D.closureQuotient_flat_of_isDedekindDomain

end ContractedClosureData

/-- **Layer 3: reductivity of the closed fibres.**

`IsReductiveAffineGroup` is an explicit parameter because the project has no
definition of a reductive group scheme; supplying that definition is itself part
of the open work.  What has changed relative to the previous version of this
file is its *type*: it consumes an actual `AffineGroupHopf` over the residue
field `R ⧸ m`, namely the base change of the actual closure group, rather than
a raw coordinate `Type`. -/
structure ReductiveClosureTarget (D : GenericFibreSubgroupData.{u, v})
    (IsReductiveAffineGroup :
      ∀ {k : Type u}, [Field k] → AffineGroupHopf.{u, max u v} k → Prop) : Prop
    extends FlatClosureGroupData D where
  /-- Every closed fibre of the closure is reductive.  Vasiu §4.3.7(3) reduces
  reductivity of the closure to flatness plus this. -/
  closure_fibre_reductive : ∀ (m : Ideal D.R) [m.IsMaximal],
    letI : Field (D.R ⧸ m) := Ideal.Quotient.field m
    IsReductiveAffineGroup
      ((toFlatClosureGroupData.closureGroup).baseChange (D.R ⧸ m))

/-! ## Anti-vacuity of the derived layers -/

section TrivialInstance

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

/-- For the trivial datum the contraction of the zero generic ideal is zero:
`R → K ⊗[R] R` is injective because `R` is a domain, so no torsion is created.
-/
theorem trivialGenericFibreData_contractedIdeal :
    (trivialGenericFibreData R K).contractedIdeal = ⊥ := by
  refine le_antisymm (fun a ha => ?_) bot_le
  have h : ((1 : K) ⊗ₜ[R] a : K ⊗[R] R) = 0 := by
    simpa using! (GenericFibreSubgroupData.mem_contractedIdeal _).1 ha
  obtain ⟨r, hr⟩ := (GenericFibreLocalization.one_tmul_eq_zero_iff (R := R) K R).1 h
  have hr0 : (r : R) ≠ 0 := nonZeroDivisors.coe_ne_zero r
  rw [smul_eq_mul] at hr
  simpa [hr0] using! mul_eq_zero.1 hr

/-- **The coideal-descent layer is inhabited.**

For the trivial datum the contracted ideal is `⊥`, whose comultiplication
condition is trivial.  This is *not* evidence that coideal descent holds in
general — it is only evidence that `ContractedClosureData` is not a vacuous
requirement type. -/
theorem trivialContractedClosureData :
    ContractedClosureData (trivialGenericFibreData R K) where
  closure_comul_stable := by
    intro a ha
    rw [trivialGenericFibreData_contractedIdeal, Ideal.mem_bot] at ha
    subst ha
    simp

/-- **The flat-closure layer is inhabited.**

Again only for the trivial datum, where the closure quotient is `R` itself and
hence `R`-flat.  In the source situation of Vasiu §4.3.6–4.3.7 flatness is a
genuine open requirement. -/
theorem trivialFlatClosureGroupData :
    FlatClosureGroupData (trivialGenericFibreData R K) where
  toContractedClosureData := trivialContractedClosureData R K
  closure_flat := by
    show Module.Flat R (R ⧸ (trivialGenericFibreData R K).contractedIdeal)
    exact Module.Flat.of_linearEquiv
      (Submodule.quotEquivOfEqBot (R := R) (M := R) _
        (trivialGenericFibreData_contractedIdeal R K))

end TrivialInstance

end VasiuICM

#print axioms VasiuICM.GenericFibreSubgroupData.closure_comul_stable_of_flat
#print axioms VasiuICM.GenericFibreSubgroupData.flatClosureGroupDataOfDedekind
#print axioms VasiuICM.FlatClosureGroupData.unique_of_same_generic_fibre
