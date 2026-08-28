# Base-change API audit (pinned Mathlib)

Probes run against the pinned toolchain (`lean-toolchain`, `lake-manifest.json`)
before implementing `RequestProject/Concrete/AffineGroupBaseChange.lean`.
Everything listed as *available* was compiled, not assumed.

## 1. Available and used

| needed | pinned-Mathlib declaration | status |
| --- | --- | --- |
| `S ⊗[R] A` as a commutative ring | `Algebra.TensorProduct.instCommRing` | available |
| `Algebra S (S ⊗[R] A)` | `Algebra.TensorProduct.leftAlgebra` | available |
| `Algebra R (S ⊗[R] A)`, `IsScalarTower R S (S ⊗[R] A)` | derived instances | available |
| `Coalgebra S (S ⊗[R] A)` | `TensorProduct.instCoalgebra` | available |
| `Bialgebra S (S ⊗[R] A)` | `TensorProduct.instBialgebra` | available |
| `HopfAlgebra S (S ⊗[R] A)` | `TensorProduct.instHopfAlgebra` (`Mathlib/RingTheory/HopfAlgebra/TensorProduct.lean`) | available |
| finite type under scalar extension | `Algebra.FiniteType.baseChange` | available, *derived*, not assumed |
| canonical algebra map `A → S ⊗[R] A` | `Algebra.TensorProduct.includeRight` | available |
| `BialgHom` induced by base change | `Bialgebra.TensorProduct.map (BialgHom.id S S) φ` | available |
| universal property of the tensor product of algebras | `Algebra.TensorProduct.lift`, `lift_tmul`, `lift_comp_includeRight`, `liftEquiv` | available |
| comultiplication on a tensor product | `TensorProduct.comul_tmul`, `TensorProduct.counit_tmul` | available |
| antipode on a tensor product | `TensorProduct.antipode_def` | available |
| quotient vs. base change | `Algebra.TensorProduct.quotIdealMapEquivTensorQuot` exists but in the form `B ⧸ I·B ≃ₐ[B] B ⊗[A] (A ⧸ I)`, which is *not* the form needed here | **not used**; the comparison was proved directly |

## 2. Not packaged in the pinned version

* There is **no** packaged adjunction
  `((S ⊗[R] A) →ₐ[S] B) ≃ (A →ₐ[R] B)`.
  `Algebra.TensorProduct.liftEquiv` is the two-sided version
  `{(f, g) commuting} ≃ (A ⊗[R] B →ₐ[S] C)`; the one-sided form used here is
  built in the project as
  `VasiuICM.AffineGroupBaseChange.algHomEquiv`, with
  `Algebra.ofId S B` for the left factor.

* There is **no** packaged statement that the convolution product (the group
  law on points) is preserved by the adjunction.  This is proved in the project
  as `VasiuICM.AffineGroupBaseChange.mul_map_comul_one_tmul` from
  `TensorProduct.comul_tmul` by induction on `Δ(a)`.

* There is **no** packaged base change of Hopf *ideals*.  Proved in the project
  as `VasiuICM.HopfIdeal.baseChange`, with the coideal transport
  `tensorTensorTensorComm_mem_idealTensorSum`.

* **Localization/fraction ring.**  Probing for an identification
  `K ⊗[R] A ≃ₐ[K] Localization (nonZeroDivisors R) A`, i.e. for a packaged
  statement that base change to the fraction field *is* the localization of `A`
  at the nonzero elements of `R`, found no such single declaration in the
  pinned version.  Mathlib has `IsLocalization` for `S⁻¹A` and
  `IsLocalization.tensorProduct`-style results for localizations of the base
  (`IsLocalizedModule`, `Algebra.TensorProduct` of localizations), but the
  concrete equivalence needed for extension–contraction of *ideals* of
  `K ⊗[R] A` is not directly packaged in the form required.  Consequently the
  generic-fibre construction here is defined as the honest base change
  `G.baseChange K`, and no localization identification is assumed anywhere.

  **Follow-up (resolved).**  The missing *algebra* equivalence turned out not to
  be needed.  The *module*-level statement is available and suffices:
  `isLocalizedModule_iff_isBaseChange` together with
  `TensorProduct.isBaseChange` gives
  `IsLocalizedModule R⁰ (TensorProduct.mk R K A 1)`, hence common denominators
  and the torsion description of the kernel of `a ↦ 1 ⊗ a`.  Extension–contraction
  and saturation for *ideals* of `K ⊗[R] A` are proved from those two facts in
  `RequestProject/Concrete/GenericFibreLocalization.lean`.
  See `FLAT_SCHEMATIC_CLOSURE_TARGET_RETYPE_REPORT.md` for how this affects the
  closure layer.

## 3. What the project builds on top

`RequestProject/Concrete/AffineGroupBaseChange.lean`:

* `AffineGroupHopf.baseChange G S` — coordinate algebra `S ⊗[R] O(G)`;
  Hopf structure and finite type derived.
* `AffineGroupHopf.toBaseChange` with `counit_toBaseChange`,
  `antipode_toBaseChange`.
* `AffineGroupHopf.Hom.baseChange` with `id_baseChange`, `comp_baseChange`,
  `baseChange_toBaseChange`.
* `AffineGroupHopf.pointsBaseChangeEquiv : (G.baseChange S).Points B ≃* G.Points B`
  and `pointsBaseChangeEquiv_naturality`.
* `HopfIdeal.baseChange`, `ClosedSubgroup.baseChange`,
  `ClosedSubgroup.mem_baseChange_points_iff`,
  `ClosedSubgroup.baseChangeQuotAlgEquiv`.
* `AffineGroupHopf.genericFibre K = G.baseChange K` for a fraction field `K`.
