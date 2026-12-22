import RequestProject.Vasiu.ModularCurveSL2AdjointInjective

/-!
# `O(PGL₂) → O(SL₂)` is faithfully flat, and `SL₂ → PGL₂` is a central isogeny

Informal source references.

* `Vasiu_integral_models_streamlined.tex`,
  `\begin{theorem}[Vasiu's abelian type]` (`thm:abelian-main`, §1.2) and
  `\begin{proposition}[Good Hodge cover]` (`prop:good-cover`, §6.3): both are
  stated through a **central isogeny** `G₁^der → G^der`.  On the modular
  (type `A₁`) path this morphism is the constructed
  `VasiuICM.ModularCurveToricTarget.standardCoverDerivedToAdjoint : SL₂ → PGL₂`,
  and the assertion that it is a central isogeny was retained as the classical
  premise `ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny`
  (SGA 3, Exposé XXII, Proposition 4.2.10 and Remark 4.2.11(a)).

## What is proved here

The last remaining clause of that premise, faithful flatness of the coordinate
map, and hence the premise itself:

* `moduleProjective` — `O(SL₂)` is a **projective** module over `O(PGL₂)`.  The
  proof is an explicit dual basis: `1` and the four matrix entries generate,
  and the coordinate functions are built from the parity projections of the
  sign involution (`ModularCurveSL2SignInvolution`) together with the relation
  `ad − bc = 1`, which supplies the identity
  `1·p(x) + a·(q(x)d/2) + b·(−q(x)c/2) + c·(−q(x)b/2) + d·(q(x)a/2) = x`.
* `moduleFaithfullyFlat`, `coordRingHom_faithfullyFlat` — faithful flatness,
  the missing clause: flatness follows from projectivity, and no maximal ideal
  of `O(PGL₂)` can expand to the unit ideal because the even-part coordinate
  function is an `O(PGL₂)`-linear retraction sending `1` to `1`.
* `standardSL2AdjointCentralIsogeny` — **the retained classical premise is now a
  theorem**, and `targetSL2AdjointCentralIsogeny` records it at the target
  morphism actually consumed by the transfer data.

Injectivity of `O(PGL₂) → O(SL₂)` (used to identify `O(PGL₂)` with the adjoint
image subalgebra) is
`ModularCurveSL2AdjointInjective.coordRingHom_injective`.

No proof holes or new axioms.
-/

noncomputable section

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
namespace ModularCurveSL2FaithfullyFlat

open GeneralLinearCoordinate
open ModularCurveSL2FiniteOverAdjoint
open ModularCurveSL2SignInvolution

local notation "S" => ModularCurveSL2FiniteOverAdjoint.adjointImageSubalgebra

/-- The coordinate map of the constructed `SL₂ → PGL₂`, as a `ℚ`-algebra map. -/
def coordAlgHom : AdjCoord →ₐ[ℚ] SLCoord :=
  AlgHomClass.toAlgHom
    (ModularCurveToricTarget.standardCoverDerivedToAdjoint :
      AffineGroupHopf.Hom ModularCurveDerived.specialLinear.toAffineGroup
        (AffineGroupHopf.ClosedSubgroup.whole ModularCurveShimura.adjointGroup).toAffineGroup)

theorem coordAlgHom_apply (a : AdjCoord) :
    coordAlgHom a = ModularCurveToricTarget.standardCoverDerivedToAdjoint.coordRingHom a := rfl

theorem coordAlgHom_injective : Function.Injective coordAlgHom :=
  ModularCurveSL2AdjointInjective.coordRingHom_injective

theorem coordAlgHom_range : coordAlgHom.range = S := by
  apply SetLike.ext'
  exact range_coordRingHom

/-- **`O(PGL₂)` is isomorphic to the adjoint image subalgebra of `O(SL₂)`**,
because the coordinate map is injective with that image. -/
def adjEquiv : AdjCoord ≃ₐ[ℚ] ↥S :=
  (AlgEquiv.ofInjective coordAlgHom coordAlgHom_injective).trans
    (Subalgebra.equivOfEq _ _ coordAlgHom_range)

@[simp]
theorem adjEquiv_val (a : AdjCoord) : ((adjEquiv a : ↥S) : SLCoord) = coordAlgHom a := rfl

section Module

/-- The `O(PGL₂)`-module structure on `O(SL₂)` given by the coordinate map. -/
local instance instAlgebraAdj : Algebra AdjCoord SLCoord :=
  ModularCurveToricTarget.standardCoverDerivedToAdjoint.coordRingHom.toAlgebra

theorem smul_def (a : AdjCoord) (x : SLCoord) : a • x = coordAlgHom a * x := rfl

/-- The `O(PGL₂)`-valued coordinate function attached to an `S`-linear,
`S`-valued function on `O(SL₂)`. -/
def coordFun (φ : SLCoord → SLCoord) (hmem : ∀ x, φ x ∈ S)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hsmul : ∀ {s : SLCoord}, s ∈ S → ∀ x, φ (s * x) = s * φ x) :
    SLCoord →ₗ[AdjCoord] AdjCoord where
  toFun x := adjEquiv.symm ⟨φ x, hmem x⟩
  map_add' x y := by
    have h : (⟨φ (x + y), hmem _⟩ : ↥S) = ⟨φ x, hmem x⟩ + ⟨φ y, hmem y⟩ := by
      apply Subtype.ext
      exact hadd x y
    rw [h, map_add]
  map_smul' a x := by
    have hs : coordAlgHom a ∈ S := coordAlgHom_range ▸ ⟨a, rfl⟩
    have h : (⟨φ (a • x), hmem _⟩ : ↥S) = adjEquiv a * ⟨φ x, hmem x⟩ := by
      apply Subtype.ext
      change φ (coordAlgHom a * x) = coordAlgHom a * φ x
      exact hsmul hs x
    rw [h, map_mul, AlgEquiv.symm_apply_apply]
    rfl

theorem coordFun_spec (φ : SLCoord → SLCoord) (hmem : ∀ x, φ x ∈ S)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hsmul : ∀ {s : SLCoord}, s ∈ S → ∀ x, φ (s * x) = s * φ x) (x : SLCoord) :
    coordAlgHom (coordFun φ hmem hadd hsmul x) = φ x := by
  have := congrArg (fun y : ↥S => (y : SLCoord))
    (adjEquiv.apply_symm_apply (⟨φ x, hmem x⟩ : ↥S))
  simpa using! this

/-- The half of the odd part multiplied by an entry: the shape of the four
nonconstant coordinate functions. -/
def oddCoordFun (e : SLCoord) (_he : e ∈ entrySet) (c : ℚ) : SLCoord → SLCoord :=
  fun x => algebraMap ℚ SLCoord c * (parityOdd x * e)

theorem oddCoordFun_mem (e : SLCoord) (he : e ∈ entrySet) (c : ℚ) (x : SLCoord) :
    oddCoordFun e he c x ∈ S :=
  mul_mem (Subalgebra.algebraMap_mem _ _) (parityOdd_mul_entry_mem x he)

theorem oddCoordFun_add (e : SLCoord) (he : e ∈ entrySet) (c : ℚ) (x y : SLCoord) :
    oddCoordFun e he c (x + y) = oddCoordFun e he c x + oddCoordFun e he c y := by
  simp only [oddCoordFun, parityOdd_add]
  ring

theorem oddCoordFun_smul (e : SLCoord) (he : e ∈ entrySet) (c : ℚ) {s : SLCoord}
    (hs : s ∈ S) (x : SLCoord) :
    oddCoordFun e he c (s * x) = s * oddCoordFun e he c x := by
  simp only [oddCoordFun, parityOdd_smul hs]
  ring

theorem mem_entrySet_00 : slEntry00 ∈ entrySet := Or.inl rfl
theorem mem_entrySet_01 : slEntry01 ∈ entrySet := Or.inr (Or.inl rfl)
theorem mem_entrySet_10 : slEntry10 ∈ entrySet := Or.inr (Or.inr (Or.inl rfl))
theorem mem_entrySet_11 : slEntry11 ∈ entrySet := Or.inr (Or.inr (Or.inr rfl))

/-- The coordinate function of the generator `1`: the even part. -/
def coordEven : SLCoord →ₗ[AdjCoord] AdjCoord :=
  coordFun parityEven parityEven_mem parityEven_add (fun hs x => parityEven_smul hs x)

/-- The coordinate function of a matrix-entry generator. -/
def coordOdd (e : SLCoord) (he : e ∈ entrySet) (c : ℚ) : SLCoord →ₗ[AdjCoord] AdjCoord :=
  coordFun (oddCoordFun e he c) (oddCoordFun_mem e he c) (oddCoordFun_add e he c)
    (fun hs x => oddCoordFun_smul e he c hs x)

theorem coordAlgHom_coordEven (x : SLCoord) :
    coordAlgHom (coordEven x) = parityEven x :=
  coordFun_spec parityEven parityEven_mem parityEven_add
    (fun hs x => parityEven_smul hs x) x

theorem coordAlgHom_coordOdd (e : SLCoord) (he : e ∈ entrySet) (c : ℚ) (x : SLCoord) :
    coordAlgHom (coordOdd e he c x) = algebraMap ℚ SLCoord c * (parityOdd x * e) :=
  coordFun_spec (oddCoordFun e he c) (oddCoordFun_mem e he c) (oddCoordFun_add e he c)
    (fun hs x => oddCoordFun_smul e he c hs x) x

/-- The five coordinate functions of the dual basis. -/
def coord : Fin 5 → (SLCoord →ₗ[AdjCoord] AdjCoord) :=
  ![coordEven,
    coordOdd slEntry11 mem_entrySet_11 (1 / 2),
    coordOdd slEntry10 mem_entrySet_10 (-(1 / 2)),
    coordOdd slEntry01 mem_entrySet_01 (-(1 / 2)),
    coordOdd slEntry00 mem_entrySet_00 (1 / 2)]

theorem coordAlgHom_coord_zero (x : SLCoord) :
    coordAlgHom (coord 0 x) = parityEven x := coordAlgHom_coordEven x

theorem coordAlgHom_coord_one (x : SLCoord) :
    coordAlgHom (coord 1 x) =
      algebraMap ℚ SLCoord (1 / 2) * (parityOdd x * slEntry11) :=
  coordAlgHom_coordOdd _ mem_entrySet_11 _ x

theorem coordAlgHom_coord_two (x : SLCoord) :
    coordAlgHom (coord 2 x) =
      algebraMap ℚ SLCoord (-(1 / 2)) * (parityOdd x * slEntry10) :=
  coordAlgHom_coordOdd _ mem_entrySet_10 _ x

theorem coordAlgHom_coord_three (x : SLCoord) :
    coordAlgHom (coord 3 x) =
      algebraMap ℚ SLCoord (-(1 / 2)) * (parityOdd x * slEntry01) :=
  coordAlgHom_coordOdd _ mem_entrySet_01 _ x

theorem coordAlgHom_coord_four (x : SLCoord) :
    coordAlgHom (coord 4 x) =
      algebraMap ℚ SLCoord (1 / 2) * (parityOdd x * slEntry00) :=
  coordAlgHom_coordOdd _ mem_entrySet_00 _ x

/-- **The dual-basis identity.**

`ad − bc = 1` in `O(SL₂)` turns the four entry multiples of the odd part into a
partition of unity: together with the even part they reconstruct any element. -/
theorem sum_coord_smul_gen (x : SLCoord) : ∑ i : Fin 5, (coord i x) • gen i = x := by
  have hgen0 : gen 0 = 1 := rfl
  have hgen1 : gen 1 = slEntry00 := rfl
  have hgen2 : gen 2 = slEntry01 := rfl
  have hgen3 : gen 3 = slEntry10 := rfl
  have hgen4 : gen 4 = slEntry11 := rfl
  have hhalf : algebraMap ℚ SLCoord (1 / 2) * 2 = 1 := by
    have h2 : (2 : SLCoord) = algebraMap ℚ SLCoord 2 := (map_ofNat _ _).symm
    rw [h2, ← map_mul]
    norm_num
  have hneg : algebraMap ℚ SLCoord (-(1 / 2)) = -algebraMap ℚ SLCoord (1 / 2) := by
    rw [map_neg]
  have hx := parityEven_add_parityOdd x
  rw [Fin.sum_univ_five]
  simp only [smul_def, hgen0, hgen1, hgen2, hgen3, hgen4,
    coordAlgHom_coord_zero, coordAlgHom_coord_one, coordAlgHom_coord_two,
    coordAlgHom_coord_three, coordAlgHom_coord_four, hneg]
  linear_combination (2 * algebraMap ℚ SLCoord (1 / 2) * parityOdd x) * sl_det_relation +
    parityOdd x * hhalf + hx

/-- The `O(PGL₂)`-linear map to the free module on five generators. -/
def toFree : SLCoord →ₗ[AdjCoord] (Fin 5 → AdjCoord) := LinearMap.pi coord

/-- The `O(PGL₂)`-linear map out of the free module on the five generators. -/
def fromFree : (Fin 5 → AdjCoord) →ₗ[AdjCoord] SLCoord :=
  ∑ i : Fin 5, LinearMap.smulRight (LinearMap.proj i) (gen i)

theorem fromFree_comp_toFree : fromFree ∘ₗ toFree = LinearMap.id := by
  ext x
  show fromFree (toFree x) = x
  have : fromFree (toFree x) = ∑ i : Fin 5, (coord i x) • gen i := by
    simp [fromFree, toFree, LinearMap.sum_apply]
  rw [this, sum_coord_smul_gen]

/-- **`O(SL₂)` is a projective `O(PGL₂)`-module.** -/
theorem moduleProjective : Module.Projective AdjCoord SLCoord :=
  Module.Projective.of_split toFree fromFree fromFree_comp_toFree

theorem moduleFlat : Module.Flat AdjCoord SLCoord :=
  letI := moduleProjective
  Module.Flat.of_projective

theorem coord_zero_one : coord 0 1 = 1 := by
  apply coordAlgHom_injective
  rw [coordAlgHom_coord_zero, parityEven_one, map_one]


/-- **`O(SL₂)` is a faithfully flat `O(PGL₂)`-module.** -/
theorem moduleFaithfullyFlat : Module.FaithfullyFlat AdjCoord SLCoord := by
  letI := moduleFlat
  refine ⟨fun {m} hm hcon => ?_⟩
  have h1 : (1 : SLCoord) ∈ m • (⊤ : Submodule AdjCoord SLCoord) := by
    rw [hcon]
    exact Submodule.mem_top
  have key : ∀ y ∈ m • (⊤ : Submodule AdjCoord SLCoord), coord 0 y ∈ m := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro a ha z _
      rw [LinearMap.map_smul]
      exact Ideal.mul_mem_right _ _ ha
    · intro p q hp hq
      rw [map_add]
      exact Ideal.add_mem _ hp hq
  have hone : (1 : AdjCoord) ∈ m := by
    have := key 1 h1
    rwa [coord_zero_one] at this
  exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr hone)

end Module

/-- **The coordinate map of the constructed `SL₂ → PGL₂` is faithfully flat.**

Informal source: an isogeny of group schemes is faithfully flat; this is the
last clause of the classical premise
`ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny` standing for the
central isogeny `G₁^der → G^der` of `prop:good-cover` and `thm:abelian-main` in
`Vasiu_integral_models_streamlined.tex`. -/
theorem coordRingHom_faithfullyFlat :
    ModularCurveToricTarget.standardCoverDerivedToAdjoint.coordRingHom.FaithfullyFlat :=
  moduleFaithfullyFlat

/-- **The constructed `SL₂ → PGL₂` is a central isogeny — the retained classical
premise is now a theorem.**

Informal source: the central isogeny `G₁^der → G^der` of
`\begin{proposition}[Good Hodge cover]` (`prop:good-cover`, §6.3) and
`\begin{theorem}[Vasiu's abelian type]` (`thm:abelian-main`, §1.2) in
`Vasiu_integral_models_streamlined.tex`, on the modular type `A₁` path. -/
theorem standardSL2AdjointCentralIsogeny :
    ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny :=
  ModularCurveSL2FiniteOverAdjoint.centralIsogeny_of_faithfullyFlat
    coordRingHom_faithfullyFlat

/-- The central-isogeny clause at the morphism actually consumed by the modular
transfer data, now unconditional. -/
theorem targetSL2AdjointCentralIsogeny :
    AffineGroupHopf.Hom.IsCentralIsogeny
      ModularCurveToricTarget.targetCoverDerivedToAdjoint :=
  ModularCurveToricTarget.targetCoverDerivedToAdjoint_isCentralIsogeny
    standardSL2AdjointCentralIsogeny

end ModularCurveSL2FaithfullyFlat
end VasiuICM

#print axioms VasiuICM.ModularCurveSL2FaithfullyFlat.moduleProjective

#print axioms VasiuICM.ModularCurveSL2FaithfullyFlat.moduleFaithfullyFlat

#print axioms VasiuICM.ModularCurveSL2FaithfullyFlat.coordRingHom_faithfullyFlat

#print axioms VasiuICM.ModularCurveSL2FaithfullyFlat.standardSL2AdjointCentralIsogeny

#print axioms VasiuICM.ModularCurveSL2FaithfullyFlat.targetSL2AdjointCentralIsogeny
