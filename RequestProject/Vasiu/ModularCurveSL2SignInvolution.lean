import RequestProject.Vasiu.ModularCurveSL2FiniteOverAdjoint

/-!
# The sign involution of `SL₂` and the parity decomposition of `O(SL₂)`

Informal source references.

* `Vasiu_integral_models_streamlined.tex`,
  `\begin{theorem}[Vasiu's abelian type]` (`thm:abelian-main`, §1.2) and
  `\begin{proposition}[Good Hodge cover]` (`prop:good-cover`, §6.3): both are
  stated through a **central isogeny** `G₁^der → G^der`, which on the modular
  (type `A₁`) path is the constructed morphism
  `VasiuICM.ModularCurveToricTarget.standardCoverDerivedToAdjoint : SL₂ → PGL₂`.
  The classical premise standing for "this is a central isogeny" is
  `VasiuICM.ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny`
  (SGA 3, Exposé XXII, Proposition 4.2.10 and Remark 4.2.11(a)); by
  `ModularCurveSL2FiniteOverAdjoint.centralIsogeny_of_faithfullyFlat` its only
  remaining clause is faithful flatness of `O(PGL₂) → O(SL₂)`.

## What is proved here

The `μ₂`-action on `SL₂` underlying that isogeny, at the level of coordinate
algebras:

* `slSignHom` — the sign involution `g ↦ -g` of `SL₂`, as a `ℚ`-algebra
  endomorphism of `O(SL₂)`, obtained by factoring the negated tautological
  `GL₂`-point through the determinant-one quotient
  (`exists_factor_of_det_eq_one`);
* `slSignHom_slEntry*` — it negates the four matrix entries, and
  `slSignHom_involutive`;
* `slSignHom_fixes_adjointImage` — it fixes the adjoint image subalgebra
  `S = O(PGL₂)`-image pointwise, because the adjoint representation is
  insensitive to the sign of the matrix;
* `parityEven`, `parityOdd` — the `S`-linear parity projections, and
  `parityEven_mem_adjointImage`: the even part of any element of `O(SL₂)` lies
  in `S`.

No proof holes or new axioms.
-/

noncomputable section

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
namespace ModularCurveSL2SignInvolution

open GeneralLinearCoordinate
open ModularCurveSL2FiniteOverAdjoint

local notation "C2" => GeneralLinearCoordinate.Coordinate (Fin 2) ℚ

local notation "S" => ModularCurveSL2FiniteOverAdjoint.adjointImageSubalgebra

/-! ### Factoring a determinant-one point through `O(SL₂)` -/

/-- **A `GL₂`-point of determinant one factors through `O(SL₂)`.**

Informal source: the defining property of `SL₂` as the scheme-theoretic kernel
of the determinant character (§3 of `Vasiu_integral_models_streamlined.tex`);
here in its contravariant form, as the universal property of the coordinate
algebra `O(SL₂) = O(GL₂)/(det − 1)`. -/
theorem exists_factor_of_det_eq_one {A : Type} [CommRing A] [Algebra ℚ A]
    (f : C2 →ₐ[ℚ] A) (hf : f ModularCurveDerived.determinantElement = 1) :
    ∃ g : SLCoord →ₐ[ℚ] A, ∀ x : C2, g (slQuotient x) = f x := by
  -- The composite with the determinant character is the trivial character.
  have hunit : Units.map (f.toRingHom.toMonoidHom) ModularCurveDerived.determinantUnit = 1 := by
    apply Units.ext
    simpa [ModularCurveDerived.determinantUnit_val] using! hf
  have hTn : ∀ n : ℤ, f (ModularCurveDerived.determinantAlgHom (LaurentPolynomial.T n)) = 1 := by
    intro n
    rw [ModularCurveDerived.determinantAlgHom_T]
    have : f ((ModularCurveDerived.determinantUnit ^ n : C2ˣ) : C2) =
        ((Units.map (f.toRingHom.toMonoidHom) (ModularCurveDerived.determinantUnit ^ n) : Aˣ) :
          A) := by
      rw [Units.coe_map]
      rfl
    rw [this, map_zpow, hunit, one_zpow, Units.val_one]
  have hcomp : f.comp ModularCurveDerived.determinantAlgHom =
      (Algebra.ofId ℚ A).comp (Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ)) := by
    refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
    intro n
    have hsingle : (AddMonoidAlgebra.single n (1 : ℚ) : LaurentPolynomial ℚ) =
        LaurentPolynomial.T n := rfl
    rw [hsingle, AlgHom.comp_apply, AlgHom.comp_apply, hTn n]
    have : Coalgebra.counit (R := ℚ) (LaurentPolynomial.T n : LaurentPolynomial ℚ) = 1 := by
      simp
    simp [Bialgebra.counitAlgHom, this]
  -- The point therefore lies in `SL₂(A)`, i.e. factors through `O(SL₂)`.
  have hmem : (AffineGroupHopf.Points.ofAlgHom f :
      ModularCurveShimura.rationalGroup.Points A) ∈
      ModularCurveDerived.specialLinear.points A := by
    rw [ModularCurveDerived.mem_specialLinear_points_iff]
    refine AffineGroupHopf.Points.ext fun x => ?_
    rw [AffineGroupHopf.Hom.pointsMap_apply, AffineGroupHopf.Points.one_apply]
    exact DFunLike.congr_fun hcomp x
  obtain ⟨h, hh⟩ := hmem
  refine ⟨AffineGroupHopf.Points.toAlgHom h, fun x => ?_⟩
  have := DFunLike.congr_fun hh x
  simpa using! this

/-! ### The sign involution -/

/-- The tautological `GL₂`-point over `O(SL₂)`, as an invertible matrix. -/
def tautMatrixUnit : Matrix.GeneralLinearGroup (Fin 2) SLCoord :=
  matrixUnitOfPoint (Fin 2) ℚ slQuotient

/-- The negated tautological point `g ↦ −g`, as a `GL₂`-point over `O(SL₂)`. -/
def negTautPoint : C2 →ₐ[ℚ] SLCoord :=
  pointOfMatrix (Fin 2) ℚ (-tautMatrixUnit)

@[simp]
theorem negTautPoint_entry (i j : Fin 2) :
    negTautPoint (entry (Fin 2) ℚ i j) = -slQuotient (entry (Fin 2) ℚ i j) := by
  rw [negTautPoint, pointOfMatrix_entry]
  rfl

/-- **The negated tautological point again has determinant one**: `det(−g) = det g`
in rank two. -/
theorem negTautPoint_determinantElement :
    negTautPoint ModularCurveDerived.determinantElement = 1 := by
  have hdet := det_matrixOfPoint (Fin 2) ℚ negTautPoint
  have hval : ModularCurveDerived.determinantElement =
      algebraMap (MatrixPolynomial (Fin 2) ℚ) C2 (universalDeterminant (Fin 2) ℚ) := rfl
  rw [hval, ← hdet]
  have hmat : matrixOfPoint (Fin 2) ℚ negTautPoint =
      -(Matrix.of fun i j => slQuotient (entry (Fin 2) ℚ i j)) := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.of_apply]
    exact negTautPoint_entry i j
  have h1 : Matrix.det (Matrix.of fun i j => slQuotient (entry (Fin 2) ℚ i j)) = 1 := by
    rw [Matrix.det_fin_two]
    simpa [slEntry00, slEntry01, slEntry10, slEntry11] using! sl_det_relation
  rw [hmat, Matrix.det_neg, h1]
  norm_num

/-- **The sign involution of `SL₂`**, `g ↦ −g`, on the coordinate algebra.

Informal source: the central element `−1 ∈ SL₂(ℚ)` generating the kernel `μ₂` of
the central isogeny `SL₂ → PGL₂` of `prop:good-cover` and `thm:abelian-main` in
`Vasiu_integral_models_streamlined.tex`; translation by it is the `μ₂`-action
whose invariants are the adjoint image. -/
def slSignHom : SLCoord →ₐ[ℚ] SLCoord :=
  (exists_factor_of_det_eq_one negTautPoint negTautPoint_determinantElement).choose

theorem slSignHom_slQuotient (x : C2) : slSignHom (slQuotient x) = negTautPoint x :=
  (exists_factor_of_det_eq_one negTautPoint negTautPoint_determinantElement).choose_spec x

@[simp]
theorem slSignHom_entry (i j : Fin 2) :
    slSignHom (slQuotient (entry (Fin 2) ℚ i j)) = -slQuotient (entry (Fin 2) ℚ i j) := by
  rw [slSignHom_slQuotient, negTautPoint_entry]

@[simp] theorem slSignHom_slEntry00 : slSignHom slEntry00 = -slEntry00 := slSignHom_entry 0 0
@[simp] theorem slSignHom_slEntry01 : slSignHom slEntry01 = -slEntry01 := slSignHom_entry 0 1
@[simp] theorem slSignHom_slEntry10 : slSignHom slEntry10 = -slEntry10 := slSignHom_entry 1 0
@[simp] theorem slSignHom_slEntry11 : slSignHom slEntry11 = -slEntry11 := slSignHom_entry 1 1

/-- **The sign involution is an involution.** -/
theorem slSignHom_involutive (x : SLCoord) : slSignHom (slSignHom x) = x := by
  obtain ⟨y, rfl⟩ := slQuotient_surjective x
  have hcomp : (slSignHom.comp negTautPoint) = slQuotient := by
    have hmat : matrixUnitOfPoint (Fin 2) ℚ (slSignHom.comp negTautPoint) =
        matrixUnitOfPoint (Fin 2) ℚ slQuotient := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      show slSignHom (negTautPoint (entry (Fin 2) ℚ i j)) =
        slQuotient (entry (Fin 2) ℚ i j)
      rw [negTautPoint_entry, map_neg, slSignHom_entry, neg_neg]
    have := congrArg (pointOfMatrix (Fin 2) ℚ) hmat
    rwa [pointOfMatrix_matrixUnitOfPoint, pointOfMatrix_matrixUnitOfPoint] at this
  rw [slSignHom_slQuotient]
  exact congrArg (fun f : C2 →ₐ[ℚ] SLCoord => f y) hcomp

/-! ### The sign involution fixes the adjoint image -/

/-- **The adjoint representation does not see the sign of the matrix**:
`Ad(−g) = Ad(g)`, because conjugation by `−g` is conjugation by `g`. -/
theorem representation_neg {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    GL2Adjoint.representation R (-g) = GL2Adjoint.representation R g := by
  have hconj : GL2Adjoint.conjugationMonoidHom R (-g) =
      GL2Adjoint.conjugationMonoidHom R g := by
    apply LinearEquiv.ext
    intro X
    apply Subtype.ext
    change ((-g : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * X.1 *
        (((-g)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (g : Matrix (Fin 2) (Fin 2) R) * X.1 *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
    have h1 : ((-g : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        -(g : Matrix (Fin 2) (Fin 2) R) := rfl
    have h2 : (((-g)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        -((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
      rw [inv_neg]
      rfl
    rw [h1, h2]
    simp
  simp only [GL2Adjoint.representation, MonoidHom.comp_apply, hconj]

/-- The adjoint coordinate map read on matrices: the `GL₃`-matrix of the point
`φ ∘ Ad*` is the adjoint representation of the `GL₂`-matrix of `φ`. -/
theorem matrixUnit_comp_coordinatePullback {A : Type} [CommRing A] [Algebra ℚ A]
    (φ : C2 →ₐ[ℚ] A) :
    matrixUnitOfPoint (Fin 3) ℚ (φ.comp GL2Adjoint.coordinatePullback) =
      GL2Adjoint.representation A (matrixUnitOfPoint (Fin 2) ℚ φ) := by
  have hmap : Matrix.GeneralLinearGroup.map φ.toRingHom
      (universalMatrixUnit (Fin 2) ℚ) = matrixUnitOfPoint (Fin 2) ℚ φ := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rfl
  have hrep := GL2Adjoint.representation_map φ.toRingHom (universalMatrixUnit (Fin 2) ℚ)
  rw [hmap] at hrep
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [matrixUnitOfPoint_apply, AlgHom.comp_apply, GL2Adjoint.coordinatePullback_entry,
    hrep]
  rfl

/-- **The negated tautological point induces the same adjoint point.**  This is
the coordinate-algebra form of `Ad(−g) = Ad(g)`. -/
theorem negTautPoint_comp_coordinatePullback :
    negTautPoint.comp GL2Adjoint.coordinatePullback =
      slQuotient.comp GL2Adjoint.coordinatePullback := by
  have hneg : matrixUnitOfPoint (Fin 2) ℚ negTautPoint = -tautMatrixUnit := by
    rw [negTautPoint, matrixUnitOfPoint_pointOfMatrix]
  have h1 := matrixUnit_comp_coordinatePullback negTautPoint
  have h2 := matrixUnit_comp_coordinatePullback slQuotient
  have hmat : matrixUnitOfPoint (Fin 3) ℚ (negTautPoint.comp GL2Adjoint.coordinatePullback) =
      matrixUnitOfPoint (Fin 3) ℚ (slQuotient.comp GL2Adjoint.coordinatePullback) := by
    rw [h1, h2, hneg, representation_neg]
    rfl
  have := congrArg (pointOfMatrix (Fin 3) ℚ) hmat
  rwa [pointOfMatrix_matrixUnitOfPoint, pointOfMatrix_matrixUnitOfPoint] at this

/-- **The sign involution fixes the adjoint image subalgebra pointwise.**

Informal source: the kernel `μ₂` of the central isogeny `SL₂ → PGL₂` of
`prop:good-cover` acts trivially on `O(PGL₂)`; equivalently the adjoint
representation is insensitive to the sign of the matrix. -/
theorem slSignHom_fixes_adjointImage {x : SLCoord} (hx : x ∈ S) : slSignHom x = x := by
  obtain ⟨z, rfl⟩ := hx
  show slSignHom (adjointToSL z) = adjointToSL z
  have hz : adjointToSL z = slQuotient (GL2Adjoint.coordinatePullback z) := rfl
  rw [hz, slSignHom_slQuotient]
  exact congrArg (fun f : GeneralLinearCoordinate.Coordinate (Fin 3) ℚ →ₐ[ℚ] SLCoord => f z)
    negTautPoint_comp_coordinatePullback

theorem slSignHom_mul_adjointImage {s x : SLCoord} (hs : s ∈ S) :
    slSignHom (s * x) = s * slSignHom x := by
  rw [map_mul, slSignHom_fixes_adjointImage hs]

/-! ### The parity decomposition of `O(SL₂)` -/

/-- The even part of an element of `O(SL₂)` under the sign involution. -/
def parityEven (x : SLCoord) : SLCoord :=
  algebraMap ℚ SLCoord (1 / 2) * (x + slSignHom x)

/-- The odd part of an element of `O(SL₂)` under the sign involution. -/
def parityOdd (x : SLCoord) : SLCoord :=
  algebraMap ℚ SLCoord (1 / 2) * (x - slSignHom x)

theorem parityEven_add_parityOdd (x : SLCoord) : parityEven x + parityOdd x = x := by
  rw [parityEven, parityOdd, ← mul_add]
  have h : x + slSignHom x + (x - slSignHom x) = 2 * x := by ring
  rw [h]
  exact half_mul x

@[simp] theorem parityEven_add (x y : SLCoord) :
    parityEven (x + y) = parityEven x + parityEven y := by
  simp only [parityEven, map_add]
  ring

@[simp] theorem parityOdd_add (x y : SLCoord) :
    parityOdd (x + y) = parityOdd x + parityOdd y := by
  simp only [parityOdd, map_add]
  ring

@[simp] theorem parityEven_zero : parityEven 0 = 0 := by
  -- Mathlib v4.31: `simp` no longer rewrites `slSignHom 0` itself.
  rw [parityEven, show slSignHom 0 = 0 from map_zero slSignHom, add_zero, mul_zero]

@[simp] theorem parityOdd_zero : parityOdd 0 = 0 := by
  rw [parityOdd, show slSignHom 0 = 0 from map_zero slSignHom, sub_zero, mul_zero]

theorem parityEven_smul {s : SLCoord} (hs : s ∈ S) (x : SLCoord) :
    parityEven (s * x) = s * parityEven x := by
  rw [parityEven, parityEven, slSignHom_mul_adjointImage hs]
  ring

theorem parityOdd_smul {s : SLCoord} (hs : s ∈ S) (x : SLCoord) :
    parityOdd (s * x) = s * parityOdd x := by
  rw [parityOdd, parityOdd, slSignHom_mul_adjointImage hs]
  ring

@[simp] theorem parityEven_one : parityEven 1 = 1 := by
  rw [parityEven, map_one]
  have h : (1 : SLCoord) + 1 = 2 * 1 := by ring
  rw [h]
  exact half_mul 1

@[simp] theorem parityOdd_one : parityOdd 1 = 0 := by
  rw [parityOdd, show slSignHom 1 = 1 from map_one slSignHom, sub_self, mul_zero]

/-! ### The four entries and their products -/

/-- The four matrix entries of `O(SL₂)`. -/
def entrySet : Set SLCoord := {slEntry00, slEntry01, slEntry10, slEntry11}

theorem mul_entry_mem {x y : SLCoord} (hx : x ∈ entrySet) (hy : y ∈ entrySet) :
    x * y ∈ S := by
  simp only [entrySet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
      | exact slEntry00_sq_mem
      | exact slEntry01_sq_mem
      | exact slEntry10_sq_mem
      | exact slEntry11_sq_mem
      | exact slEntry00_slEntry01_mem
      | exact slEntry00_slEntry10_mem
      | exact slEntry00_slEntry11_mem
      | exact slEntry01_slEntry10_mem
      | exact slEntry01_slEntry11_mem
      | exact slEntry10_slEntry11_mem
      | (rw [mul_comm]; first
          | exact slEntry00_slEntry01_mem
          | exact slEntry00_slEntry10_mem
          | exact slEntry00_slEntry11_mem
          | exact slEntry01_slEntry10_mem
          | exact slEntry01_slEntry11_mem
          | exact slEntry10_slEntry11_mem)

theorem parityEven_entry {x : SLCoord} (hx : x ∈ entrySet) : parityEven x = 0 := by
  simp only [entrySet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    · rw [parityEven]
      simp only [slSignHom_slEntry00, slSignHom_slEntry01, slSignHom_slEntry10,
        slSignHom_slEntry11, add_neg_cancel, mul_zero]

theorem parityOdd_entry {x : SLCoord} (hx : x ∈ entrySet) : parityOdd x = x := by
  simp only [entrySet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    · rw [parityOdd]
      simp only [slSignHom_slEntry00, slSignHom_slEntry01, slSignHom_slEntry10,
        slSignHom_slEntry11, sub_neg_eq_add]
      rw [show ∀ y : SLCoord, y + y = 2 * y from fun y => by ring]
      exact half_mul _

/-! ### The five module generators -/

/-- The five generators of `O(SL₂)` as a module over the adjoint image. -/
def gen : Fin 5 → SLCoord := ![1, slEntry00, slEntry01, slEntry10, slEntry11]

theorem gen_zero : gen 0 = 1 := rfl

theorem gen_mem_entrySet {i : Fin 5} (hi : i ≠ 0) : gen i ∈ entrySet := by
  fin_cases i
  · exact absurd rfl hi
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem mem_span_gen_of_mem_adjointImage {s : SLCoord} (hs : s ∈ S) :
    s ∈ Submodule.span (↥S) (Set.range gen) := by
  have h1 : (1 : SLCoord) ∈ Submodule.span (↥S) (Set.range gen) :=
    Submodule.subset_span ⟨0, rfl⟩
  have : s = (⟨s, hs⟩ : ↥S) • (1 : SLCoord) := by
    change s = s * 1
    rw [mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ h1

/-- **The five generators span `O(SL₂)` over the adjoint image.** -/
theorem span_gen_top : Submodule.span (↥S) (Set.range gen) = ⊤ := by
  set M := Submodule.span (↥S) (Set.range gen) with hM
  have hone : (1 : SLCoord) ∈ M := Submodule.subset_span ⟨0, rfl⟩
  have hgenmul : ∀ i j : Fin 5, gen i * gen j ∈ M := by
    intro i j
    by_cases hi : i = 0
    · subst hi
      rw [gen_zero, one_mul]
      exact Submodule.subset_span ⟨j, rfl⟩
    by_cases hj : j = 0
    · subst hj
      rw [gen_zero, mul_one]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact mem_span_gen_of_mem_adjointImage
      (mul_entry_mem (gen_mem_entrySet hi) (gen_mem_entrySet hj))
  have hmul : ∀ x y : SLCoord, x ∈ M → y ∈ M → x * y ∈ M := by
    have hle : M * M ≤ M := by
      rw [hM, Submodule.span_mul_span, Submodule.span_le]
      rintro x ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
      exact hgenmul i j
    intro x y hx hy
    exact hle (Submodule.mul_mem_mul hx hy)
  let B : Subalgebra (↥S) SLCoord := Submodule.toSubalgebra M hone hmul
  have hB : B = ⊤ := by
    rw [eq_top_iff, ← adjoin_adjointImage_entries_top]
    apply Algebra.adjoin_le
    rintro x (rfl | rfl | rfl | rfl)
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
  apply eq_top_iff.mpr
  intro x _
  have : x ∈ B := hB ▸ Algebra.mem_top
  exact this

/-! ### The even part lands in the adjoint image -/

/-- The submodule of elements whose even part lies in the adjoint image and
whose odd part multiplies every entry into the adjoint image. -/
def parityGood : Submodule (↥S) SLCoord where
  carrier := {x | parityEven x ∈ S ∧ ∀ e ∈ entrySet, parityOdd x * e ∈ S}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨by rw [parityEven_add]; exact add_mem hx1 hy1, fun e he => ?_⟩
    rw [parityOdd_add, add_mul]
    exact add_mem (hx2 e he) (hy2 e he)
  zero_mem' := by
    refine ⟨by rw [parityEven_zero]; exact zero_mem _, fun e _ => ?_⟩
    rw [parityOdd_zero, zero_mul]
    exact zero_mem _
  smul_mem' := by
    rintro ⟨s, hs⟩ x ⟨hx1, hx2⟩
    refine ⟨?_, fun e he => ?_⟩
    · change parityEven (s * x) ∈ S
      rw [parityEven_smul hs]
      exact mul_mem hs hx1
    · change parityOdd (s * x) * e ∈ S
      rw [parityOdd_smul hs, mul_assoc]
      exact mul_mem hs (hx2 e he)

theorem parityGood_eq_top : parityGood = ⊤ := by
  apply eq_top_iff.mpr
  rw [← span_gen_top, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  by_cases hi : i = 0
  · subst hi
    refine ⟨?_, fun e _ => ?_⟩
    · rw [gen_zero, parityEven_one]
      exact one_mem _
    · rw [gen_zero, parityOdd_one, zero_mul]
      exact zero_mem _
  · have hmem := gen_mem_entrySet hi
    refine ⟨?_, fun e he => ?_⟩
    · rw [parityEven_entry hmem]
      exact zero_mem _
    · rw [parityOdd_entry hmem]
      exact mul_entry_mem hmem he

/-- **The even part of any element of `O(SL₂)` lies in the adjoint image.** -/
theorem parityEven_mem (x : SLCoord) : parityEven x ∈ S :=
  (parityGood_eq_top ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule (↥S) SLCoord))
    : x ∈ parityGood).1

/-- **The odd part of any element of `O(SL₂)`, multiplied by a matrix entry,
lies in the adjoint image.** -/
theorem parityOdd_mul_entry_mem (x : SLCoord) {e : SLCoord} (he : e ∈ entrySet) :
    parityOdd x * e ∈ S :=
  (parityGood_eq_top ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule (↥S) SLCoord))
    : x ∈ parityGood).2 e he

end ModularCurveSL2SignInvolution
end VasiuICM

#print axioms VasiuICM.ModularCurveSL2SignInvolution.slSignHom_involutive

#print axioms VasiuICM.ModularCurveSL2SignInvolution.slSignHom_fixes_adjointImage

#print axioms VasiuICM.ModularCurveSL2SignInvolution.span_gen_top

#print axioms VasiuICM.ModularCurveSL2SignInvolution.parityEven_mem

#print axioms VasiuICM.ModularCurveSL2SignInvolution.parityOdd_mul_entry_mem
