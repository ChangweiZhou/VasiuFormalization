import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Rebuilt adapted source prefix, checked against the pinned native library.
Original user repository: ChangweiZhou/arithmetic-cohomology,
commit bacd8e777db85d54809ede1730f61c6b8a5e5809.
Geometry/P1Scheme.lean blob 0e761f434f83c70ab4232a2581e2f3e9fe7500cb,
SHA256 ea99faae9005fee91f6229f949bcf2005e9618e32990a84766bedc4b6b1626db.
Projective/P1Structure.lean blob c5d36c1c98e57dd7f90554431350bb46e67e1bb7,
SHA256 f8c12c1628379a59abf5481f2531e8ebb9771d657855f4a6d805c82bc14b15a6.
Original files have no copyright header. Existing theorem proof bodies retained;
namespace changed, umbrella import narrowed, unrelated overlaps/sheaf-gluing omitted.
Exact original files and fetch_blob receipts preserved in assessment/p1-donors.
-/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
namespace VasiuICM.ProjectiveLine

variable (R : Type u) [CommRing R]

/-- The standard `ℕ`-grading of `R[X₀,X₁]` by total degree. -/
abbrev P1Grading : ℕ → Submodule R (MvPolynomial (Fin 2) R) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R

instance P1Grading.gradedAlgebra : GradedAlgebra (P1Grading R) := MvPolynomial.gradedAlgebra

/-- **The projective line** `ℙ¹_R := Proj R[X₀, X₁]`, as an actual scheme (Mathlib's `Proj`). -/
abbrev P1Proj : Scheme.{u} := Proj (P1Grading R)

variable {R}

/-- Shorthand for the homogeneous coordinates. -/
abbrev Xc (i : Fin 2) : MvPolynomial (Fin 2) R := MvPolynomial.X i

lemma Xc_mem (i : Fin 2) : Xc (R := R) i ∈ P1Grading R 1 :=
  (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X R i)

lemma Xc_mem' (i : Fin 2) : Xc (R := R) i ∈ P1Grading R (1 • 1) := by
  simpa using! Xc_mem (R := R) i

lemma mem_grading_zero_iff (b : MvPolynomial (Fin 2) R) :
    b ∈ P1Grading R 0 ↔ b = C (coeff 0 b) := by
  rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
    totalDegree_eq_zero_iff_eq_C]

/-- Constants `R → (degree-0 part)`. -/
def constZero : R →+* P1Grading R 0 where
  toFun r := ⟨C r, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C _ r)⟩
  map_one' := Subtype.ext (map_one C)
  map_mul' r s := Subtype.ext (map_mul C r s)
  map_zero' := Subtype.ext (map_zero C)
  map_add' r s := Subtype.ext (map_add C r s)

/-- Constants in a homogeneous localization. -/
def cst (f : MvPolynomial (Fin 2) R) : R →+* Away (P1Grading R) f :=
  (algebraMap (P1Grading R 0) (Away (P1Grading R) f)).comp constZero

lemma val_cst (f : MvPolynomial (Fin 2) R) (r : R) :
    (cst f r).val = Localization.mk (C r) 1 := rfl

/-- The chart coordinate `X_j / X_i ∈ Away (X_i)`. -/
def chartVar (i j : Fin 2) : Away (P1Grading R) (Xc i) :=
  Away.mk (P1Grading R) (Xc_mem i) 1 (Xc j) (Xc_mem' j)

lemma val_chartVar (i j : Fin 2) :
    (chartVar (R := R) i j).val = Localization.mk (Xc j) ⟨Xc i ^ 1, by use 1⟩ := rfl

/-- `R[t] → Away(X_i)`, `t ↦ X_j/X_i`. -/
def chartToAway (i j : Fin 2) : Polynomial R →+* Away (P1Grading R) (Xc i) :=
  Polynomial.eval₂RingHom (cst (Xc i)) (chartVar i j)

/-- Dehomogenisation `X_i ↦ 1`, `X_j ↦ t`. -/
def dehom (i : Fin 2) : MvPolynomial (Fin 2) R →+* Polynomial R :=
  eval₂Hom Polynomial.C (fun k => if k = i then 1 else Polynomial.X)

lemma dehom_Xi (i : Fin 2) : dehom (R := R) i (Xc i) = 1 := by simp [dehom]

lemma dehom_Xj {i j : Fin 2} (hij : i ≠ j) : dehom (R := R) i (Xc j) = Polynomial.X := by
  simp [dehom, Ne.symm hij]

lemma dehom_C (i : Fin 2) (r : R) : dehom i (C r) = Polynomial.C r := by simp [dehom]

/-- `Away(X_i) → R[t]`: dehomogenise numerator and denominator. -/
def awayToChart (i : Fin 2) : Away (P1Grading R) (Xc i) →+* Polynomial R :=
  (IsLocalization.Away.lift (Xc i) (S := Localization.Away (Xc (R := R) i))
    (g := dehom i) (by rw [dehom_Xi]; exact isUnit_one)).comp
    (algebraMap (Away (P1Grading R) (Xc i)) (Localization.Away (Xc i)))

lemma awayToChart_mk (i : Fin 2) (a : MvPolynomial (Fin 2) R) (n : ℕ)
    (hn : Xc i ^ n ∈ Submonoid.powers (Xc (R := R) i)) (z : Away (P1Grading R) (Xc i))
    (hz : z.val = Localization.mk a ⟨Xc i ^ n, hn⟩) :
    awayToChart (R := R) i z = dehom i a := by
  simp only [awayToChart, RingHom.coe_comp, Function.comp_apply]
  rw [HomogeneousLocalization.algebraMap_apply, hz, Localization.mk_eq_mk',
    IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp [dehom_Xi]

lemma awayToChart_chartToAway {i j : Fin 2} (hij : i ≠ j) (p : Polynomial R) :
    awayToChart (R := R) i (chartToAway (R := R) i j p) = p := by
  have : (awayToChart (R := R) i).comp (chartToAway (R := R) i j) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, chartToAway,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.id_apply]
      rw [awayToChart_mk i (C r) 0 ⟨0, by simp⟩ _ (by rw [val_cst]; congr 1)]
      exact dehom_C i r
    · simp only [RingHom.coe_comp, Function.comp_apply, chartToAway,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.id_apply]
      rw [awayToChart_mk i (Xc j) 1 ⟨1, rfl⟩ _ (val_chartVar i j), dehom_Xj hij]
  exact congrArg (fun φ => φ p) this

lemma chartToAway_injective {i j : Fin 2} (hij : i ≠ j) :
    Function.Injective (chartToAway (R := R) i j) :=
  Function.LeftInverse.injective (awayToChart_chartToAway hij)

lemma univ_fin_two {i j : Fin 2} (hij : i ≠ j) : (Finset.univ : Finset (Fin 2)) = {i, j} := by
  ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

lemma chartToAway_surjective {i j : Fin 2} (hij : i ≠ j) :
    Function.Surjective (chartToAway (R := R) i j) := by
  let S : Subalgebra (P1Grading R 0) (Away (P1Grading R) (Xc i)) :=
    { carrier := Set.range (chartToAway (R := R) i j)
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      algebraMap_mem' := by
        intro b
        refine ⟨Polynomial.C (coeff 0 (b : MvPolynomial (Fin 2) R)), ?_⟩
        simp only [chartToAway, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, cst,
          RingHom.coe_comp, Function.comp_apply]
        congr 1
        exact Subtype.ext ((mem_grading_zero_iff _).1 b.2).symm }
  have hadj : Algebra.adjoin (P1Grading R 0) (Set.range (Xc (R := R))) = ⊤ := by
    refine eq_top_iff.2 fun p _ => ?_
    clear ‹p ∈ ⊤›
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact Subalgebra.algebraMap_mem _
        (⟨C a, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C _ a)⟩ : P1Grading R 0)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p k hp => exact mul_mem hp (Algebra.subset_adjoin ⟨k, rfl⟩)
  have htop := Away.adjoin_mk_prod_pow_eq_top (𝒜 := P1Grading R) (Xc_mem i) (Fin 2) Xc hadj
    (fun _ => 1) (fun k => Xc_mem k)
  have hle : ⊤ ≤ S := by
    rw [← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, -, rfl⟩
    refine ⟨Polynomial.X ^ ai j, ?_⟩
    simp only [chartToAway, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow]
    apply HomogeneousLocalization.val_injective
    rw [val_pow, val_chartVar, Away.val_mk, Localization.mk_pow, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [smul_eq_mul, mul_one, univ_fin_two hij] at hai
    rw [Finset.sum_pair hij] at hai
    simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, univ_fin_two hij,
      Finset.prod_pair hij, ← hai]
    ring
  intro z
  exact hle (Set.mem_univ z)

/-- **The standard chart ring isomorphism** `Γ(D₊(X_i), 𝒪) = Away(X_i) ≃+* R[t]`,
`X_j/X_i ↦ t`. -/
def chartEquiv (i j : Fin 2) (hij : i ≠ j) : Away (P1Grading R) (Xc i) ≃+* Polynomial R :=
  (RingEquiv.ofBijective (chartToAway (R := R) i j) ⟨chartToAway_injective hij,
    chartToAway_surjective hij⟩).symm

lemma chartEquiv_symm_apply {i j : Fin 2} (hij : i ≠ j) (p : Polynomial R) :
    (chartEquiv (R := R) i j hij).symm p = chartToAway (R := R) i j p := rfl

lemma chartEquiv_apply {i j : Fin 2} (hij : i ≠ j) (z : Away (P1Grading R) (Xc i)) :
    chartEquiv (R := R) i j hij z = awayToChart (R := R) i z := by
  obtain ⟨p, rfl⟩ := chartToAway_surjective hij z
  rw [← chartEquiv_symm_apply hij, RingEquiv.apply_symm_apply, chartEquiv_symm_apply,
    awayToChart_chartToAway hij]

@[simp] lemma chartEquiv_chartVar {i j : Fin 2} (hij : i ≠ j) :
    chartEquiv (R := R) i j hij (chartVar (R := R) i j) = Polynomial.X := by
  have : (chartEquiv (R := R) i j hij).symm Polynomial.X = chartVar (R := R) i j := by
    simp [chartEquiv_symm_apply, chartToAway]
  rw [← this, RingEquiv.apply_symm_apply]

@[simp] lemma chartEquiv_cst {i j : Fin 2} (hij : i ≠ j) (r : R) :
    chartEquiv (R := R) i j hij (cst (Xc (R := R) i) r) = Polynomial.C r := by
  have : (chartEquiv (R := R) i j hij).symm (Polynomial.C r) = cst (Xc (R := R) i) r := by
    simp [chartEquiv_symm_apply, chartToAway]
  rw [← this, RingEquiv.apply_symm_apply]


variable (R : Type u) [CommRing R]

lemma constZero_bijective : Function.Bijective (constZero (R := R)) := by
  refine ⟨fun r s h => C_injective _ _ (congrArg Subtype.val h), fun b => ?_⟩
  refine ⟨coeff 0 b.1, Subtype.ext ?_⟩
  exact ((mem_grading_zero_iff b.1).1 b.2).symm

/-- `R ≃+* (R[X₀,X₁])₀`. -/
def constZeroEquiv : R ≃+* P1Grading R 0 :=
  RingEquiv.ofBijective (constZero (R := R)) (constZero_bijective R)

/-- **The structure morphism** `ℙ¹_R ⟶ Spec R`. -/
def p1Struct : P1Proj R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (P1Grading R) ≫ Spec.map (CommRingCat.ofHom (constZero (R := R)))

instance : IsIso (Spec.map (CommRingCat.ofHom (constZero (R := R)))) := by
  have : IsIso (CommRingCat.ofHom (constZero (R := R))) :=
    (constZeroEquiv R).toCommRingCatIso.isIso_hom
  infer_instance

lemma algebraMap_zero_comp_constZero :
    (algebraMap (P1Grading R 0) (MvPolynomial (Fin 2) R)).comp (constZero (R := R)) =
      algebraMap R (MvPolynomial (Fin 2) R) := rfl

instance : Algebra.FiniteType (P1Grading R 0) (MvPolynomial (Fin 2) R) := by
  have h : (algebraMap R (MvPolynomial (Fin 2) R)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  rw [← algebraMap_zero_comp_constZero] at h
  exact RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType h)

/-- **`ℙ¹_R → Spec R` is proper.** -/
instance p1Struct_isProper : IsProper (p1Struct R) := by
  unfold p1Struct; infer_instance


end VasiuICM.ProjectiveLine

#print axioms VasiuICM.ProjectiveLine.p1Struct_isProper
#print axioms VasiuICM.ProjectiveLine.chartEquiv_chartVar
#print axioms VasiuICM.ProjectiveLine.chartEquiv_cst
