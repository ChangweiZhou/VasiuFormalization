import RequestProject.Conditional.ActualCompletedLocalTheorem
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Ideal.GoingUp

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Source-derived horizontal localization

This module replaces the historical conclusion-bearing horizontal-localization
wrappers by constructions from factorization and standard localization facts.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

-- Mathlib v4.31 made this algebra structure a definition rather than an instance;
-- it was the instance used here before, so keep it as a local instance.
attribute [local instance] Localization.AtPrime.algebraOfLiesOver


-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


/-
**Horizontal localization, UFD factor extraction.**  This is the explicit
factorization at the multiplicity of the informal horizontal prime: a nonzero
element is the indicated prime power times a factor not divisible by that prime.
-/
theorem exists_pow_mul_not_divisible_of_multiplicity
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {q z : R} (hq : Prime q) (hz : z ≠ 0) :
    ∃ a : R, z = q ^ multiplicity q z * a ∧ ¬ q ∣ a := by
  obtain ⟨n, a, ha⟩ : ∃ n : ℕ, ∃ a : R, z = q^n * a ∧ ¬ q ∣ a := by
    obtain ⟨ n, hn ⟩ := WfDvdMonoid.max_power_factor' hz hq.not_unit;
    exact ⟨ n, hn.choose, hn.choose_spec.2, hn.choose_spec.1 ⟩;
  -- Since $q$ is prime and $q^n \mid z$, the multiplicity of $q$ in $z$ is exactly $n$.
  have h_mult : multiplicity q z = n := by
    apply multiplicity_eq_of_dvd_of_not_dvd;
    · exact ha.1.symm ▸ dvd_mul_right _ _;
    · rw [ ha.1, pow_succ, mul_dvd_mul_iff_left ( pow_ne_zero _ hq.ne_zero ) ] ; aesop;
  exact ⟨ a, h_mult ▸ ha.1, ha.2 ⟩

/-
**Horizontal localization, actual odd square class.**  This is the local
equation obtained in the informal proof by factoring the integral representative
at the horizontal prime and observing that the remaining factor becomes a unit
in the prime localization.
-/
theorem exists_local_odd_squareclass_actual
    {R E : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (Q : QuadraticGenericFiberData (R := R) (E := E)) (q : R)
    (hq : Prime q)
    (hodd : ¬ Even (multiplicity q Q.integralRepresentative)) : by
    let p : Ideal R := Ideal.span {q}
    letI : p.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
    let A := Localization.AtPrime p
    exact ∃ m : ℕ, ∃ u : Aˣ,
      algebraMap R A Q.integralRepresentative =
        (algebraMap R A q) ^ (2 * m + 1) * (u : A) := by
  -- By Lemma exists_pow_mul_not_divisible_of_multiplicity, there exists a such that z = q^ multiplicity q z * a and ¬q ∣ a.
  obtain ⟨a, ha⟩ : ∃ a : R, Q.integralRepresentative = q ^ multiplicity q Q.integralRepresentative * a ∧ ¬q ∣ a := by
    convert exists_pow_mul_not_divisible_of_multiplicity hq _;
    have := Q.integralRepresentative_spec;
    tauto;
  obtain ⟨m, hm⟩ : ∃ m : ℕ, multiplicity q Q.integralRepresentative = 2 * m + 1 := by
    exact Nat.not_even_iff_odd.mp hodd;
  refine' ⟨ m, _, _ ⟩;
  refine' ⟨ Localization.mk a 1, Localization.mk 1 ⟨ a, _ ⟩, _, _ ⟩;
  all_goals norm_num [ Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul ];
  exact fun h => ha.2 ( Ideal.mem_span_singleton.mp h );
  · rw [ ← IsLocalization.mk'_mul ] ; norm_num;
  · rw [ ← IsLocalization.mk'_mul, mul_comm ] ; norm_num;
  · convert congr_arg ( algebraMap R ( Localization.AtPrime ( Ideal.span { q } ) ) ) ha.1 using 1;
    simp +decide [ hm, IsLocalization.mk'_one ]


/-- **Horizontal localization, principal prime.**  This is the prime ideal
`(q)` used in the informal horizontal localization. -/
def horizontalPrimeIdeal {R : Type*} [CommRing R] (q : R) : Ideal R :=
  Ideal.span {q}

/-- **Horizontal localization, primality of `(q)`.**  A horizontal prime element
defines the prime ideal at which the source is localized. -/
-- Lean 4.31 refuses an instance whose argument `hq` cannot be inferred (it could never
-- fire before either), so this is a theorem used explicitly.
theorem horizontalPrimeIdeal_isPrime
    {R : Type*} [CommRing R] [IsDomain R] {q : R} (hq : Prime q) :
    (horizontalPrimeIdeal q).IsPrime :=
  (Ideal.span_singleton_prime hq.ne_zero).2 hq

/-- **Horizontal localization, lying-over prime.**  This is the actual target
prime selected above `(q)` in the informal proof.  It follows from module
finiteness (hence integrality), faithfulness, and lying over. -/
noncomputable def horizontalLyingOverPrime
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    [Module.Finite R E] (q : R) (hq : Prime q) : Ideal E := by
  letI : (horizontalPrimeIdeal q).IsPrime := horizontalPrimeIdeal_isPrime hq
  exact (Ideal.nonempty_primesOver (S := E) (horizontalPrimeIdeal q)).some.1

/-- **Horizontal localization, primality of the lying-over ideal.** -/
instance horizontalLyingOverPrime_isPrime
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    [Module.Finite R E] (q : R) (hq : Prime q) :
    (horizontalLyingOverPrime (E := E) q hq).IsPrime := by
  letI : (horizontalPrimeIdeal q).IsPrime := horizontalPrimeIdeal_isPrime hq
  exact (Ideal.nonempty_primesOver (S := E) (horizontalPrimeIdeal q)).some.2.1

/-- **Horizontal localization, lying-over identity.**  The chosen target prime
contracts to the actual source ideal `(q)`. -/
instance horizontalLyingOverPrime_liesOver
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    [Module.Finite R E] (q : R) (hq : Prime q) :
    (horizontalLyingOverPrime (E := E) q hq).LiesOver (horizontalPrimeIdeal q) := by
  letI : (horizontalPrimeIdeal q).IsPrime := horizontalPrimeIdeal_isPrime hq
  exact (Ideal.nonempty_primesOver (S := E) (horizontalPrimeIdeal q)).some.2.2

/- Mathlib v4.31: instance search now gives `FractionRing (Localization.AtPrime p)` its
`Localization.AtPrime p`-algebra structure through the instance for fraction rings of
algebras over `R`, not the localization's own one.  The two agree. -/
theorem atPrime_fractionRing_algebraMap_eq_v431
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime]
    (a : Localization.AtPrime p) :
    algebraMap (Localization.AtPrime p) (FractionRing (Localization.AtPrime p)) a =
      @algebraMap (Localization.AtPrime p) (FractionRing (Localization.AtPrime p)) _ _
        OreLocalization.instAlgebra a := by
  let A := Localization.AtPrime p
  have h := IsLocalization.ringHom_ext (M := p.primeCompl) (S := A)
    (j := algebraMap A (FractionRing A))
    (k := @algebraMap A (FractionRing A) _ _ OreLocalization.instAlgebra) (by
      ext r
      simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq]
      rw [← IsScalarTower.algebraMap_apply]
      all_goals rfl)
  exact congrArg (fun f : A →+* FractionRing A => f a) h

theorem atPrime_fractionRing_algebra_eq_v431
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime] :
    (inferInstance : Algebra (Localization.AtPrime p) (FractionRing (Localization.AtPrime p))) =
      OreLocalization.instAlgebra :=
  Algebra.algebra_ext _ _ (atPrime_fractionRing_algebraMap_eq_v431 p)

/-
**Horizontal localization, source fraction field.**  The fraction field of
`R_(q)` is canonically equivalent to the fraction field of `R`; this is the
fraction-field localization identification used in the informal diagram.
-/
theorem nonempty_fracAAlgEquivFracR
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime] :
    Nonempty (FractionRing (Localization.AtPrime p) ≃ₐ[Localization.AtPrime p]
      FractionRing R) := by
  -- Mathlib v4.31: instance search now gives `FractionRing (Localization.AtPrime p)` its
  -- `Localization.AtPrime p`-algebra structure through the instance for fraction rings of
  -- algebras over `R`, not the localization's own one.  The two agree, so build the
  -- equivalence with the localization's own structure and transfer it.
  classical
  let A := Localization.AtPrime p
  have key := atPrime_fractionRing_algebraMap_eq_v431 p
  have hE : ∃ E : FractionRing A ≃+* FractionRing R, ∀ a : A,
      E (@algebraMap A (FractionRing A) _ _ OreLocalization.instAlgebra a) =
        algebraMap A (FractionRing R) a := by
    letI : Algebra A (FractionRing A) := OreLocalization.instAlgebra
    let e := IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) (FractionRing R)
    exact ⟨e.toRingEquiv, fun a => e.commutes a⟩
  obtain ⟨E, hE⟩ := hE
  -- Mathlib Dec 2026: `AlgEquiv` records the scalar action itself; the statement's action is the
  -- localization's own, so build the equivalence with that algebra structure.
  letI : Algebra A (FractionRing A) := OreLocalization.instAlgebra
  exact ⟨AlgEquiv.ofCommutes (e := E) hE⟩

noncomputable def fracAAlgEquivFracR
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime] :
    FractionRing (Localization.AtPrime p) ≃ₐ[Localization.AtPrime p]
      FractionRing R :=
  Classical.choice (nonempty_fracAAlgEquivFracR p)

noncomputable def fracAEquivFracR
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime] :
    FractionRing (Localization.AtPrime p) ≃+* FractionRing R :=
  (fracAAlgEquivFracR p).toRingEquiv

/-- **Horizontal localization, target fraction field.**  The fraction field of
the target prime localization is canonically the original target fraction field. -/
noncomputable def fracBEquivFracE
    {E : Type*} [CommRing E] [IsDomain E] (P : Ideal E) [P.IsPrime] :
    FractionRing (Localization.AtPrime P) ≃+* FractionRing E :=
  fracAEquivFracR P

/-- **Horizontal localization, compatibility on source elements.**  The source
fraction-field equivalence sends each localized integral element to the same
element of `Frac(R)`, rather than merely agreeing definitionally. -/
theorem fracAEquivFracR_algebraMap
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime]
    (a : Localization.AtPrime p) :
    fracAEquivFracR p (algebraMap (Localization.AtPrime p)
      (FractionRing (Localization.AtPrime p)) a) =
      algebraMap (Localization.AtPrime p) (FractionRing R) a := by
  -- Mathlib Dec 2026: `commutes` needs the algebra behind the equivalence's scalar action.
  rw [atPrime_fractionRing_algebraMap_eq_v431 p a]
  letI : Algebra (Localization.AtPrime p) (FractionRing (Localization.AtPrime p)) :=
    OreLocalization.instAlgebra
  exact (fracAAlgEquivFracR p).commutes a

/-- **Horizontal localization, normality pullback.**  Normality of the target
ring localizes at the selected horizontal prime, as used to pull the adjusted
root back from the fraction field. -/
theorem normal_horizontalLocalization
    {E : Type*} [CommRing E] [IsDomain E] [IsIntegrallyClosed E]
    (P : Ideal E) [P.IsPrime] : IsIntegrallyClosed (Localization.AtPrime P) := by
  exact isIntegrallyClosed_of_isLocalization _ P.primeCompl (by
    intro x hx
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hzero
    exact hx (by simpa [hzero] using! P.zero_mem))

/-
**Horizontal localization, compatibility of integral maps.**  This is the
commutativity of the integral part of the localization square in the informal
horizontal-prime argument.
-/
theorem horizontalLocalization_algebraMap
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p]
    (r : R) :
    algebraMap (Localization.AtPrime p) (Localization.AtPrime P)
        (algebraMap R (Localization.AtPrime p) r) =
      algebraMap E (Localization.AtPrime P) (algebraMap R E r) := by
  convert ( IsScalarTower.algebraMap_apply R ( Localization.AtPrime p ) ( Localization.AtPrime P ) r ).symm using 1
  -- Mathlib v4.31: the remaining goal is the scalar tower through `E`.
  all_goals first
    | exact (IsScalarTower.algebraMap_apply R E (Localization.AtPrime P) r).symm
    | rfl

/-
**Horizontal localization, ring-hom form of integral compatibility.**
-/
theorem horizontalLocalization_algebraMap_comp
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)).comp
        (algebraMap R (Localization.AtPrime p)) =
      (algebraMap E (Localization.AtPrime P)).comp (algebraMap R E) := by
  ext x
  -- Mathlib v4.31: `convert` leaves the `comp_apply` goals; they hold by definition.
  exact horizontalLocalization_algebraMap p P x

/-
**Horizontal localization, injectivity of the actual localized map.**
-/
theorem horizontalLocalization_algebraMap_injective
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    Function.Injective
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) := by
  intro x y hxy;
  obtain ⟨ s, r, hr, s', r', hr', rfl, rfl ⟩ := IsLocalization.mk'_surjective p.primeCompl x, IsLocalization.mk'_surjective p.primeCompl y;
  obtain ⟨ s', r', hr', rfl, rfl ⟩ := s;
  rw [ IsLocalization.eq ] at *;
  have h_eq : algebraMap E (Localization.AtPrime P) (algebraMap R E (r.2 * s'.1)) = algebraMap E (Localization.AtPrime P) (algebraMap R E (s'.2 * r.1)) := by
    convert congr_arg ( fun x : Localization.AtPrime P => x * ( algebraMap ( Localization.AtPrime p ) ( Localization.AtPrime P ) ( algebraMap R ( Localization.AtPrime p ) ( s'.2 * r.2 ) ) ) ) hxy using 1 <;> simp +decide [ mul_assoc, mul_comm, mul_left_comm ];
    · rw [ ← map_mul, ← map_mul ];
      rw [ ← map_mul, ← map_mul ];
      rw [ mul_left_comm, IsLocalization.mk'_spec ];
      simp +decide [ mul_comm, horizontalLocalization_algebraMap ];
    · rw [ ← mul_assoc, ← RingHom.map_mul ];
      rw [ ← map_mul, ← map_mul ];
      grind +suggestions;
  rw [ IsLocalization.eq_iff_exists P.primeCompl ] at h_eq;
  obtain ⟨ c, hc ⟩ := h_eq;
  have h_eq : algebraMap R E (r.2 * s'.1) = algebraMap R E (s'.2 * r.1) := by
    exact mul_left_cancel₀ ( show ( c : E ) ≠ 0 from fun h => c.2 <| by simp +decide [ h ] ) hc;
  exact ⟨ 1, by simpa [ ← map_mul ] using! h_eq ⟩

/-- **Horizontal localization, induced fraction-field map.**  This is the map
on fraction fields induced by the actual canonical map of prime localizations. -/
noncomputable def rawFracLocalMap
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    FractionRing (Localization.AtPrime p) →+*
      FractionRing (Localization.AtPrime P) :=
  (fracBEquivFracE P).symm.toRingHom.comp
    ((algebraMap (FractionRing R) (FractionRing E)).comp
      (fracAEquivFracR p).toRingHom)

/-- **Horizontal localization, actual fraction-field extension.**  This is the
genuine extension of the injective canonical map `R_p → E_P`, obtained from the
universal property of the fraction field. -/
noncomputable def actualFracLocalMap
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    FractionRing (Localization.AtPrime p) →+*
      FractionRing (Localization.AtPrime P) := by
  let g : Localization.AtPrime p →+* FractionRing E :=
    (algebraMap (Localization.AtPrime P) (FractionRing E)).comp
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime P))
  exact (fracBEquivFracE P).symm.toRingHom.comp
    ((IsFractionRing.lift (g := g)
      ((IsFractionRing.injective (Localization.AtPrime P)
          (FractionRing E)).comp
        (horizontalLocalization_algebraMap_injective p P))).comp
      (fracAEquivFracR p).toRingHom)

/-
**Horizontal localization, extension compatibility.**  The actual
fraction-field map restricts to the canonical map of prime localizations.
-/
theorem actualFracLocalMap_algebraMap
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p]
    (a : Localization.AtPrime p) :
    actualFracLocalMap p P
        (algebraMap (Localization.AtPrime p)
          (FractionRing (Localization.AtPrime p)) a) =
      algebraMap (Localization.AtPrime P)
        (FractionRing (Localization.AtPrime P))
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime P) a) := by
  unfold actualFracLocalMap;
  simp +decide [ Function.comp, IsFractionRing.lift_algebraMap, fracAEquivFracR_algebraMap, fracBEquivFracE ];
  convert ( fracAEquivFracR_algebraMap P _ ).symm using 1;
  rw [ ← RingEquiv.symm_apply_eq ]

/-- **Horizontal localization, uniqueness before conjugating.**  The lift from
`R_p` to `Frac(E)` is the original generic fraction-field map. -/
theorem actualFracLift_eq_genericMap
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    let g : Localization.AtPrime p →+* FractionRing E :=
      (algebraMap (Localization.AtPrime P) (FractionRing E)).comp
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime P))
    IsFractionRing.lift (g := g)
      ((IsFractionRing.injective (Localization.AtPrime P)
          (FractionRing E)).comp
        (horizontalLocalization_algebraMap_injective p P) :
          Function.Injective g) =
      algebraMap (FractionRing R) (FractionRing E) := by
  dsimp only
  apply IsFractionRing.ringHom_ext (A := R)
  intro r
  rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime p) (FractionRing R)]
  rw [IsFractionRing.lift_algebraMap]
  simp only [RingHom.comp_apply]
  rw [horizontalLocalization_algebraMap p P r]
  rw [← IsScalarTower.algebraMap_apply E (Localization.AtPrime P) (FractionRing E)]
  rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) (FractionRing R)]
  rw [← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing E)]
  exact IsScalarTower.algebraMap_apply R E (FractionRing E) r

/-
**Horizontal localization, identification of fraction maps.**  Uniqueness
of fraction-field extensions identifies the actual map with the previously
constructed conjugated map.
-/
theorem actualFracLocalMap_eq_rawFracLocalMap
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    actualFracLocalMap p P = rawFracLocalMap p P := by
  -- Mathlib Dec 2026: `grind +suggestions` does not finish; the lift is the generic map.
  have h := actualFracLift_eq_genericMap p P
  simp only at h
  unfold actualFracLocalMap rawFracLocalMap
  simp only
  rw [h]

/-- **Horizontal localization, actual fraction-field algebra.** -/
noncomputable def actualFracLocalAlgebra
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    Algebra (FractionRing (Localization.AtPrime p))
      (FractionRing (Localization.AtPrime P)) :=
  (actualFracLocalMap p P).toAlgebra

/-- **Horizontal localization, canonical fraction-field algebra.**  This is the
legacy algebra structure represented through the conjugated map. -/
noncomputable instance fracLocalAlgebra
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    Algebra (FractionRing (Localization.AtPrime p))
      (FractionRing (Localization.AtPrime P)) :=
  (rawFracLocalMap p P).toAlgebra

/-- **Horizontal localization, induced fraction-field algebra map.** -/
noncomputable def fracLocalMap
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    FractionRing (Localization.AtPrime p) →+*
      FractionRing (Localization.AtPrime P) :=
  rawFracLocalMap p P

/-
**Horizontal localization, the full fraction-field square.**  This is the
commutative square comparing the original generic extension with the actual
prime localizations in the informal argument.
-/
theorem horizontalLocalization_fractionField_square_commutes
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    (fracBEquivFracE P).toRingHom.comp (fracLocalMap p P) =
      (algebraMap (FractionRing R) (FractionRing E)).comp
        (fracAEquivFracR p).toRingHom := by
  exact RingHom.ext fun x => by
    simp +decide [fracLocalMap, rawFracLocalMap]

/-
**Horizontal localization, inverse transport through the fraction square.**
This is the rewrite used in the informal proof to transport a global square
class into the two localized fraction fields.
-/
/-- **Horizontal localization, actual fraction-field square.**  This is the
informal localization square stated with the genuine fraction-field extension. -/
theorem actualFractionField_square_commutes
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p] :
    (fracBEquivFracE P).toRingHom.comp (actualFracLocalMap p P) =
      (algebraMap (FractionRing R) (FractionRing E)).comp
        (fracAEquivFracR p).toRingHom := by
  rw [actualFracLocalMap_eq_rawFracLocalMap]
  exact horizontalLocalization_fractionField_square_commutes p P

/-- **Horizontal localization, actual inverse root transport.** -/
theorem actualHorizontalLocalization_root_transport
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p]
    (z : FractionRing R) :
    (fracBEquivFracE P).symm
        (algebraMap (FractionRing R) (FractionRing E) z) =
      actualFracLocalMap p P ((fracAEquivFracR p).symm z) := by
  rw [actualFracLocalMap_eq_rawFracLocalMap]
  unfold rawFracLocalMap
  aesop

/-- **Horizontal localization, legacy conjugated inverse transport.** -/
theorem horizontalLocalization_root_transport
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (p : Ideal R) [p.IsPrime] (P : Ideal E) [P.IsPrime] [P.LiesOver p]
    (z : FractionRing R) :
    (fracBEquivFracE P).symm
        (algebraMap (FractionRing R) (FractionRing E) z) =
      fracLocalMap p P ((fracAEquivFracR p).symm z) := by
  unfold fracLocalMap rawFracLocalMap
  aesop

/-
**Horizontal localization, local odd square-class equation.**  This is the
explicit equation obtained in the informal argument by combining the global
integral representative with the odd local factorization
`q^(2m+1) = q * (q^m)^2`.
-/
theorem local_squareclass_equation
    {R E : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (Q : QuadraticGenericFiberData (R := R) (E := E))
    (q : R) (hq : Prime q) : by
    let p := horizontalPrimeIdeal q
    letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
    let A := Localization.AtPrime p
    exact ∀ (m : ℕ) (u : Aˣ),
      algebraMap R A Q.integralRepresentative =
          (algebraMap R A q) ^ (2 * m + 1) * (u : A) →
      let qA : A := algebraMap R A q
      let s := Q.integralRepresentative_spec.choose
      (fracAEquivFracR p).symm Q.z =
        algebraMap A (FractionRing A) (qA * (u : A)) *
          (algebraMap A (FractionRing A) (qA ^ m) *
            (fracAEquivFracR p).symm s) ^ 2 := by
  intro p A m u hu qA s
  generalize_proofs at *;
  have := ‹∃ s : FractionRing R, Q.integralRepresentative ≠ 0 ∧ s ≠ 0 ∧ Q.z = _›.choose_spec.2.2;
  have hz0 : (fracAEquivFracR p).symm (algebraMap R (FractionRing R) Q.integralRepresentative) = algebraMap A (FractionRing A) (algebraMap R A Q.integralRepresentative) := by
    convert fracAEquivFracR_algebraMap p ( algebraMap R A Q.integralRepresentative ) |> Eq.symm using 1;
    simp +decide [ IsScalarTower.algebraMap_eq R A ( FractionRing R ) ];
    exact RingEquiv.symm_apply_eq (fracAEquivFracR p)
  convert congr_arg ( fun x : FractionRing A => x * ( ( fracAEquivFracR p ).symm s ) ^ 2 ) hz0 using 1;
  · rw [ this, map_mul, map_pow ];
  · simp +decide [ hu, pow_add, pow_mul, mul_pow ];
    ring!

/-
**Horizontal localization, elementary adjusted-root division.**  This is the
field calculation in the informal proof: from `x² = c d²` with `d ≠ 0`, the
quotient `x/d` has square `c`.
-/
theorem exists_adjustedRoot_of_squareclassEquation
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x c : L) (d : K) (hd : d ≠ 0)
    (h : x ^ 2 = c * (algebraMap K L d) ^ 2) :
    ∃ t : L, t ^ 2 = c := by
  use x / algebraMap K L d;
  rw [ div_pow, h, mul_div_cancel_right₀ _ ( pow_ne_zero 2 ( by simpa ) ) ]

/-
**Horizontal localization, the vertical prime is inverted.**  In the
informal argument, two nonassociated prime elements define distinct height-one
primes, so the vertical uniformizer is outside `(q)` and becomes a unit in
`R_(q)`.
-/
theorem verticalElement_isUnit_at_horizontalPrime
    {R : Type*} [CommRing R] [IsDomain R]
    {q π : R} (hq : Prime q) (hπ : Prime π)
    (horiz : ¬ Associated q π) : by
    let p := horizontalPrimeIdeal q
    letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
    exact IsUnit (algebraMap R (Localization.AtPrime p) π) := by
  refine' isUnit_iff_exists_inv.mpr ⟨ _, _ ⟩;
  exact Localization.mk 1 ⟨ π, by
    contrapose! horiz; simp_all +decide [ horizontalPrimeIdeal ] ;
    exact hq.associated_of_dvd hπ ( Ideal.mem_span_singleton.mp horiz ) ⟩
  generalize_proofs at *;
  erw [ Localization.mk_mul, mul_comm ] ; aesop

/-
**Horizontal localization, the localized horizontal generator is prime.**
This verifies the prime-element hypothesis used by the informal reduced-fibre
contradiction for the actual source localization.
-/
theorem horizontalGenerator_prime
    {R : Type*} [CommRing R] [IsDomain R]
    {q : R} (hq : Prime q) : by
    let p := horizontalPrimeIdeal q
    letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
    let A := Localization.AtPrime p
    exact Prime (algebraMap R A q) := by
  -- Mathlib v4.31: the old generated proof times out; argue through the maximal ideal.
  intro p A
  haveI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
  have hspan : Ideal.span {algebraMap R A q} = IsLocalRing.maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    change _ = Ideal.map (algebraMap R A) (Ideal.span {q})
    rw [Ideal.map_span, Set.image_singleton]
  have hinj : Function.Injective (algebraMap R A) :=
    IsLocalization.injective A (M := p.primeCompl) (Ideal.primeCompl_le_nonZeroDivisors p)
  have hne : algebraMap R A q ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hq.ne_zero
  have hmax : (Ideal.span {algebraMap R A q}).IsPrime := by
    rw [hspan]; infer_instance
  exact (Ideal.span_singleton_prime hne).mp hmax

/-
**Horizontal localization, residue field at the horizontal generator.**
The quotient of the actual prime localization by its localized generator is
its residue field, as required in the informal reduced-special-fibre argument.
-/
theorem horizontalGenerator_residueField
    {R : Type*} [CommRing R] [IsDomain R]
    {q : R} (hq : Prime q) : by
    let p := horizontalPrimeIdeal q
    letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
    let A := Localization.AtPrime p
    exact IsField (A ⧸ Ideal.span {algebraMap R A q}) := by
  refine' { .. };
  · refine' ⟨ _, _, _ ⟩;
    exact 0;
    exact Ideal.Quotient.mk _ ( algebraMap R _ 1 );
    rw [ Ne.eq_def, eq_comm, Ideal.Quotient.eq_zero_iff_mem ];
    rw [ Ideal.mem_span_singleton ];
    convert horizontalGenerator_prime hq |> fun h => h.not_unit using 1;
    simp +decide [ isUnit_iff_dvd_one ];
  · exact fun x y => mul_comm x y;
  · rintro ⟨ a ⟩ ha;
    -- Since $a$ is not in the maximal ideal, it is a unit in the localization.
    have ha_unit : IsUnit a := by
      contrapose! ha;
      erw [ Ideal.Quotient.eq_zero_iff_mem ];
      convert IsLocalRing.mem_maximalIdeal a |>.mpr ha using 1;
      convert Localization.AtPrime.map_eq_maximalIdeal using 1;
      simp +decide [ Ideal.map_span, horizontalPrimeIdeal ];
    obtain ⟨ b, hb ⟩ := ha_unit.exists_left_inv;
    exact ⟨ Ideal.Quotient.mk _ b, by erw [ mul_comm, Ideal.Quotient.eq ] ; aesop ⟩

/-
**Horizontal localization, transported actual square class.**
-/
theorem rootB_squareclass_actual
    {R E : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (Q : QuadraticGenericFiberData (R := R) (E := E))
    (q : R) (hq : Prime q) : by
    let p := horizontalPrimeIdeal q
    letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
    let A := Localization.AtPrime p
    exact ∀ (P : Ideal E) [P.IsPrime] [P.LiesOver p]
      (m : ℕ) (u : Aˣ),
      algebraMap R A Q.integralRepresentative =
        (algebraMap R A q) ^ (2 * m + 1) * (u : A) →
      let rootB := (fracBEquivFracE P).symm Q.root
      let sA := (fracAEquivFracR p).symm
        Q.integralRepresentative_spec.choose
      let qA : A := algebraMap R A q
      let cA : A := qA * (u : A)
      let dA : FractionRing A := algebraMap A (FractionRing A) (qA ^ m) * sA
      rootB ^ 2 = actualFracLocalMap p P (algebraMap A (FractionRing A) cA) *
        (actualFracLocalMap p P dA) ^ 2 := by
  intro p A hA1 hA2 hA3 hA4 hA5 hA6;
  convert congr_arg ( fun x : FractionRing A => actualFracLocalMap p hA1 x ) ( local_squareclass_equation Q q hq hA4 hA5 hA6 ) using 1;
  · rw [ ← map_pow, Q.root_sq ];
    convert actualHorizontalLocalization_root_transport p hA1 Q.z using 1;
  · simp +decide [ ← mul_pow, ← map_mul, ← map_pow ];
    grind +suggestions

/-- **Horizontal localization, adjusted denominator is nonzero.** -/
theorem dA_ne_zero
    {R E : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (Q : QuadraticGenericFiberData (R := R) (E := E))
    (q : R) (hq : Prime q) : by
    let p := horizontalPrimeIdeal q
    letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
    let A := Localization.AtPrime p
    exact ∀ m : ℕ,
      algebraMap A (FractionRing A) ((algebraMap R A q) ^ m) *
        (fracAEquivFracR p).symm Q.integralRepresentative_spec.choose ≠ 0 := by
  intro p A m
  letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
  apply mul_ne_zero
  · intro h
    have heq := congr_arg (fracAEquivFracR p) h
    have hzero : (algebraMap R (FractionRing R) q) ^ m = 0 := by
      rw [fracAEquivFracR_algebraMap] at heq
      rw [map_pow] at heq
      rw [← IsScalarTower.algebraMap_apply R A (FractionRing R)] at heq
      simpa using! heq
    have hqF : algebraMap R (FractionRing R) q ≠ 0 := by
      simpa using! (IsFractionRing.injective R (FractionRing R)).ne hq.ne_zero
    exact (pow_ne_zero m hqF) hzero
  · intro h
    have := congr_arg (fracAEquivFracR p) h
    exact Q.integralRepresentative_spec.choose_spec.2.1 (by simpa using! this)

/-- **Horizontal localization, actual adjusted root.**  The odd local square
class produces a square root whose coefficient comes through the actual target
prime localization. -/
theorem exists_adjustedRoot_at_horizontal_localization
    {R E : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    [Module.Finite R E]
    (Q : QuadraticGenericFiberData (R := R) (E := E))
    (q : R) (hq : Prime q)
    (hodd : ¬ Even (multiplicity q Q.integralRepresentative)) : by
    let p := horizontalPrimeIdeal q
    letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
    let P := horizontalLyingOverPrime (E := E) q hq
    letI : P.IsPrime := horizontalLyingOverPrime_isPrime q hq
    letI : P.LiesOver p := horizontalLyingOverPrime_liesOver q hq
    let A := Localization.AtPrime p
    let B := Localization.AtPrime P
    exact ∃ (m : ℕ) (u : Aˣ) (t : FractionRing B),
      algebraMap R A Q.integralRepresentative =
        (algebraMap R A q) ^ (2 * m + 1) * (u : A) ∧
      t ^ 2 = algebraMap B (FractionRing B)
        (algebraMap A B (algebraMap R A q * (u : A))) := by
  obtain ⟨m, u, hu⟩ := exists_local_odd_squareclass_actual Q q hq hodd
  let p := horizontalPrimeIdeal q
  letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
  let P := horizontalLyingOverPrime (E := E) q hq
  letI : P.IsPrime := horizontalLyingOverPrime_isPrime q hq
  letI : P.LiesOver p := horizontalLyingOverPrime_liesOver q hq
  let A := Localization.AtPrime p
  let rootB : FractionRing (Localization.AtPrime P) :=
    (fracBEquivFracE P).symm Q.root
  let dA : FractionRing A :=
    algebraMap A (FractionRing A) ((algebraMap R A q) ^ m) *
      (fracAEquivFracR p).symm Q.integralRepresentative_spec.choose
  let md := actualFracLocalMap p P dA
  refine ⟨m, u, rootB / md, hu, ?_⟩
  have hsquare := rootB_squareclass_actual Q q hq P m u hu
  have hd : dA ≠ 0 := dA_ne_zero Q q hq m
  have hmd : md ≠ 0 := by
    dsimp only [md]
    simpa using! (actualFracLocalMap p P).injective.ne hd
  rw [div_pow, hsquare, mul_div_cancel_right₀ _ (pow_ne_zero 2 hmd)]
  haveI : (Ideal.span {q} : Ideal R).IsPrime :=
    (Ideal.span_singleton_prime hq.ne_zero).2 hq
  simpa [p, P, A, horizontalPrimeIdeal] using!
    (actualFracLocalMap_algebraMap p P
      (algebraMap R (Localization.AtPrime (Ideal.span {q})) q *
        (u : Localization.AtPrime (Ideal.span {q}))))

/-
**Horizontal localization, normality pullback with the canonical
prime-localization fraction map.**
-/
theorem adjustedRoot_mem_atPrimeFractionRing
    {E : Type*} [CommRing E] [IsDomain E] [IsIntegrallyClosed E]
    (P : Ideal E) [P.IsPrime]
    {t : FractionRing (Localization.AtPrime P)}
    {c : Localization.AtPrime P}
    (ht : t ^ 2 = algebraMap (Localization.AtPrime P)
      (FractionRing (Localization.AtPrime P)) c) :
    ∃ y : Localization.AtPrime P,
      algebraMap (Localization.AtPrime P)
        (FractionRing (Localization.AtPrime P)) y = t := by
  have := @adjustedRoot_mem_normalization;
  convert this _ using 1;
  rotate_left;
  all_goals try assumption;
  · infer_instance;
  · exact normal_horizontalLocalization P
  -- Mathlib v4.31: the two algebra structures on the fraction field agree.
  all_goals simp only [atPrime_fractionRing_algebraMap_eq_v431] at *
  all_goals first
    | assumption
    | rfl
    | (funext y; rfl)

/-- **Horizontal localization, normality pullback for the actual adjusted
root.**  The adjusted root is represented by an element of the normal target
localization, with its square equation retained in the ring. -/
theorem adjustedLocalRoot_mem_normalLocalization_actual
    {R E : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [IsIntegrallyClosed E]
    [Algebra R E] [FaithfulSMul R E] [Module.Finite R E]
    (Q : QuadraticGenericFiberData (R := R) (E := E))
    (q : R) (hq : Prime q)
    (hodd : ¬ Even (multiplicity q Q.integralRepresentative)) : by
    let p := horizontalPrimeIdeal q
    letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
    let P := horizontalLyingOverPrime (E := E) q hq
    letI : P.IsPrime := horizontalLyingOverPrime_isPrime q hq
    letI : P.LiesOver p := horizontalLyingOverPrime_liesOver q hq
    let A := Localization.AtPrime p
    let B := Localization.AtPrime P
    exact ∃ (m : ℕ) (u : Aˣ) (y : B),
      algebraMap R A Q.integralRepresentative =
        (algebraMap R A q) ^ (2 * m + 1) * (u : A) ∧
      y ^ 2 = algebraMap A B (algebraMap R A q) * algebraMap A B (u : A) := by
  obtain ⟨m, u, t, hu, ht⟩ :=
    exists_adjustedRoot_at_horizontal_localization Q q hq hodd
  obtain ⟨y, hy⟩ := adjustedRoot_mem_atPrimeFractionRing
    (horizontalLyingOverPrime (E := E) q hq) ht
  refine ⟨m, u, y, hu, ?_⟩
  have hinj : Function.Injective
      (algebraMap (Localization.AtPrime
        (horizontalLyingOverPrime (E := E) q hq))
        (FractionRing (Localization.AtPrime
          (horizontalLyingOverPrime (E := E) q hq)))) := by
    intro x z hxz
    have heq := congr_arg
      (fracAEquivFracR (horizontalLyingOverPrime (E := E) q hq)) hxz
    rw [fracAEquivFracR_algebraMap, fracAEquivFracR_algebraMap] at heq
    exact (IsFractionRing.injective
      (Localization.AtPrime (horizontalLyingOverPrime (E := E) q hq))
      (FractionRing E)) heq
  apply hinj
  rw [map_pow, hy, ht, map_mul]

/-- **Horizontal localization, target maximal-ideal membership.**  The image of
the horizontal generator lies in the maximal ideal of the selected lying-over
localization. -/
theorem horizontalGenerator_mem_targetMaximalIdeal
    {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    [Module.Finite R E]
    (q : R) (hq : Prime q) : by
    let p := horizontalPrimeIdeal q
    letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
    let P := horizontalLyingOverPrime (E := E) q hq
    letI : P.IsPrime := horizontalLyingOverPrime_isPrime q hq
    letI : P.LiesOver p := horizontalLyingOverPrime_liesOver q hq
    let A := Localization.AtPrime p
    let B := Localization.AtPrime P
    let qA : A := algebraMap R A q
    exact algebraMap A B qA ∈ IsLocalRing.maximalIdeal B := by
  dsimp only
  rw [← Localization.AtPrime.map_eq_maximalIdeal
    (I := horizontalLyingOverPrime (E := E) q hq)]
  rw [horizontalLocalization_algebraMap]
  apply Ideal.mem_map_of_mem
  have hmem : q ∈ horizontalPrimeIdeal q := Ideal.mem_span_singleton_self q
  rw [← Ideal.mem_comap]
  have hlie : Ideal.comap (algebraMap R E)
      (horizontalLyingOverPrime (E := E) q hq) = horizontalPrimeIdeal q :=
    (horizontalLyingOverPrime_liesOver (E := E) q hq).over.symm
  rw [hlie]
  exact hmem

universe u₁ u₂

/-- **Horizontal localization, atomic iterated-localization theorem.**  This is
the standard one-algebra localization statement used in the informal proof: an
étale map after inverting `s` remains *formally unramified and essentially of
finite type* after localizing at corresponding primes at which `s` is a unit.

**Correction (this is the point at which the earlier `Algebra.Etale` form was
false).**  Localizing an étale map `R[1/s] → E[1/s]` at a prime `p` (of `R`) and a
prime `P` (of `E`) lying over it yields a map of local rings `R_p → E_P` that is
formally étale, but is **not** in general `Algebra.Etale`: the finite-
*presentation* half of `Algebra.Etale` fails, because `E_P` is a localization at a
prime, which need not be a finitely presented `R_p`-algebra.  A concrete
counterexample over the infinite field `k = ℚ` is `R = k[x,y] → E = k[t,y]`
with `x = t² − 1` (finite étale away
from `1 + x`), `p = (x,y)`, `P = (t − 1, y)`: `E_P` is a localization of `E` at a
prime that is not finitely presented over `R_p`.

The genuinely available — and, for the horizontal quadratic step, sufficient —
conclusion is `FormallyUnramified ∧ EssFiniteType`.  This is exactly what the
reduced-special-fibre obstruction
(`Verified.no_square_eq_prime_mul_unit_of_unramified_localization`) consumes:
reducedness of `E_P / q E_P` needs only formal unramifiedness and essential
finiteness of type over the residue field, never finite presentation. -/
structure UnramifiedEssFiniteTypeAwayToPrimeLocalizationPackage
    (R : Type u₁) (E : Type u₂) [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] : Prop where
  /-- Formal unramifiedness and essential finiteness of type pass from a
  principal open to corresponding prime localizations contained in that open. -/
  at_primes : ∀ (s : R) (p : Ideal R) [p.IsPrime]
    (P : Ideal E) [P.IsPrime] [P.LiesOver p],
    IsUnit (algebraMap R (Localization.AtPrime p) s) →
    EtaleAwayFromUniformizer R E s →
    Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime P) ∧
      Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime P)

/-- **Horizontal localization, iterated-localization theorem.**  The atomic
package above is always available: formal unramifiedness and essential finiteness
of type on the principal open `D(s)` localize further to every pair of
corresponding prime local rings lying in that open.

Proof outline.  Write `Rs = R[1/s]`, `Es = E[1/s]`; the hypothesis gives
`Algebra.Etale Rs Es`, hence `FormallyUnramified Rs Es` and `FiniteType Rs Es`.
Since `s ∉ p` (as `s` is a unit in `R_p`) and hence `algebraMap R E s ∉ P`, the
local rings `R_p` and `E_P` are localizations of `R`, resp. `E`, and `E_P` is in
particular a localization of `Es`.  Composing
`R → Rs → Es → E_P` (localization, the étale-away hypothesis, localization)
gives `FormallyUnramified R E_P` and `EssFiniteType R E_P`; descending the base
along the localization `R → R_p` (`FormallyUnramified.of_restrictScalars`,
`EssFiniteType.of_comp`) gives the two conclusions over `R_p`. -/
theorem unramifiedEssFiniteTypeAwayToPrimeLocalizationPackage
    (R : Type u₁) (E : Type u₂) [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] :
    UnramifiedEssFiniteTypeAwayToPrimeLocalizationPackage R E := by
  refine ⟨fun s p _ P _ _ hunit hAway => ?_⟩
  -- The étale-away hypothesis, unfolded on `Rs = R[1/s] → Es = E[1/s]`.
  letI algRsEs : Algebra (Localization.Away s) (Localization.Away (algebraMap R E s)) :=
    (Localization.awayMap (algebraMap R E) s).toAlgebra
  haveI hEt : Algebra.Etale (Localization.Away s) (Localization.Away (algebraMap R E s)) := hAway
  haveI : Algebra.FormallyUnramified (Localization.Away s)
      (Localization.Away (algebraMap R E s)) := inferInstance
  haveI : Algebra.FiniteType (Localization.Away s)
      (Localization.Away (algebraMap R E s)) := inferInstance
  -- `s ∉ p` (as `s` is a unit in `R_p`), and hence `algebraMap R E s ∉ P`.
  have hsp : s ∉ p :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p s).mp hunit
  have hsP : algebraMap R E s ∉ P := by
    rw [← Ideal.mem_comap, ← Ideal.under_def, ← P.over_def p]
    exact hsp
  have hleE : Submonoid.powers (algebraMap R E s) ≤ P.primeCompl := Submonoid.powers_le.mpr hsP
  -- `E_P` is a localization of `Es`.
  letI algEsEP : Algebra (Localization.Away (algebraMap R E s)) (Localization.AtPrime P) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _
      (Submonoid.powers (algebraMap R E s)) P.primeCompl hleE
  haveI towerEsEP : IsScalarTower E (Localization.Away (algebraMap R E s))
      (Localization.AtPrime P) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _
      (Submonoid.powers (algebraMap R E s)) P.primeCompl hleE
  haveI isLocEsEP : IsLocalization
      ((P.primeCompl).map (algebraMap E (Localization.Away (algebraMap R E s))))
      (Localization.AtPrime P) :=
    IsLocalization.isLocalization_of_submonoid_le _ _
      (Submonoid.powers (algebraMap R E s)) P.primeCompl hleE
  -- `R`-algebra structures on the localizations of `E` (taken through `E`), together
  -- with the base towers `R → E → (–)`.  These are *not* canonical instances in
  -- Mathlib (a localization of `E` is only automatically an `E`-algebra), so we fix
  -- them here as the ones coming from `R → E`.
  -- Scalar towers linking `R` through `Rs`/`Es` to `E_P` (all localization maps commute).
  haveI towerRRsEs : IsScalarTower R (Localization.Away s)
      (Localization.Away (algebraMap R E s)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply R E (Localization.Away (algebraMap R E s)),
        RingHom.algebraMap_toAlgebra, Localization.awayMap, IsLocalization.Away.map,
        IsLocalization.map_eq]
  haveI towerREsEP : IsScalarTower R (Localization.Away (algebraMap R E s))
      (Localization.AtPrime P) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply R E (Localization.AtPrime P),
        IsScalarTower.algebraMap_apply R E (Localization.Away (algebraMap R E s)),
        IsScalarTower.algebraMap_apply E (Localization.Away (algebraMap R E s))
          (Localization.AtPrime P)]
  -- `FormallyUnramified R E_P` and `EssFiniteType R E_P` via `R → Rs → Es → E_P`.
  haveI : Algebra.FormallyUnramified R (Localization.Away s) :=
    Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers s)
  haveI : Algebra.EssFiniteType R (Localization.Away s) :=
    Algebra.EssFiniteType.of_isLocalization (Localization.Away s) (Submonoid.powers s)
  haveI : Algebra.FormallyUnramified R (Localization.Away (algebraMap R E s)) :=
    Algebra.FormallyUnramified.comp R (Localization.Away s) (Localization.Away (algebraMap R E s))
  haveI : Algebra.EssFiniteType R (Localization.Away (algebraMap R E s)) :=
    Algebra.EssFiniteType.comp R (Localization.Away s) (Localization.Away (algebraMap R E s))
  haveI : Algebra.FormallyUnramified (Localization.Away (algebraMap R E s))
      (Localization.AtPrime P) :=
    Algebra.FormallyUnramified.of_isLocalization
      ((P.primeCompl).map (algebraMap E (Localization.Away (algebraMap R E s))))
  haveI : Algebra.EssFiniteType (Localization.Away (algebraMap R E s))
      (Localization.AtPrime P) :=
    Algebra.EssFiniteType.of_isLocalization (Localization.AtPrime P)
      ((P.primeCompl).map (algebraMap E (Localization.Away (algebraMap R E s))))
  haveI : Algebra.FormallyUnramified R (Localization.AtPrime P) :=
    Algebra.FormallyUnramified.comp R (Localization.Away (algebraMap R E s))
      (Localization.AtPrime P)
  haveI : Algebra.EssFiniteType R (Localization.AtPrime P) :=
    Algebra.EssFiniteType.comp R (Localization.Away (algebraMap R E s)) (Localization.AtPrime P)
  -- Descend the base along the localization `R → R_p`.
  refine ⟨Algebra.FormallyUnramified.of_restrictScalars R (Localization.AtPrime p) _,
    Algebra.EssFiniteType.of_comp R (Localization.AtPrime p) _⟩

/-- **Horizontal localization, unramifiedness inherited from the vertical open.**
This applies the iterated-localization theorem to the actual source prime and the
actual lying-over target prime from the informal argument.  The conclusion is
`FormallyUnramified ∧ EssFiniteType` of `R_(q) → E_P` — the correct, provable
substitute for the (false) `Algebra.Etale` form; see
`unramifiedEssFiniteTypeAwayToPrimeLocalizationPackage`. -/
theorem unramifiedEssFiniteTypeAtHorizontalLocalization_of_etaleAway
    {R : Type u₁} {E : Type u₂} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    [Module.Finite R E]
    (L : UnramifiedEssFiniteTypeAwayToPrimeLocalizationPackage R E)
    {q π : R} (hq : Prime q) (hπ : Prime π)
    (horiz : ¬ Associated q π)
    (hAway : EtaleAwayFromUniformizer R E π) : by
    let p := horizontalPrimeIdeal q
    letI : p.IsPrime := horizontalPrimeIdeal_isPrime hq
    let P := horizontalLyingOverPrime (E := E) q hq
    letI : P.IsPrime := horizontalLyingOverPrime_isPrime q hq
    letI : P.LiesOver p := horizontalLyingOverPrime_liesOver q hq
    exact Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime P) ∧
      Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime P) := by
  letI : (horizontalPrimeIdeal q).IsPrime := horizontalPrimeIdeal_isPrime hq
  exact L.at_primes π (horizontalPrimeIdeal q)
    (horizontalLyingOverPrime (E := E) q hq)
    (verticalElement_isUnit_at_horizontalPrime hq hπ horiz) hAway
/-- **Horizontal localization, odd multiplicity contradicts étaleness away
from the vertical prime.** -/
theorem quadratic_oddMultiplicity_not_etaleAway_actual
    {R : Type u₁} {E : Type u₂} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [IsIntegrallyClosed E]
    [Algebra R E] [FaithfulSMul R E] [Module.Finite R E]
    (L : UnramifiedEssFiniteTypeAwayToPrimeLocalizationPackage R E)
    (Q : QuadraticGenericFiberData (R := R) (E := E))
    (π q : R) (hπ : Prime π) (hq : Prime q)
    (horiz : ¬ Associated q π)
    (hodd : ¬ Even (multiplicity q Q.integralRepresentative)) :
    ¬ EtaleAwayFromUniformizer R E π := by
  intro hAway
  obtain ⟨m, u, y, hu, hy⟩ :=
    adjustedLocalRoot_mem_normalLocalization_actual Q q hq hodd
  letI : (horizontalPrimeIdeal q).IsPrime := horizontalPrimeIdeal_isPrime hq
  letI : (horizontalLyingOverPrime (E := E) q hq).IsPrime :=
    horizontalLyingOverPrime_isPrime q hq
  letI : (horizontalLyingOverPrime (E := E) q hq).LiesOver
      (horizontalPrimeIdeal q) := horizontalLyingOverPrime_liesOver q hq
  letI : FaithfulSMul
      (Localization.AtPrime (horizontalPrimeIdeal q))
      (Localization.AtPrime (horizontalLyingOverPrime (E := E) q hq)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (horizontalLocalization_algebraMap_injective
        (horizontalPrimeIdeal q)
        (horizontalLyingOverPrime (E := E) q hq))
  obtain ⟨hFU, hEFT⟩ := unramifiedEssFiniteTypeAtHorizontalLocalization_of_etaleAway L hq hπ horiz hAway
  haveI := hFU
  haveI := hEFT
  exact no_square_eq_prime_mul_unit_of_unramified_localization
    (horizontalGenerator_prime hq) (horizontalGenerator_residueField hq)
    (horizontalGenerator_mem_targetMaximalIdeal q hq) u.isUnit y hy

/-- **Horizontal localization, source-derived parity.**  Étaleness away from
the vertical uniformizer forces even multiplicity at every nonassociated
horizontal prime, exactly as in the informal argument. -/
theorem horizontalEven_of_etaleAwayUniformizer_sourceDerived
    {R : Type u₁} {E : Type u₂} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [IsIntegrallyClosed E]
    [Algebra R E] [FaithfulSMul R E] [Module.Finite R E]
    (L : UnramifiedEssFiniteTypeAwayToPrimeLocalizationPackage R E)
    (Q : QuadraticGenericFiberData (R := R) (E := E))
    (π : R) (hπ : Prime π)
    (hAway : EtaleAwayFromUniformizer R E π) :
    HorizontalEvenMultiplicity Q.integralRepresentative π := by
  intro q hq horiz
  by_contra hodd
  exact quadratic_oddMultiplicity_not_etaleAway_actual
    L Q π q hπ hq horiz hodd hAway

end VasiuICM.Conditional