import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.NumberField.Frobenius.Kummer.LocalUnit
import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.FieldTheory.PowerDescent
import TauCeti.NumberTheory.Cyclotomic.PowerDescent

/-!
# Chevalley's congruence theorem for units (towards [De1, 1.15.2]), via Tau Ceti

Bridge file: the only place that imports Tau Ceti's Chebotarev density theorem, its Kummer local
unit criterion and its power-descent lemmas (Tau Ceti 8da081f, Apache 2.0).

Step 1 (`exists_not_pow_adicCompletion`): in a number field `L` containing a primitive `N`-th root
of unity, an element that is not an `N`-th power fails to be an `N`-th power in `L_w` for some
finite place `w` outside any given finite set, with `N ∉ w` and `a` a `w`-unit. Proof: a root `α`
of `X ^ N - a` in a splitting field `M` is moved by some `σ ∈ Gal(M/L)`; Chebotarev gives a place
outside the bad set whose Frobenius class is that of `σ`; at it the Kummer criterion
(`IsArithFrobAt.apply_eq_self_iff_exists_pow_eq_adicCompletion`) says `a` is not a local
`N`-th power.
-/

noncomputable section

open NumberField IsDedekindDomain Polynomial

namespace VasiuICM.Chevalley

variable {L : Type} [Field L] [NumberField L]

/-- **Kummer + Chebotarev.** -/
theorem exists_not_pow_adicCompletion {N : ℕ} (hN : 0 < N) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ N)
    {a : L} (ha : a ≠ 0) (hnot : ¬∃ y : L, y ^ N = a)
    {T : Set (HeightOneSpectrum (𝓞 L))} (hT : T.Finite) :
    ∃ w : HeightOneSpectrum (𝓞 L), w ∉ T ∧ (N : 𝓞 L) ∉ w.asIdeal ∧ w.valuation L a = 1 ∧
      ¬∃ b : w.adicCompletion L, b ^ N = algebraMap L (w.adicCompletion L) a := by
  classical
  set f : L[X] := X ^ N - C a with hf
  let M := f.SplittingField
  have hsep : f.Separable := separable_X_pow_sub_C a (by exact_mod_cast hN.ne') ha
  haveI : IsGalois L M := IsGalois.of_separable_splitting_field hsep
  haveI : NumberField M := NumberField.of_module_finite L M
  have hdeg : f.degree ≠ 0 := by
    rw [hf, degree_X_pow_sub_C hN]; exact_mod_cast hN.ne'
  have hdeg' : (f.map (algebraMap L M)).degree ≠ 0 := by rwa [degree_map]
  obtain ⟨α, hα⟩ := (SplittingField.splits f).exists_eval_eq_zero hdeg'
  have hαN : α ^ N = algebraMap L M a := by
    simpa [hf, sub_eq_zero] using hα
  have hαnot : α ∉ Set.range (algebraMap L M) := by
    rintro ⟨y, rfl⟩
    exact hnot ⟨y, (algebraMap L M).injective (by rw [map_pow, hαN])⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : M ≃ₐ[L] M, σ α ≠ α := by
    by_contra h
    push_neg at h
    exact hαnot ((InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (K := M) α).mpr h)
  set B : Set (HeightOneSpectrum (𝓞 L)) :=
    T ∪ {w | (N : 𝓞 L) ∈ w.asIdeal} ∪ {w | w.valuation L a ≠ 1} with hB
  have hBf : B.Finite := by
    refine (hT.union (TauCeti.finite_setOf_mem_asIdeal ?_)).union
      (HeightOneSpectrum.finite_setOfPred_valuation_ne_one ha)
    exact_mod_cast hN.ne'
  obtain ⟨w, hw, hwB⟩ :=
    (Chebotarev.infinite_frobeniusPrimeSet L M (ConjClasses.mk σ)).exists_notMem_finite hBf
  simp only [hB, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hwB
  obtain ⟨⟨hwT, hwN⟩, hwa⟩ := hwB
  refine ⟨w, hwT, hwN, hwa, ?_⟩
  obtain ⟨Q, hQ⟩ := Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw
  have : Q.val.IsPrime := Q.2.1
  have : Q.val.LiesOver w.asIdeal := Q.2.2
  intro hpow
  exact hσ ((IsArithFrobAt.apply_eq_self_iff_exists_pow_eq_adicCompletion hQ hζ hwN hwa
    hαN).mpr hpow)


/-! ## Step 2: assembly over `K` from a descent field -/

/-- A number field `L ⊇ K` with a primitive `N`-th root of unity, `n ∣ N`, such that an element of
`K` that is an `N`-th power in `L` is an `n`-th power in `K`. -/
structure DescentField (K : Type) [Field K] (n : ℕ) where
  L : Type
  [field : Field L]
  [numberField : NumberField L]
  [algebra : Algebra K L]
  N : ℕ
  hN : 0 < N
  dvd : n ∣ N
  ζ : 𝓞 L
  hζ : IsPrimitiveRoot ζ N
  descent : ∀ x : K, (∃ y : L, y ^ N = algebraMap K L x) → ∃ z : K, z ^ n = x

attribute [instance] DescentField.field DescentField.numberField DescentField.algebra

variable {K : Type} [Field K] [NumberField K]

/-- Saturation: an element of `K` whose `n`-th power (`n ≠ 0`) is a unit of `𝓞 K` is a unit of
`𝓞 K`. -/
theorem exists_unit_pow_eq_of_pow_eq {n : ℕ} (hn : n ≠ 0) (u : (𝓞 K)ˣ) {z : K}
    (hz : z ^ n = ((u : 𝓞 K) : K)) : ∃ y : (𝓞 K)ˣ, y ^ n = u := by
  have hint : IsIntegral ℤ z := by
    have hu : IsIntegral ℤ (z ^ n) := by rw [hz]; exact (u : 𝓞 K).isIntegral_coe
    exact IsIntegral.of_pow (Nat.pos_of_ne_zero hn) hu
  set z' : 𝓞 K := ⟨z, hint⟩
  have hz' : z' ^ n = (u : 𝓞 K) := by
    apply RingOfIntegers.ext
    have : ((z' ^ n : 𝓞 K) : K) = z ^ n := by push_cast; rfl
    rw [this, hz]
  have hunit : IsUnit z' := (isUnit_pow_iff hn).mp (hz' ▸ u.isUnit)
  exact ⟨hunit.unit, Units.ext (by simpa using hz')⟩

theorem chevalley_of_descentField {n : ℕ} (hn : n ≠ 0) (D : DescentField K n) :
    ∃ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ ∧
      ∀ u : (𝓞 K)ˣ, (u : 𝓞 K) - 1 ∈ 𝔪 → ∃ y : (𝓞 K)ˣ, y ^ n = u := by
  classical
  obtain ⟨m, hm⟩ := D.dvd
  let G := (𝓞 K)ˣ
  let H : Subgroup G := (powMonoidHom D.N : G →* G).range
  have : Finite (G ⧸ H) := by
    have : IsMulFG (G ⧸ H) := IsMulFG.of_surjective (QuotientGroup.mk' H)
      (QuotientGroup.mk'_surjective H)
    refine CommGroup.finite_of_fg_isMulTorsion (G := G ⧸ H) ?_
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      refine (isOfFinOrder_iff_pow_eq_one).mpr ⟨D.N, D.hN, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨g, rfl⟩
  -- bad classes
  let bad : Set (G ⧸ H) := {q | ¬∃ z : K, z ^ n = ((q.out : 𝓞 K) : K)}
  have hbadf : bad.Finite := Set.toFinite _
  have hw : ∀ q ∈ bad, ∃ w : HeightOneSpectrum (𝓞 D.L), (D.N : 𝓞 D.L) ∉ w.asIdeal ∧
      ¬∃ b : w.adicCompletion D.L, b ^ D.N =
        algebraMap D.L (w.adicCompletion D.L) (algebraMap K D.L ((q.out : 𝓞 K) : K)) := by
    intro q hq
    have hne : algebraMap K D.L ((q.out : 𝓞 K) : K) ≠ 0 := by
      rw [_root_.map_ne_zero]; exact_mod_cast (q.out).ne_zero
    have hnot : ¬∃ y : D.L, y ^ D.N = algebraMap K D.L ((q.out : 𝓞 K) : K) :=
      fun h => hq (D.descent _ h)
    obtain ⟨w, -, hwN, -, hwp⟩ := exists_not_pow_adicCompletion D.hN D.hζ hne hnot Set.finite_empty
    exact ⟨w, hwN, hwp⟩
  choose! wq hwqN hwqp using hw
  let 𝔪 : Ideal (𝓞 K) := ⨅ q ∈ hbadf.toFinset, (wq q).asIdeal.under (𝓞 K)
  refine ⟨𝔪, ?_, ?_⟩
  · have hI : ∀ q, (wq q).asIdeal.under (𝓞 K) ≠ ⊥ := fun q h =>
      (wq q).ne_bot (Ideal.eq_bot_of_under_eq_bot h)
    choose x hxI hx0 using fun q => Submodule.exists_mem_ne_zero_of_ne_bot (hI q)
    intro h𝔪
    have hprod : (∏ q ∈ hbadf.toFinset, x q) ∈ 𝔪 := by
      simp only [𝔪, Submodule.mem_iInf]
      intro q hq
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem x hq
      rw [hc]; exact Ideal.mul_mem_right _ _ (hxI q)
    rw [h𝔪, Submodule.mem_bot] at hprod
    exact (Finset.prod_ne_zero_iff.mpr fun q _ => hx0 q) hprod
  · intro u hu
    by_contra hnot
    have hnotK : ¬∃ z : K, z ^ n = ((u : 𝓞 K) : K) := fun ⟨z, hz⟩ =>
      hnot (exists_unit_pow_eq_of_pow_eq hn u hz)
    set q : G ⧸ H := QuotientGroup.mk u
    obtain ⟨h, hh⟩ : ∃ h : G, q.out = u * h ^ D.N := by
      have : (QuotientGroup.mk q.out : G ⧸ H) = QuotientGroup.mk u := q.out_eq
      rw [QuotientGroup.eq] at this
      obtain ⟨h, hh⟩ := this
      refine ⟨h⁻¹, ?_⟩
      simp only [powMonoidHom_apply] at hh
      rw [inv_pow, hh]; group
    have hqbad : q ∈ bad := by
      rintro ⟨z, hz⟩
      apply hnotK
      refine ⟨z * (((h : 𝓞 K) : K) ^ m)⁻¹, ?_⟩
      have hcoe : (((u * h ^ D.N : G) : 𝓞 K) : K) =
          ((u : 𝓞 K) : K) * ((h : 𝓞 K) : K) ^ D.N := by push_cast; rfl
      rw [hh, hcoe] at hz
      have hh0 : ((h : 𝓞 K) : K) ≠ 0 := by exact_mod_cast h.ne_zero
      rw [mul_pow, hz, inv_pow, ← pow_mul, mul_comm m n, ← hm]
      field_simp
    have hmem : (u : 𝓞 K) - 1 ∈ (wq q).asIdeal.under (𝓞 K) := by
      have := hu
      simp only [𝔪, Submodule.mem_iInf] at this
      exact this q (by simpa using hqbad)
    -- `u` is a local `N`-th power at `wq q`
    set w := wq q
    set a : 𝓞 D.L := algebraMap (𝓞 K) (𝓞 D.L) (u : 𝓞 K)
    have ha1 : a - 1 ∈ w.asIdeal := by
      have : algebraMap (𝓞 K) (𝓞 D.L) ((u : 𝓞 K) - 1) ∈ w.asIdeal := hmem
      simpa [a] using this
    have ha : a ∉ w.asIdeal := fun haw => w.isPrime.ne_top
      ((Ideal.eq_top_iff_one _).mpr (by simpa using w.asIdeal.sub_mem haw ha1))
    obtain ⟨x, hx⟩ := (w.exists_pow_eq_adicCompletion_iff (K := D.L) (hwqN q hqbad) ha).mpr
      ⟨1, by rw [one_pow, eq_comm, ← map_one (Ideal.Quotient.mk w.asIdeal),
        Ideal.Quotient.eq]; exact ha1⟩
    apply hwqp q hqbad
    refine ⟨x * algebraMap D.L (w.adicCompletion D.L) (algebraMap K D.L ((h : 𝓞 K) : K)), ?_⟩
    have hcoe : (((q.out : 𝓞 K) : K)) = ((u : 𝓞 K) : K) * ((h : 𝓞 K) : K) ^ D.N := by
      rw [hh]; push_cast; rfl
    have hxa : algebraMap (𝓞 D.L) (w.adicCompletion D.L) a =
        algebraMap D.L (w.adicCompletion D.L) (algebraMap K D.L ((u : 𝓞 K) : K)) := by
      rw [IsScalarTower.algebraMap_apply (𝓞 D.L) D.L (w.adicCompletion D.L)]
      rfl
    rw [mul_pow, hx]
    erw [hxa]
    rw [hcoe, map_mul, map_mul, map_pow, map_pow]

/-! ## Step 3: descent fields for prime powers -/

/-- For `p` odd, or `p = 2` with `i ∈ K`: `L = K(μ_{p^e})`, `N = p ^ e`. -/
def descentFieldCyclotomic (p e : ℕ) [hp : Fact p.Prime] (hK : p ≠ 2 ∨ ∃ i : K, i ^ 2 = -1) :
    DescentField K (p ^ e) where
  L := CyclotomicField (p ^ e) K
  N := p ^ e
  hN := pow_pos hp.out.pos e
  dvd := dvd_rfl
  ζ := (IsCyclotomicExtension.zeta_spec (p ^ e) K (CyclotomicField (p ^ e) K)).toInteger
  hζ := (IsCyclotomicExtension.zeta_spec (p ^ e) K (CyclotomicField (p ^ e) K)).toInteger_isPrimitiveRoot
  descent x := by
    rintro ⟨y, hy⟩
    exact TauCeti.exists_pow_eq_of_isCyclotomicExtension (M := K) (L := CyclotomicField (p ^ e) K)
      (e := e) le_rfl hK hy

/-- A primitive fourth root of unity squares to `-1`. -/
theorem sq_eq_neg_one_of_isPrimitiveRoot_four {F : Type*} [Field F] {ζ : F}
    (hζ : IsPrimitiveRoot ζ 4) : ζ ^ 2 = -1 :=
  (hζ.pow_of_dvd (by norm_num) (by norm_num : 2 ∣ 4)).eq_neg_one_of_two_right

/-- The number field `K(i)` contains no primitive `2 ^ (k + 1)`-th root of unity for
`k = torsionOrder K(i)`. -/
theorem not_isPrimitiveRoot_two_pow_torsionOrder (F : Type) [Field F] [NumberField F] (ζ : F) :
    ¬IsPrimitiveRoot ζ (2 ^ (Units.torsionOrder F + 1)) := by
  intro h
  have hd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot h
  have hle := Nat.le_of_dvd (Units.torsionOrder_pos F) hd
  have hlt : Units.torsionOrder F < 2 ^ (Units.torsionOrder F + 1) :=
    (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  omega

/-- For `p = 2`: `L₁ = K(i)`, `k = torsionOrder L₁`, `L = L₁(μ_{2^(k+e)})`, `N = 2 ^ (k + e)`. -/
def descentFieldTwo (e : ℕ) : DescentField K (2 ^ e) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L₁ := CyclotomicField 4 K
  let k := Units.torsionOrder L₁
  haveI : IsGalois K L₁ := IsCyclotomicExtension.isGalois {4} K L₁
  { L := CyclotomicField (2 ^ (k + e)) L₁
    N := 2 ^ (k + e)
    hN := pow_pos (by norm_num) _
    dvd := pow_dvd_pow 2 (Nat.le_add_left e k)
    ζ := (IsCyclotomicExtension.zeta_spec (2 ^ (k + e)) L₁
      (CyclotomicField (2 ^ (k + e)) L₁)).toInteger
    hζ := (IsCyclotomicExtension.zeta_spec (2 ^ (k + e)) L₁
      (CyclotomicField (2 ^ (k + e)) L₁)).toInteger_isPrimitiveRoot
    descent x := by
      rintro ⟨y, hy⟩
      have hi : ∃ i : L₁, i ^ 2 = -1 :=
        ⟨_, sq_eq_neg_one_of_isPrimitiveRoot_four (IsCyclotomicExtension.zeta_spec 4 K L₁)⟩
      rw [IsScalarTower.algebraMap_apply K L₁ (CyclotomicField (2 ^ (k + e)) L₁)] at hy
      obtain ⟨z₁, hz₁⟩ := TauCeti.exists_pow_eq_of_isCyclotomicExtension (p := 2)
        (M := L₁) (L := CyclotomicField (2 ^ (k + e)) L₁) (e := k + e) le_rfl (Or.inr hi) hy
      exact TauCeti.exists_pow_eq_of_forall_not_isPrimitiveRoot (K := K) (L := L₁) Nat.prime_two
        (not_isPrimitiveRoot_two_pow_torsionOrder L₁) hz₁ }

/-- **Chevalley's theorem for a prime power.** -/
theorem chevalley_primePow (p e : ℕ) [hp : Fact p.Prime] :
    ∃ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ ∧
      ∀ u : (𝓞 K)ˣ, (u : 𝓞 K) - 1 ∈ 𝔪 → ∃ y : (𝓞 K)ˣ, y ^ (p ^ e) = u := by
  have hn : p ^ e ≠ 0 := (pow_pos hp.out.pos e).ne'
  by_cases h2 : p = 2
  · subst h2; exact chevalley_of_descentField hn (descentFieldTwo e)
  · exact chevalley_of_descentField hn (descentFieldCyclotomic p e (Or.inl h2))

/-! ## Step 4: general `n` -/

theorem exists_pow_mul_of_coprime {G : Type*} [CommGroup G] {a b : ℕ} (hab : a.Coprime b)
    {u ya yb : G} (ha : ya ^ a = u) (hb : yb ^ b = u) : ∃ y : G, y ^ (a * b) = u := by
  refine ⟨yb ^ (Nat.gcdA a b) * ya ^ (Nat.gcdB a b), ?_⟩
  have hbez : (a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b = 1 := by
    have := Nat.gcd_eq_gcd_ab a b
    rw [hab.gcd_eq_one] at this
    exact_mod_cast this.symm
  rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul]
  calc yb ^ (Nat.gcdA a b * ((a * b : ℕ) : ℤ)) * ya ^ (Nat.gcdB a b * ((a * b : ℕ) : ℤ))
      = (yb ^ (b : ℤ)) ^ ((a : ℤ) * Nat.gcdA a b) * (ya ^ (a : ℤ)) ^ ((b : ℤ) * Nat.gcdB a b) := by
        rw [← zpow_mul, ← zpow_mul]; push_cast; ring_nf
    _ = u ^ ((a : ℤ) * Nat.gcdA a b) * u ^ ((b : ℤ) * Nat.gcdB a b) := by
        rw [zpow_natCast, zpow_natCast, ha, hb]
    _ = u := by rw [← zpow_add, hbez, zpow_one]

/-- **Chevalley's congruence theorem for units** (Chevalley 1951; the input [De1, 1.15.2] of
Deligne's proof of [De1, 1.15], as far as its outline shows). For a number field `K` and `n ≥ 1`
there is a nonzero ideal `𝔪` of `𝓞 K` such that every unit congruent to `1` modulo `𝔪` is the
`n`-th power of a unit. -/
theorem chevalley {n : ℕ} (hn : n ≠ 0) :
    ∃ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ ∧
      ∀ u : (𝓞 K)ˣ, (u : 𝓞 K) - 1 ∈ 𝔪 → ∃ y : (𝓞 K)ˣ, y ^ n = u := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ =>
    haveI : Fact p.Prime := ⟨hp⟩
    exact chevalley_primePow p k
  | zero => exact absurd rfl hn
  | one => exact ⟨⊤, top_ne_bot, fun u _ => ⟨u, pow_one u⟩⟩
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨𝔪a, ha0, hma⟩ := iha (by omega)
    obtain ⟨𝔪b, hb0, hmb⟩ := ihb (by omega)
    refine ⟨𝔪a ⊓ 𝔪b, ?_, fun u hu => ?_⟩
    · intro h
      have : 𝔪a * 𝔪b = ⊥ := le_bot_iff.mp (h ▸ Ideal.mul_le_inf)
      rcases Ideal.mul_eq_bot.mp this with h' | h'
      exacts [ha0 h', hb0 h']
    · obtain ⟨ya, hya⟩ := hma u (Ideal.mem_inf.mp hu).1
      obtain ⟨yb, hyb⟩ := hmb u (Ideal.mem_inf.mp hu).2
      exact exists_pow_mul_of_coprime hab hya hyb

end VasiuICM.Chevalley
