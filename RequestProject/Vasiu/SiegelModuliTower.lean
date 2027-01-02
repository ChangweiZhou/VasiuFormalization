import RequestProject.Vasiu.StandardModularGL2PrimeToPPrincipalLevel

/-!
# Step 6: Siegel Moduli Tower Spine (Milestone M2)

Formalizes the generic/integral level-`N` (`(N, p) = 1`, `N ≥ 3`) index system over `ℤ_{(p)}`,
the symplectic similitude group `GSp(2g, R)` (modeled on `Fin g ⊕ Fin g` with the standard
alternating block form `J_g = [[0, I_g], [-I_g, 0]]`), principal congruence subgroups
`K_g^p(N) ≤ GSp(2g, 𝔸_f^p)` and `K_g(N) ≤ GSp(2g, ℤ)`, antitonicity under divisibility
`N ∣ M`, conjugation invariance (hence `GSp(2g, ℤ̂^p)` Hecke transition compatibility on
finite-level quotients), and the `g = 1` specialization aligning `GL₂(R)` with `GSp₂(R)`.
-/

noncomputable section

namespace VasiuICM
namespace SiegelModuliTower

/-! ## 1. Standard symplectic form and `GSp(2g, R)` -/

/-- Index type for the standard symplectic space of rank `2g`. -/
abbrev SymplecticIdx (g : ℕ) := Fin g ⊕ Fin g

/-- The standard alternating symplectic matrix `J_g = [[0, I_g], [-I_g, 0]]`. -/
def standardJ (g : ℕ) (R : Type*) [CommRing R] :
    Matrix (SymplecticIdx g) (SymplecticIdx g) R :=
  Matrix.fromBlocks 0 1 (-1) 0

@[simp]
theorem standardJ_transpose (g : ℕ) (R : Type*) [CommRing R] :
    (standardJ g R).transpose = -standardJ g R := by
  ext i j
  cases i <;> cases j <;> simp [standardJ, Matrix.fromBlocks, Matrix.one_apply, eq_comm]

theorem standardJ_mul_self (g : ℕ) (R : Type*) [CommRing R] :
    standardJ g R * standardJ g R = -(1 : Matrix (SymplecticIdx g) (SymplecticIdx g) R) := by
  ext i j
  cases i <;> cases j <;>
    simp [standardJ, Matrix.fromBlocks_multiply, Matrix.one_apply]

/-- Predicate that `M ∈ GL(2g, R)` preserves `J_g` up to a unit similitude factor `ν ∈ Rˣ`. -/
def IsGSpMatrix {g : ℕ} {R : Type*} [CommRing R]
    (M : Matrix.GeneralLinearGroup (SymplecticIdx g) R) : Prop :=
  ∃ ν : Rˣ,
    (M : Matrix (SymplecticIdx g) (SymplecticIdx g) R).transpose *
        standardJ g R * (M : Matrix (SymplecticIdx g) (SymplecticIdx g) R) =
      (ν : R) • standardJ g R

/-- The general symplectic group `GSp(2g, R)` as a subgroup of `GL(2g, R)`. -/
def gspSubgroup (g : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (SymplecticIdx g) R) where
  carrier := {M | IsGSpMatrix M}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro A B ⟨ν₁, h₁⟩ ⟨ν₂, h₂⟩
    refine ⟨ν₁ * ν₂, ?_⟩
    calc
      ((A * B : Matrix.GeneralLinearGroup (SymplecticIdx g) R) :
          Matrix (SymplecticIdx g) (SymplecticIdx g) R).transpose *
          standardJ g R *
          ((A * B : Matrix.GeneralLinearGroup (SymplecticIdx g) R) :
            Matrix (SymplecticIdx g) (SymplecticIdx g) R)
          = (B : Matrix _ _ R).transpose *
              ((A : Matrix _ _ R).transpose * standardJ g R * (A : Matrix _ _ R)) *
              (B : Matrix _ _ R) := by
            simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (B : Matrix _ _ R).transpose * ((ν₁ : R) • standardJ g R) * (B : Matrix _ _ R) := by
            rw [h₁]
      _ = (ν₁ : R) • ((B : Matrix _ _ R).transpose * standardJ g R * (B : Matrix _ _ R)) := by
            simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = (ν₁ : R) • ((ν₂ : R) • standardJ g R) := by rw [h₂]
      _ = ((ν₁ * ν₂ : Rˣ) : R) • standardJ g R := by simp [smul_smul]
  inv_mem' := by
    rintro A ⟨ν, hν⟩
    refine ⟨ν⁻¹, ?_⟩
    have hL : (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val.transpose *
        (A.val.transpose * standardJ g R * A.val) *
        (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val = standardJ g R := by
      calc
        (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val.transpose *
            (A.val.transpose * standardJ g R * A.val) *
            (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val
            = (A.val * (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val).transpose *
                standardJ g R *
                (A.val * (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val) := by
              rw [Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
        _ = standardJ g R := by
              have h1 : A.val * (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val = 1 :=
                Units.mul_inv A
              rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hν] at hL
    have hL' : (ν : R) •
        ((A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val.transpose *
          standardJ g R *
          (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val) = standardJ g R := by
      simpa [Matrix.mul_smul, Matrix.smul_mul] using hL
    calc
      (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val.transpose *
          standardJ g R *
          (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val
          = ((ν⁻¹ : Rˣ) : R) • ((ν : R) •
              ((A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val.transpose *
                standardJ g R *
                (A⁻¹ : Matrix.GeneralLinearGroup (SymplecticIdx g) R).val)) := by
            simp [smul_smul]
      _ = ((ν⁻¹ : Rˣ) : R) • standardJ g R := by rw [hL']

/-- Carrier type of `GSp(2g, R)`. -/
abbrev GSpGroup (g : ℕ) (R : Type*) [CommRing R] :=
  gspSubgroup g R

/-- For `g ≥ 1`, the similitude factor `ν ∈ Rˣ` is uniquely determined by `M ∈ GSp(2g, R)`. -/
theorem similitude_unique {g : ℕ} (hg : 0 < g) {R : Type*} [CommRing R]
    {M : Matrix.GeneralLinearGroup (SymplecticIdx g) R} {ν₁ ν₂ : Rˣ}
    (h₁ : M.val.transpose * standardJ g R * M.val = (ν₁ : R) • standardJ g R)
    (h₂ : M.val.transpose * standardJ g R * M.val = (ν₂ : R) • standardJ g R) :
    ν₁ = ν₂ := by
  have heq : (ν₁ : R) • standardJ g R = (ν₂ : R) • standardJ g R := h₁.symm.trans h₂
  have h0 := congrArg
    (fun X : Matrix (SymplecticIdx g) (SymplecticIdx g) R =>
      X (Sum.inl ⟨0, hg⟩) (Sum.inr ⟨0, hg⟩)) heq
  apply Units.ext
  simpa [standardJ, Matrix.fromBlocks, Matrix.one_apply] using h0

/-- The similitude character `ν : GSp(2g, R) →* Rˣ` for `g ≥ 1`. -/
def similitudeHom {g : ℕ} (hg : 0 < g) (R : Type*) [CommRing R] :
    GSpGroup g R →* Rˣ where
  toFun M := Classical.choose M.property
  map_one' := by
    have h1ex : IsGSpMatrix (1 : Matrix.GeneralLinearGroup (SymplecticIdx g) R) :=
      (1 : GSpGroup g R).property
    exact similitude_unique hg (Classical.choose_spec h1ex) (by simp)
  map_mul' A B := by
    have hABex : IsGSpMatrix (A * B : GSpGroup g R).val := (A * B).property
    have hAex : IsGSpMatrix A.val := A.property
    have hBex : IsGSpMatrix B.val := B.property
    let νA : Rˣ := Classical.choose hAex
    let νB : Rˣ := Classical.choose hBex
    have hA : A.val.val.transpose * standardJ g R * A.val.val = (νA : R) • standardJ g R :=
      Classical.choose_spec hAex
    have hB : B.val.val.transpose * standardJ g R * B.val.val = (νB : R) • standardJ g R :=
      Classical.choose_spec hBex
    apply similitude_unique hg (Classical.choose_spec hABex)
    calc
      ((A * B : GSpGroup g R).val.val).transpose * standardJ g R * (A * B : GSpGroup g R).val.val
          = B.val.val.transpose * (A.val.val.transpose * standardJ g R * A.val.val) * B.val.val := by
            simp [Subgroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul,
              Matrix.mul_assoc]
      _ = B.val.val.transpose * ((νA : R) • standardJ g R) * B.val.val := by rw [hA]
      _ = (νA : R) • (B.val.val.transpose * standardJ g R * B.val.val) := by
            simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = (νA : R) • ((νB : R) • standardJ g R) := by rw [hB]
      _ = ((νA * νB : Rˣ) : R) • standardJ g R := by simp [smul_smul]

/-- Functoriality of `GSp(2g, -)` along any ring homomorphism `φ : R →+* S`. -/
def mapGSp {g : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    GSpGroup g R →* GSpGroup g S where
  toFun M :=
    ⟨Units.map φ.mapMatrix.toMonoidHom M.val, by
      rcases M.property with ⟨ν, hν⟩
      refine ⟨Units.map φ.toMonoidHom ν, ?_⟩
      have hmap := congrArg φ.mapMatrix hν
      have hJ : φ.mapMatrix (standardJ g R) = standardJ g S := by
        ext i j
        cases i <;> cases j <;> simp [standardJ, Matrix.fromBlocks, Matrix.one_apply]
      have hT : (φ.mapMatrix M.val.val).transpose = φ.mapMatrix M.val.val.transpose := by
        ext i j; rfl
      rw [map_mul, map_mul, ← hT, hJ] at hmap
      change (φ.mapMatrix M.val.val).transpose * standardJ g S * φ.mapMatrix M.val.val =
        (φ ν) • standardJ g S
      rw [hmap, ← hJ]
      ext i j
      simp [RingHom.mapMatrix_apply, map_mul]⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext; ext i j
    simp [Matrix.one_apply]
  map_mul' A B := by
    apply Subtype.ext; apply Units.ext
    change φ.mapMatrix (A.val.val * B.val.val) =
      φ.mapMatrix A.val.val * φ.mapMatrix B.val.val
    exact map_mul φ.mapMatrix A.val.val B.val.val

/-! ## 2. Level-`N` index system (`N ≥ 3`, `(N, p) = 1`) over `ℤ_{(p)}` -/

/-- Prime-to-`p` fine Siegel level index: `N ≥ 3` and `gcd(N, p) = 1`. -/
structure SiegelLevelIndex (p : ℕ) where
  N : ℕ
  three_le : 3 ≤ N
  coprime_p : Nat.Coprime N p
  deriving DecidableEq

namespace SiegelLevelIndex

theorem ne_zero {p : ℕ} (c : SiegelLevelIndex p) : c.N ≠ 0 :=
  Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) c.three_le)

/-- Divisibility order on Siegel level indices (`c ≤ d ↔ c.N ∣ d.N`). -/
instance instLE (p : ℕ) : LE (SiegelLevelIndex p) where
  le c d := c.N ∣ d.N

theorem le_iff_dvd {p : ℕ} {c d : SiegelLevelIndex p} : c ≤ d ↔ c.N ∣ d.N := Iff.rfl

instance instPreorder (p : ℕ) : Preorder (SiegelLevelIndex p) where
  le := (· ≤ ·)
  le_refl c := dvd_refl c.N
  le_trans _ _ _ h₁ h₂ := dvd_trans h₁ h₂

/-- Common refinement `lcm(c.N, d.N)` making `SiegelLevelIndex p` a directed system. -/
def sup {p : ℕ} (c d : SiegelLevelIndex p) : SiegelLevelIndex p where
  N := Nat.lcm c.N d.N
  three_le := by
    have hpos : 0 < Nat.lcm c.N d.N := Nat.lcm_pos (Nat.pos_of_ne_zero c.ne_zero)
      (Nat.pos_of_ne_zero d.ne_zero)
    exact le_trans c.three_le (Nat.le_of_dvd hpos (Nat.dvd_lcm_left c.N d.N))
  coprime_p :=
    Nat.Coprime.coprime_dvd_left
      (Nat.lcm_dvd (dvd_mul_right c.N d.N) (dvd_mul_left d.N c.N))
      (c.coprime_p.mul_left d.coprime_p)

theorem le_sup_left {p : ℕ} (c d : SiegelLevelIndex p) : c ≤ c.sup d :=
  Nat.dvd_lcm_left c.N d.N

theorem le_sup_right {p : ℕ} (c d : SiegelLevelIndex p) : d ≤ c.sup d :=
  Nat.dvd_lcm_right c.N d.N

end SiegelLevelIndex

/-! ## 3. Away-from-`p` integral `GSp(2g, 𝔸_f^p)` and principal congruence subgroups `K_g^p(N)` -/

/-- Entrywise integrality of a matrix and its inverse in `𝔸_f^p`. -/
def gspAwayFromPMatrixIntegral {g p : ℕ} {hp : p.Prime}
    (M : GSpGroup g (RationalAwayFromPAdeleRing p hp)) : Prop :=
  (∀ i j : SymplecticIdx g,
    M.val.val i j ∈ rationalAwayFromPIntegralSet p hp) ∧
  (∀ i j : SymplecticIdx g,
    (M⁻¹).val.val i j ∈ rationalAwayFromPIntegralSet p hp)

/-- Principal congruence condition `M ≡ I (mod N)` away from `p`. -/
def gspAwayFromPMatrixPrincipalCongruent {g p : ℕ} {hp : p.Prime} (N : ℕ)
    (M : GSpGroup g (RationalAwayFromPAdeleRing p hp)) : Prop :=
  ∀ i j : SymplecticIdx g,
    awayFromPIntegralMultiple p hp N (M.val.val i j - if i = j then 1 else 0)

private theorem awayFromPIntegralSet_sum_mem {p : ℕ} {hp : p.Prime} {ι : Type*} [Fintype ι]
    {f : ι → RationalAwayFromPAdeleRing p hp}
    (hf : ∀ i, f i ∈ rationalAwayFromPIntegralSet p hp) :
    (∑ i, f i) ∈ rationalAwayFromPIntegralSet p hp := by
  classical
  refine Finset.sum_induction f (fun x => x ∈ rationalAwayFromPIntegralSet p hp)
    (fun _ _ => RationalAwayFromPIntegralSet.add_mem)
    RationalAwayFromPIntegralSet.zero_mem
    (fun i _ => hf i)

private theorem awayFromPIntegralMultiple_sum {p : ℕ} {hp : p.Prime} {N : ℕ} {ι : Type*}
    [Fintype ι] {f : ι → RationalAwayFromPAdeleRing p hp}
    (hf : ∀ i, awayFromPIntegralMultiple p hp N (f i)) :
    awayFromPIntegralMultiple p hp N (∑ i, f i) := by
  classical
  refine Finset.sum_induction f (awayFromPIntegralMultiple p hp N)
    (fun _ _ => AwayFromPIntegralMultiple.add)
    (AwayFromPIntegralMultiple.zero p hp N)
    (fun i _ => hf i)

/-- The integral maximal compact subgroup `GSp(2g, ℤ̂^p) ≤ GSp(2g, 𝔸_f^p)`. -/
def gspAwayFromPIntegralLevel (g p : ℕ) (hp : p.Prime) :
    Subgroup (GSpGroup g (RationalAwayFromPAdeleRing p hp)) where
  carrier := {M | gspAwayFromPMatrixIntegral M}
  one_mem' := by
    constructor <;> intro i j
    · by_cases h : i = j <;> simp [h, RationalAwayFromPIntegralSet.one_mem,
        RationalAwayFromPIntegralSet.zero_mem]
    · by_cases h : i = j <;> simp [h, RationalAwayFromPIntegralSet.one_mem,
        RationalAwayFromPIntegralSet.zero_mem]
  mul_mem' := by
    intro A B hA hB
    constructor
    · intro i j
      change (A.val.val * B.val.val) i j ∈ rationalAwayFromPIntegralSet p hp
      rw [Matrix.mul_apply]
      exact awayFromPIntegralSet_sum_mem fun k =>
        RationalAwayFromPIntegralSet.mul_mem (hA.1 i k) (hB.1 k j)
    · intro i j
      have hinv : ((A * B)⁻¹).val.val = (B⁻¹).val.val * (A⁻¹).val.val := by
        simp [mul_inv_rev]
      rw [hinv, Matrix.mul_apply]
      exact awayFromPIntegralSet_sum_mem fun k =>
        RationalAwayFromPIntegralSet.mul_mem (hB.2 i k) (hA.2 k j)
  inv_mem' := fun hA => ⟨hA.2, by simpa using hA.1⟩

/-- The principal congruence subgroup `K_g^p(N) ≤ GSp(2g, 𝔸_f^p)`. -/
def gspAwayFromPPrincipalLevel (g p : ℕ) (hp : p.Prime) (N : ℕ) :
    Subgroup (GSpGroup g (RationalAwayFromPAdeleRing p hp)) where
  carrier := {M | gspAwayFromPMatrixIntegral M ∧ gspAwayFromPMatrixPrincipalCongruent N M}
  one_mem' := by
    refine ⟨(gspAwayFromPIntegralLevel g p hp).one_mem, fun i j => ?_⟩
    by_cases h : i = j <;> simp [h, AwayFromPIntegralMultiple.zero]
  mul_mem' := by
    intro A B hA hB
    refine ⟨(gspAwayFromPIntegralLevel g p hp).mul_mem hA.1 hB.1, fun i j => ?_⟩
    have hsum : awayFromPIntegralMultiple p hp N
        (∑ k : SymplecticIdx g,
          (A.val.val i k - if i = k then 1 else 0) * B.val.val k j) :=
      awayFromPIntegralMultiple_sum fun k =>
        AwayFromPIntegralMultiple.mul_right (hA.2 i k) (hB.1.1 k j)
    have htot := AwayFromPIntegralMultiple.add hsum (hB.2 i j)
    convert htot using 1
    change (A.val.val * B.val.val) i j - (if i = j then 1 else 0) = _
    rw [Matrix.mul_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  inv_mem' := by
    intro A hA
    refine ⟨(gspAwayFromPIntegralLevel g p hp).inv_mem hA.1, fun i j => ?_⟩
    have hsum : awayFromPIntegralMultiple p hp N
        (∑ k : SymplecticIdx g,
          (A⁻¹).val.val i k * (A.val.val k j - if k = j then 1 else 0)) :=
      awayFromPIntegralMultiple_sum fun k =>
        AwayFromPIntegralMultiple.mul_left (hA.1.2 i k) (hA.2 k j)
    apply AwayFromPIntegralMultiple.neg at hsum
    convert hsum using 1
    have hmul : (A⁻¹).val.val * A.val.val = 1 := Units.inv_mul A.val
    have hentry := congrArg
      (fun X : Matrix (SymplecticIdx g) (SymplecticIdx g) (RationalAwayFromPAdeleRing p hp) =>
        X i j) hmul
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linear_combination hentry

private theorem awayFromPIntegralMultiple_of_dvd {p : ℕ} {hp : p.Prime} {N M : ℕ} (hNM : N ∣ M)
    {x : RationalAwayFromPAdeleRing p hp} (hx : awayFromPIntegralMultiple p hp M x) :
    awayFromPIntegralMultiple p hp N x := by
  obtain ⟨k, rfl⟩ := hNM
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨(k : RationalAwayFromPAdeleRing p hp) * a, ?_, by push_cast; ring⟩
  have hk : (k : RationalAwayFromPAdeleRing p hp) ∈ rationalAwayFromPIntegralSet p hp := by
    induction k with
    | zero => simpa using RationalAwayFromPIntegralSet.zero_mem
    | succ k ih =>
      rw [Nat.cast_succ]
      exact RationalAwayFromPIntegralSet.add_mem ih RationalAwayFromPIntegralSet.one_mem
  exact RationalAwayFromPIntegralSet.mul_mem hk ha

/-- Antitonicity: `N ∣ M ⇒ K_g^p(M) ≤ K_g^p(N)`. -/
theorem gspAwayFromPPrincipalLevel_antitone (g p : ℕ) (hp : p.Prime)
    {c d : SiegelLevelIndex p} (hcd : c ≤ d) :
    gspAwayFromPPrincipalLevel g p hp d.N ≤ gspAwayFromPPrincipalLevel g p hp c.N := by
  intro M hM
  exact ⟨hM.1, fun i j => awayFromPIntegralMultiple_of_dvd hcd (hM.2 i j)⟩

/-- Normality of `K_g^p(N)` in the integral subgroup `GSp(2g, ℤ̂^p)`. -/
theorem gspAwayFromPPrincipalLevel_conj_mem_of_integral
    (g p : ℕ) (hp : p.Prime) (N : ℕ)
    {h k : GSpGroup g (RationalAwayFromPAdeleRing p hp)}
    (hh : h ∈ gspAwayFromPIntegralLevel g p hp)
    (hk : k ∈ gspAwayFromPPrincipalLevel g p hp N) :
    h * k * h⁻¹ ∈ gspAwayFromPPrincipalLevel g p hp N := by
  refine ⟨(gspAwayFromPIntegralLevel g p hp).mul_mem
      ((gspAwayFromPIntegralLevel g p hp).mul_mem hh hk.1)
      ((gspAwayFromPIntegralLevel g p hp).inv_mem hh), fun i j => ?_⟩
  have hhh : h.val.val * (h⁻¹).val.val = 1 := Units.mul_inv h.val
  have hmul : (h * k * h⁻¹).val.val - 1 =
      h.val.val * (k.val.val - 1) * (h⁻¹).val.val := by
    change h.val.val * k.val.val * (h⁻¹).val.val - 1 = _
    calc
      h.val.val * k.val.val * (h⁻¹).val.val - 1
          = h.val.val * k.val.val * (h⁻¹).val.val -
              h.val.val * 1 * (h⁻¹).val.val := by rw [Matrix.mul_one, hhh]
      _ = h.val.val * (k.val.val - 1) * (h⁻¹).val.val := by
            simp [Matrix.mul_sub, Matrix.sub_mul]
  have hentry :
      (h * k * h⁻¹).val.val i j - (if i = j then 1 else 0) =
      ∑ a : SymplecticIdx g, ∑ b : SymplecticIdx g,
        h.val.val i a *
          (k.val.val a b - (if a = b then 1 else 0)) *
          (h⁻¹).val.val b j := by
    have := congrArg
      (fun M : Matrix (SymplecticIdx g) (SymplecticIdx g) (RationalAwayFromPAdeleRing p hp) => M i j)
      hmul
    rw [Matrix.sub_apply, Matrix.one_apply] at this
    rw [this, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hentry]
  refine awayFromPIntegralMultiple_sum fun a => awayFromPIntegralMultiple_sum fun b => ?_
  exact AwayFromPIntegralMultiple.mul_right
    (AwayFromPIntegralMultiple.mul_left (hh.1 i a) (hk.2 a b))
    (hh.2 b j)

/-! ## 4. Away-from-`p` Hecke action compatibility -/

/-- Away-from-`p` Hecke compatibility for a transition morphism between principal Siegel levels:
conjugation by `h ∈ GSp(2g, 𝔸_f^p)` maps `K_g^p(d.N)` into `K_g^p(c.N)`. -/
def HeckeCompatible (g p : ℕ) (hp : p.Prime) (c d : SiegelLevelIndex p)
    (h : GSpGroup g (RationalAwayFromPAdeleRing p hp)) : Prop :=
  ∀ k ∈ gspAwayFromPPrincipalLevel g p hp d.N,
    h * k * h⁻¹ ∈ gspAwayFromPPrincipalLevel g p hp c.N

/-- Any integral element `h ∈ GSp(2g, ℤ̂^p)` satisfies Hecke compatibility whenever `c ≤ d`. -/
theorem heckeCompatible_of_integral (g p : ℕ) (hp : p.Prime)
    {c d : SiegelLevelIndex p} (hcd : c ≤ d)
    {h : GSpGroup g (RationalAwayFromPAdeleRing p hp)}
    (hh : h ∈ gspAwayFromPIntegralLevel g p hp) :
    HeckeCompatible g p hp c d h := by
  intro k hk
  exact gspAwayFromPPrincipalLevel_antitone g p hp hcd
    (gspAwayFromPPrincipalLevel_conj_mem_of_integral g p hp d.N hh hk)

/-! ## 5. Specialization at `g = 1` (`GSp₂ = GL₂`) -/

/-- Equivalence identifying `SymplecticIdx 1 = Fin 1 ⊕ Fin 1` with `Fin 2`. -/
def idxOneEquiv : SymplecticIdx 1 ≃ Fin 2 where
  toFun
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  invFun i := if i = 0 then Sum.inl 0 else Sum.inr 0
  left_inv
    | Sum.inl i => by fin_cases i; rfl
    | Sum.inr i => by fin_cases i; rfl
  right_inv i := by fin_cases i <;> rfl

/-- Every `2 × 2` matrix reindexed to `SymplecticIdx 1` preserves `standardJ 1 R` with multiplier
`det A`. -/
theorem gl2_reindex_preserves_standardJ {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    (Matrix.reindex idxOneEquiv.symm idxOneEquiv.symm A).transpose *
      standardJ 1 R *
      Matrix.reindex idxOneEquiv.symm idxOneEquiv.symm A =
      A.det • standardJ 1 R := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [idxOneEquiv, standardJ, Matrix.fromBlocks, Matrix.mul_apply,
      Matrix.det_fin_two, Fintype.sum_sum_type, Fin.sum_univ_one] <;> ring

/-! ## 6. Integral principal congruence subgroups `K_g(N) ≤ GSp(2g, ℤ)` -/

/-- The integral principal congruence subgroup `K_g(N) = {M ∈ GSp(2g, ℤ) | M ≡ I (mod N)}`. -/
def gspIntPrincipalLevel (g N : ℕ) : Subgroup (GSpGroup g ℤ) where
  carrier := {M | ∀ i j : SymplecticIdx g, (N : ℤ) ∣ (M.val.val i j - if i = j then 1 else 0)}
  one_mem' := by
    intro i j
    by_cases h : i = j <;> simp [h]
  mul_mem' := by
    intro A B hA hB i j
    have hsum : (N : ℤ) ∣ ∑ k : SymplecticIdx g,
        (A.val.val i k - if i = k then 1 else 0) * B.val.val k j :=
      Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hA i k) _
    have htot := dvd_add hsum (hB i j)
    convert htot using 1
    change (A.val.val * B.val.val) i j - (if i = j then 1 else 0) = _
    rw [Matrix.mul_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  inv_mem' := by
    intro A hA i j
    have hsum : (N : ℤ) ∣ -(∑ k : SymplecticIdx g,
        (A⁻¹).val.val i k * (A.val.val k j - if k = j then 1 else 0)) :=
      dvd_neg.mpr (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hA k j) _)
    convert hsum using 1
    have hmul : (A⁻¹).val.val * A.val.val = 1 := Units.inv_mul A.val
    have hentry := congrArg
      (fun X : Matrix (SymplecticIdx g) (SymplecticIdx g) ℤ => X i j) hmul
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linear_combination hentry

/-- Antitonicity of integral principal congruence subgroups: `K_g(M) ≤ K_g(N)` for `N ∣ M`. -/
theorem gspIntPrincipalLevel_antitone (g : ℕ) {N M : ℕ} (hNM : N ∣ M) :
    gspIntPrincipalLevel g M ≤ gspIntPrincipalLevel g N :=
  fun _ hk i j => dvd_trans (Int.natCast_dvd_natCast.mpr hNM) (hk i j)

end SiegelModuliTower
end VasiuICM

#print axioms VasiuICM.SiegelModuliTower.gspAwayFromPPrincipalLevel_antitone
#print axioms VasiuICM.SiegelModuliTower.gspAwayFromPPrincipalLevel_conj_mem_of_integral
#print axioms VasiuICM.SiegelModuliTower.heckeCompatible_of_integral
#print axioms VasiuICM.SiegelModuliTower.gl2_reindex_preserves_standardJ
#print axioms VasiuICM.SiegelModuliTower.gspIntPrincipalLevel_antitone
