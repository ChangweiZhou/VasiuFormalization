import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Basic
import RequestProject.Vasiu.ModularCurveComplexUniformization
import RequestProject.Vasiu.ModularCurveShimuraDatum

/-!
# The `GSp_{2g}` Shimura datum and symplectic Hodge filtration (Step 5C)

Formalizes over arbitrary commutative rings `R` (and over `ℚ`, `ℝ`, `ℂ`):
1. The standard `2g × 2g` symplectic matrix `J_g g R = fromBlocks 0 1 (-1) 0 = -Matrix.J (Fin g) R`
   with `J_gᵀ = -J_g`, `J_g * J_g = -1`, `det J_g = 1`, and `IsUnit J_g`.
2. The general symplectic similitude group `GSp g R ≤ GL(Fin g ⊕ Fin g, R)` with unique
   similitude multiplier `ν : GSp g R →* Rˣ` (`g > 0`) satisfying `Mᵀ * J_g * M = ν(M) • J_g`,
   and `ker ν = symplecticGroup (Fin g) R`.
3. The Siegel Hodge domain `SiegelHodgeDomain g` of polarized complex structures `I` with
   `I² = -1`, `Iᵀ * J_g * I = J_g`, and positive definite symmetric form `xᵀ (J_g * I) y > 0`,
   with the conjugation `MulAction` of `GSpPos g` (`ν > 0`).
4. The weight-`{(-1,0),(0,-1)}` symplectic Hodge filtration `F⁰ = ker(I_ℂ - i • 1) ⊂ V_ℂ`,
   proving `J_g`-isotropy of `F⁰` and `F̄⁰`, and the direct-sum splitting `V_ℂ = F⁰ ⊕ F̄⁰`.
5. Compatibility at `g = 1` with `GL₂(R)` (`Mᵀ * J₁ * M = det(M) • J₁`), `standardSymplecticOn`,
   `GL2DeligneAxioms.J`, and `ModularCurveShimura.HodgeDomain`.
-/

namespace VasiuICM
namespace GSpShimura

open Matrix

/-! ## 1. The standard `2g × 2g` symplectic matrix `J_g` -/

/-- The standard `2g × 2g` symplectic matrix `[[0, I_g], [-I_g, 0]]`, equal to `-Matrix.J (Fin g) R`. -/
def J_g (g : ℕ) (R : Type*) [CommRing R] : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R :=
  -Matrix.J (Fin g) R

theorem J_g_eq_fromBlocks (g : ℕ) (R : Type*) [CommRing R] :
    J_g g R = Matrix.fromBlocks 0 1 (-1) 0 := by
  rw [J_g, Matrix.J, Matrix.fromBlocks_neg]
  simp

@[simp]
theorem map_J_g (g : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (J_g g R).map f = J_g g S := by
  simp [J_g, Matrix.map_neg, Matrix.map_J]

@[simp]
theorem J_g_transpose (g : ℕ) (R : Type*) [CommRing R] :
    (J_g g R)ᵀ = -J_g g R := by
  rw [J_g, Matrix.transpose_neg, Matrix.J_transpose, neg_neg]

theorem J_g_sq (g : ℕ) (R : Type*) [CommRing R] :
    J_g g R * J_g g R = -1 := by
  rw [J_g, neg_mul_neg, Matrix.J_squared]

theorem J_g_inv (g : ℕ) (R : Type*) [CommRing R] :
    (J_g g R)⁻¹ = -J_g g R := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_neg, J_g_sq, neg_neg]

theorem J_g_det_eq_one (g : ℕ) (R : Type*) [CommRing R] :
    (J_g g R).det = 1 := by
  rw [J_g]
  exact SymplecticGroup.det_eq_one
    (SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin g) R))

theorem J_g_isUnit (g : ℕ) (R : Type*) [CommRing R] :
    IsUnit (J_g g R) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (by rw [J_g_det_eq_one]; exact isUnit_one)

/-! ## 2. The general symplectic similitude group `GSp(2g, R)` -/

/-- The matrix equation defining a symplectic similitude with multiplier `c`. -/
def IsSimilitude {g : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) (c : R) : Prop :=
  Mᵀ * J_g g R * M = c • J_g g R

/-- For `g > 0`, the similitude multiplier is uniquely determined by the `(inl 0, inr 0)` entry. -/
theorem similitude_unique {g : ℕ} [NeZero g] {R : Type*} [CommRing R]
    {c₁ c₂ : R} (h : c₁ • J_g g R = c₂ • J_g g R) : c₁ = c₂ := by
  let i0 : Fin g := ⟨0, Nat.pos_of_ne_zero (NeZero.ne g)⟩
  have hent := congrArg (fun A => A (Sum.inl i0) (Sum.inr i0)) h
  simpa [J_g_eq_fromBlocks] using hent

/-- The general symplectic similitude group `GSp(2g, R)` as a subgroup of `GL(2g, R)`. -/
def GSp (g : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) R) where
  carrier := {M | ∃ c : Rˣ, IsSimilitude (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) (c : R)}
  one_mem' := ⟨1, by simp [IsSimilitude]⟩
  mul_mem' := by
    rintro M N ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ * c₂, ?_⟩
    simp only [IsSimilitude, Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul,
      Units.val_mul]
    calc
      (N : Matrix _ _ R)ᵀ * (M : Matrix _ _ R)ᵀ * J_g g R *
          ((M : Matrix _ _ R) * (N : Matrix _ _ R))
          = (N : Matrix _ _ R)ᵀ * ((M : Matrix _ _ R)ᵀ * J_g g R * (M : Matrix _ _ R)) *
              (N : Matrix _ _ R) := by simp only [Matrix.mul_assoc]
      _ = (N : Matrix _ _ R)ᵀ * ((c₁ : R) • J_g g R) * (N : Matrix _ _ R) := by rw [h₁]
      _ = (c₁ : R) • ((N : Matrix _ _ R)ᵀ * J_g g R * (N : Matrix _ _ R)) := by
            simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = (c₁ : R) • ((c₂ : R) • J_g g R) := by rw [h₂]
      _ = ((c₁ : R) * (c₂ : R)) • J_g g R := by rw [smul_smul]
  inv_mem' := by
    rintro M ⟨c, h⟩
    refine ⟨c⁻¹, ?_⟩
    simp only [IsSimilitude, Matrix.GeneralLinearGroup.coe_inv]
    set m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := M.val
    set minv : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := (M⁻¹ : Matrix.GeneralLinearGroup _ _).val
    have hMM : m * minv = 1 := Units.mul_inv M
    have hMMt : minvᵀ * mᵀ = 1 := by
      rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
    have hscaled : J_g g R = (c : R) • (minvᵀ * J_g g R * minv) := by
      calc
        J_g g R
            = (minvᵀ * mᵀ) * J_g g R * (m * minv) := by
                  rw [hMMt, hMM, Matrix.one_mul, Matrix.mul_one]
        _ = minvᵀ * (mᵀ * J_g g R * m) * minv := by simp only [Matrix.mul_assoc]
        _ = minvᵀ * ((c : R) • J_g g R) * minv := by rw [h]
        _ = (c : R) • (minvᵀ * J_g g R * minv) := by
              simp [Matrix.mul_smul, Matrix.smul_mul]
    have := congrArg (fun A => ((c⁻¹ : Rˣ) : R) • A) hscaled
    simpa [smul_smul, minv] using this.symm

/-- The canonical subgroup embedding `GSp(2g, R) ↪ GL(2g, R)`. -/
def gspEmbedding (g : ℕ) (R : Type*) [CommRing R] :
    GSp g R →* Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) R :=
  (GSp g R).subtype

/-- The similitude multiplier homomorphism `ν : GSp(2g, R) →* Rˣ` (for `g > 0`). -/
noncomputable def similitude (g : ℕ) [NeZero g] (R : Type*) [CommRing R] :
    GSp g R →* Rˣ where
  toFun M := Classical.choose M.2
  map_one' := by
    apply Units.ext
    apply similitude_unique (g := g) (R := R)
    have h := Classical.choose_spec (1 : GSp g R).2
    simpa [IsSimilitude] using h.symm
  map_mul' M N := by
    apply Units.ext
    apply similitude_unique (g := g) (R := R)
    set cMN : Rˣ := Classical.choose (M * N).2
    set cM : Rˣ := Classical.choose M.2
    set cN : Rˣ := Classical.choose N.2
    set matM : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := M.1.val
    set matN : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := N.1.val
    have hMN : (matM * matN)ᵀ * J_g g R * (matM * matN) = (cMN : R) • J_g g R :=
      Classical.choose_spec (M * N).2
    have hM : matMᵀ * J_g g R * matM = (cM : R) • J_g g R :=
      Classical.choose_spec M.2
    have hN : matNᵀ * J_g g R * matN = (cN : R) • J_g g R :=
      Classical.choose_spec N.2
    calc
      (cMN : R) • J_g g R
          = (matM * matN)ᵀ * J_g g R * (matM * matN) := hMN.symm
      _ = matNᵀ * (matMᵀ * J_g g R * matM) * matN := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = matNᵀ * ((cM : R) • J_g g R) * matN := by rw [hM]
      _ = (cM : R) • (matNᵀ * J_g g R * matN) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (cM : R) • ((cN : R) • J_g g R) := by rw [hN]
      _ = ((cM * cN : Rˣ) : R) • J_g g R := by
            rw [smul_smul, Units.val_mul]

theorem similitude_spec {g : ℕ} [NeZero g] {R : Type*} [CommRing R] (M : GSp g R) :
    (M.1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R)ᵀ * J_g g R *
      (M.1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) =
      (similitude g R M : R) • J_g g R :=
  Classical.choose_spec M.2

/-- `Sp(2g, R)` is the kernel of the similitude multiplier `ν : GSp(2g, R) →* Rˣ`. -/
theorem mem_ker_similitude_iff {g : ℕ} [NeZero g] {R : Type*} [CommRing R] (M : GSp g R) :
    M ∈ (similitude g R).ker ↔
      (M.1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) ∈ symplecticGroup (Fin g) R := by
  rw [MonoidHom.mem_ker, SymplecticGroup.mem_iff']
  constructor
  · intro h
    have hspec := similitude_spec M
    rw [h, Units.val_one, one_smul] at hspec
    rw [J_g, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at hspec
    exact hspec
  · intro h
    apply Units.ext
    apply similitude_unique (g := g) (R := R)
    rw [← similitude_spec M, J_g, Matrix.mul_neg, Matrix.neg_mul, h, Units.val_one, one_smul]

/-- The positive similitude subgroup `GSp(2g, ℝ)^+ = { M ∈ GSp(2g, ℝ) | ν(M) > 0 }`. -/
def GSpPos (g : ℕ) [NeZero g] : Subgroup (GSp g ℝ) where
  carrier := {M | 0 < (similitude g ℝ M : ℝ)}
  one_mem' := by simp
  mul_mem' := by
    intro M N hM hN
    change 0 < (similitude g ℝ (M * N) : ℝ)
    rw [map_mul, Units.val_mul]
    exact mul_pos hM hN
  inv_mem' := by
    intro M hM
    change 0 < (similitude g ℝ M⁻¹ : ℝ)
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hM

/-! ## 3. The Siegel Hodge domain `SiegelHodgeDomain g` -/

/-- A point of the Siegel Hodge domain: a symplectic complex structure `I` on `ℝ^{2g}`
such that the symmetric form `(x, y) ↦ xᵀ (J_g * I) y` is positive definite. -/
structure SiegelHodgeDomain (g : ℕ) where
  I : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ
  sq : I * I = -1
  symp : Iᵀ * J_g g ℝ * I = J_g g ℝ
  pos : ∀ v : Fin g ⊕ Fin g → ℝ, v ≠ 0 → 0 < dotProduct v ((J_g g ℝ * I).mulVec v)

/-- The bilinear form matrix `J_g * I` is symmetric for every `p : SiegelHodgeDomain g`. -/
theorem SiegelHodgeDomain.polarization_isSymm {g : ℕ} (p : SiegelHodgeDomain g) :
    (J_g g ℝ * p.I).IsSymm := by
  change (J_g g ℝ * p.I)ᵀ = J_g g ℝ * p.I
  rw [Matrix.transpose_mul, J_g_transpose, Matrix.mul_neg]
  have h := congrArg (fun A => A * p.I) p.symp
  simp only [Matrix.mul_assoc, p.sq, Matrix.mul_neg, Matrix.mul_one] at h
  exact h

/-- The standard basepoint `I₀ = -J_g = Matrix.J (Fin g) ℝ` of the Siegel Hodge domain. -/
def standardSiegelPoint (g : ℕ) : SiegelHodgeDomain g where
  I := -J_g g ℝ
  sq := by rw [neg_mul_neg, J_g_sq]
  symp := by
    rw [Matrix.transpose_neg, J_g_transpose, neg_neg, Matrix.mul_neg, J_g_sq,
      neg_mul, neg_neg, Matrix.one_mul]
  pos := by
    intro v hv
    have hJI : J_g g ℝ * (-J_g g ℝ) = 1 := by
      rw [Matrix.mul_neg, J_g_sq, neg_neg]
    rw [hJI, Matrix.one_mulVec]
    have hne : ∃ i, v i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hne
    change 0 < ∑ j : Fin g ⊕ Fin g, v j * v j
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Conjugation action of `GSp(2g, ℝ)^+` on `SiegelHodgeDomain g`. -/
noncomputable def gspPosConj {g : ℕ} [NeZero g] (M : GSpPos g) (p : SiegelHodgeDomain g) :
    SiegelHodgeDomain g :=
  let m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ := M.1.1
  let minv : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ :=
    ((M.1.1⁻¹ : Matrix.GeneralLinearGroup _ _) : Matrix _ _ ℝ)
  let ν : ℝ := (similitude g ℝ M.1 : ℝ)
  have hν_pos : 0 < ν := M.2
  have hν_ne : ν ≠ 0 := hν_pos.ne'
  have hMM : m * minv = 1 := Units.mul_inv M.1.1
  have hMinvM : minv * m = 1 := Units.inv_mul M.1.1
  have hsympM : mᵀ * J_g g ℝ * m = ν • J_g g ℝ := similitude_spec M.1
  have hsympInv : minvᵀ * J_g g ℝ * minv = ν⁻¹ • J_g g ℝ := by
    simpa [minv, ν, map_inv, Units.val_inv_eq_inv_val] using similitude_spec (M.1⁻¹)
  have hJm : J_g g ℝ * m = ν • (minvᵀ * J_g g ℝ) := by
    have hMMt : minvᵀ * mᵀ = 1 := by rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
    have h1 := congrArg (fun A => minvᵀ * A) hsympM
    simpa [← Matrix.mul_assoc, hMMt, Matrix.one_mul, Matrix.mul_smul] using h1
  { I := m * p.I * minv
    sq := by
      calc
        (m * p.I * minv) * (m * p.I * minv)
            = m * p.I * (minv * m) * p.I * minv := by simp only [Matrix.mul_assoc]
        _ = m * (p.I * p.I) * minv := by
              rw [hMinvM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = m * (-1) * minv := by rw [p.sq]
        _ = -(m * minv) := by simp
        _ = -1 := by rw [hMM]
    symp := by
      calc
        (m * p.I * minv)ᵀ * J_g g ℝ * (m * p.I * minv)
            = minvᵀ * p.Iᵀ * (mᵀ * J_g g ℝ * m) * p.I * minv := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = minvᵀ * p.Iᵀ * (ν • J_g g ℝ) * p.I * minv := by rw [hsympM]
        _ = ν • (minvᵀ * (p.Iᵀ * J_g g ℝ * p.I) * minv) := by
              simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ν • (minvᵀ * J_g g ℝ * minv) := by rw [p.symp]
        _ = ν • (ν⁻¹ • J_g g ℝ) := by rw [hsympInv]
        _ = J_g g ℝ := by rw [smul_smul, mul_inv_cancel₀ hν_ne, one_smul]
    pos := by
      intro v hv
      have hJconj : J_g g ℝ * (m * p.I * minv) = ν • (minvᵀ * (J_g g ℝ * p.I) * minv) := by
        calc
          J_g g ℝ * (m * p.I * minv) = (J_g g ℝ * m) * p.I * minv := by
            simp only [Matrix.mul_assoc]
          _ = (ν • (minvᵀ * J_g g ℝ)) * p.I * minv := by rw [hJm]
          _ = ν • (minvᵀ * (J_g g ℝ * p.I) * minv) := by
                simp [Matrix.smul_mul, Matrix.mul_assoc]
      rw [hJconj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      have hw : minv.mulVec v ≠ 0 := by
        intro hw0
        apply hv
        have := congrArg m.mulVec hw0
        simpa [Matrix.mulVec_mulVec, hMM] using this
      exact mul_pos hν_pos (p.pos (minv.mulVec v) hw) }

noncomputable instance instMulActionGSpPos (g : ℕ) [NeZero g] :
    MulAction (GSpPos g) (SiegelHodgeDomain g) where
  smul := gspPosConj
  one_smul p := by
    cases p
    change SiegelHodgeDomain.mk _ _ _ _ = SiegelHodgeDomain.mk _ _ _ _
    congr 1
    simp [gspPosConj]
  mul_smul M N p := by
    cases p
    change SiegelHodgeDomain.mk _ _ _ _ = SiegelHodgeDomain.mk _ _ _ _
    congr 1
    simp only [HSMul.hSMul, SMul.smul, gspPosConj, Subgroup.coe_mul, Units.val_mul,
      _root_.mul_inv_rev, Matrix.mul_assoc]

/-! ## 4. Symplectic Hodge filtration over `ℂ` -/

/-- Complexification of the real complex structure `p.I`. -/
def complexifiedI {g : ℕ} (p : SiegelHodgeDomain g) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
  p.I.map Complex.ofRealHom

theorem complexifiedI_sq {g : ℕ} (p : SiegelHodgeDomain g) :
    complexifiedI p * complexifiedI p = -1 := by
  rw [complexifiedI, ← Matrix.map_mul, p.sq]
  ext i j
  by_cases h : i = j <;> simp [h]

theorem complexifiedI_symp {g : ℕ} (p : SiegelHodgeDomain g) :
    (complexifiedI p)ᵀ * J_g g ℂ * complexifiedI p = J_g g ℂ := by
  rw [complexifiedI, ← Matrix.transpose_map, ← map_J_g g Complex.ofRealHom,
    ← Matrix.map_mul, ← Matrix.map_mul, p.symp]

/-- The Hodge filtration subspace `F⁰ = ker(I_ℂ - i • 1) ⊂ V_ℂ`. -/
def hodgeF0 {g : ℕ} (p : SiegelHodgeDomain g) : Submodule ℂ (Fin g ⊕ Fin g → ℂ) where
  carrier := {v | (complexifiedI p).mulVec v = Complex.I • v}
  add_mem' := by
    intro u v hu hv
    change (complexifiedI p).mulVec (u + v) = Complex.I • (u + v)
    rw [Matrix.mulVec_add, hu, hv, smul_add]
  zero_mem' := by
    change (complexifiedI p).mulVec 0 = Complex.I • 0
    simp
  smul_mem' := by
    intro c v hv
    change (complexifiedI p).mulVec (c • v) = Complex.I • (c • v)
    rw [Matrix.mulVec_smul, hv, smul_comm]

/-- The conjugate Hodge subspace `F̄⁰ = ker(I_ℂ + i • 1) ⊂ V_ℂ`. -/
def hodgeF0Conj {g : ℕ} (p : SiegelHodgeDomain g) : Submodule ℂ (Fin g ⊕ Fin g → ℂ) where
  carrier := {v | (complexifiedI p).mulVec v = (-Complex.I) • v}
  add_mem' := by
    intro u v hu hv
    change (complexifiedI p).mulVec (u + v) = (-Complex.I) • (u + v)
    rw [Matrix.mulVec_add, hu, hv, smul_add]
  zero_mem' := by
    change (complexifiedI p).mulVec 0 = (-Complex.I) • 0
    simp
  smul_mem' := by
    intro c v hv
    change (complexifiedI p).mulVec (c • v) = (-Complex.I) • (c • v)
    rw [Matrix.mulVec_smul, hv, smul_comm]

/-- `F⁰` is isotropic for the symplectic pairing `J_g` over `ℂ`. -/
theorem hodgeF0_isotropic {g : ℕ} (p : SiegelHodgeDomain g)
    {u v : Fin g ⊕ Fin g → ℂ} (hu : u ∈ hodgeF0 p) (hv : v ∈ hodgeF0 p) :
    dotProduct u ((J_g g ℂ).mulVec v) = 0 := by
  change (complexifiedI p).mulVec u = Complex.I • u at hu
  change (complexifiedI p).mulVec v = Complex.I • v at hv
  have heq : dotProduct u ((J_g g ℂ).mulVec v) = -dotProduct u ((J_g g ℂ).mulVec v) := by
    calc
      dotProduct u ((J_g g ℂ).mulVec v)
          = dotProduct u (((complexifiedI p)ᵀ * J_g g ℂ * complexifiedI p).mulVec v) := by
              rw [complexifiedI_symp]
      _ = dotProduct u ((complexifiedI p)ᵀ.mulVec ((J_g g ℂ).mulVec ((complexifiedI p).mulVec v))) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = dotProduct ((complexifiedI p).mulVec u) ((J_g g ℂ).mulVec ((complexifiedI p).mulVec v)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = dotProduct (Complex.I • u) ((J_g g ℂ).mulVec (Complex.I • v)) := by rw [hu, hv]
      _ = (Complex.I * Complex.I) * dotProduct u ((J_g g ℂ).mulVec v) := by
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              mul_assoc]
      _ = -dotProduct u ((J_g g ℂ).mulVec v) := by
            rw [Complex.I_mul_I, neg_one_mul]
  have h2 : (2 : ℂ) * dotProduct u ((J_g g ℂ).mulVec v) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- `F̄⁰` is likewise isotropic for the symplectic pairing `J_g` over `ℂ`. -/
theorem hodgeF0Conj_isotropic {g : ℕ} (p : SiegelHodgeDomain g)
    {u v : Fin g ⊕ Fin g → ℂ} (hu : u ∈ hodgeF0Conj p) (hv : v ∈ hodgeF0Conj p) :
    dotProduct u ((J_g g ℂ).mulVec v) = 0 := by
  change (complexifiedI p).mulVec u = (-Complex.I) • u at hu
  change (complexifiedI p).mulVec v = (-Complex.I) • v at hv
  have heq : dotProduct u ((J_g g ℂ).mulVec v) = -dotProduct u ((J_g g ℂ).mulVec v) := by
    calc
      dotProduct u ((J_g g ℂ).mulVec v)
          = dotProduct u (((complexifiedI p)ᵀ * J_g g ℂ * complexifiedI p).mulVec v) := by
              rw [complexifiedI_symp]
      _ = dotProduct u ((complexifiedI p)ᵀ.mulVec ((J_g g ℂ).mulVec ((complexifiedI p).mulVec v))) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = dotProduct ((complexifiedI p).mulVec u) ((J_g g ℂ).mulVec ((complexifiedI p).mulVec v)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = dotProduct ((-Complex.I) • u) ((J_g g ℂ).mulVec ((-Complex.I) • v)) := by rw [hu, hv]
      _ = ((-Complex.I) * (-Complex.I)) * dotProduct u ((J_g g ℂ).mulVec v) := by
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              mul_assoc]
      _ = -dotProduct u ((J_g g ℂ).mulVec v) := by
            rw [neg_mul_neg, Complex.I_mul_I, neg_one_mul]
  have h2 : (2 : ℂ) * dotProduct u ((J_g g ℂ).mulVec v) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The Hodge decomposition `V_ℂ = F⁰ ⊕ F̄⁰`. -/
theorem hodgeF0_isCompl {g : ℕ} (p : SiegelHodgeDomain g) :
    IsCompl (hodgeF0 p) (hodgeF0Conj p) := by
  constructor
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hv1, hv2⟩
      have hsub : (2 * Complex.I) • v = 0 := by
        have h : Complex.I • v = (-Complex.I) • v := hv1.symm.trans hv2
        ext i
        have hi := congrFun h i
        simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      exact (smul_eq_zero.mp hsub).resolve_left h2I
    · rintro rfl
      exact ⟨(hodgeF0 p).zero_mem, (hodgeF0Conj p).zero_mem⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let v1 : Fin g ⊕ Fin g → ℂ := (2⁻¹ : ℂ) • (v - Complex.I • (complexifiedI p).mulVec v)
    let v2 : Fin g ⊕ Fin g → ℂ := (2⁻¹ : ℂ) • (v + Complex.I • (complexifiedI p).mulVec v)
    have hv1 : v1 ∈ hodgeF0 p := by
      change (complexifiedI p).mulVec v1 = Complex.I • v1
      simp only [v1, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        complexifiedI_sq, Matrix.neg_mulVec, Matrix.one_mulVec, smul_neg, sub_neg_eq_add]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hv2 : v2 ∈ hodgeF0Conj p := by
      change (complexifiedI p).mulVec v2 = (-Complex.I) • v2
      simp only [v2, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        complexifiedI_sq, Matrix.neg_mulVec, Matrix.one_mulVec, smul_neg]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hsum : v1 + v2 = v := by
      ext i
      simp only [v1, v2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← hsum]
    exact Submodule.add_mem_sup hv1 hv2

/-! ## 5. Compatibility at `g = 1` with `GL₂` and `ModularCurveShimura.HodgeDomain` -/

/-- Canonical index equivalence `Fin 1 ⊕ Fin 1 ≃ Fin 2`. -/
def finOneSumEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  invFun i := if i = 0 then Sum.inl 0 else Sum.inr 0
  left_inv
    | Sum.inl i => by fin_cases i; rfl
    | Sum.inr i => by fin_cases i; rfl
  right_inv i := by fin_cases i <;> rfl

/-- The `2 × 2` symplectic matrix `J₁ = [[0, 1], [-1, 0]]` on `Fin 2`. -/
def J1 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -1, 0]

theorem reindex_J_g_one (R : Type*) [CommRing R] :
    Matrix.reindex finOneSumEquiv finOneSumEquiv (J_g 1 R) = J1 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finOneSumEquiv, J_g_eq_fromBlocks, J1]

/-- Over any commutative ring `R`, `J₁` represents `standardSymplecticOn R`. -/
theorem dotProduct_J1_eq_standardSymplecticOn (R : Type*) [CommRing R] (x y : Fin 2 → R) :
    dotProduct x ((J1 R).mulVec y) = standardSymplecticOn R x y := by
  simp [J1, dotProduct, Matrix.mulVec, Fin.sum_univ_two, standardSymplecticOn_apply]
  ring

/-- Every `2 × 2` matrix is a symplectic similitude with multiplier `det M`. -/
theorem fin2_transpose_mul_J1_mul {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Mᵀ * J1 R * M = M.det • J1 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J1, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- At `g = 1`, `standardSiegelPoint 1` reindexed to `Fin 2` equals `GL2DeligneAxioms.J`. -/
theorem reindex_standardSiegelPoint_one :
    Matrix.reindex finOneSumEquiv finOneSumEquiv (standardSiegelPoint 1).I =
      GL2DeligneAxioms.J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [standardSiegelPoint, finOneSumEquiv, J_g_eq_fromBlocks, GL2DeligneAxioms.J]

/-- At `g = 1`, `standardSiegelPoint 1` reindexed equals the existing
`ModularCurveShimura.hImaginaryMatrix`. -/
theorem reindex_standardSiegelPoint_one_eq_hImaginaryMatrix :
    Matrix.reindex finOneSumEquiv finOneSumEquiv (standardSiegelPoint 1).I =
      (ModularCurveShimura.hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [reindex_standardSiegelPoint_one,
    ← ModularCurveShimura.representedHodgeMatrix_coe_eq_J,
    ModularCurveShimura.representedHodgeMatrix_identity]

/-- A real `GL₂` conjugate `g * hImaginaryMatrix * g⁻¹` with `det g > 0` defines a point of
`SiegelHodgeDomain 1` (the upper half-plane component of `ModularCurveShimura.HodgeDomain`). -/
noncomputable def ofModularHodgePos
    (g : ModularCurveShimura.RealGL2)
    (hdet : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) : SiegelHodgeDomain 1 :=
  let e := finOneSumEquiv.symm
  let Mmat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.reindex e e (g : Matrix (Fin 2) (Fin 2) ℝ)
  let hMdet : Mmat.det ≠ 0 := by
    simpa [Mmat, Matrix.det_reindex_self] using hdet.ne'
  let M : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Mmat hMdet
  let hMsim : IsSimilitude Mmat Mmat.det := by
    have hdet_eq : Mmat.det = (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
      simpa [Mmat] using Matrix.det_reindex_self e (g : Matrix (Fin 2) (Fin 2) ℝ)
    change Mmatᵀ * J_g 1 ℝ * Mmat = Mmat.det • J_g 1 ℝ
    rw [hdet_eq]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Mmat, e, finOneSumEquiv, J_g_eq_fromBlocks, Matrix.mul_apply,
        Matrix.det_fin_two, Fintype.sum_sum_type, Fin.sum_univ_one] <;>
      ring
  let Mgsp : GSp 1 ℝ := ⟨M, ⟨Units.mk0 Mmat.det hMdet, hMsim⟩⟩
  let Mpos : GSpPos 1 := ⟨Mgsp, by
    change 0 < (similitude 1 ℝ Mgsp : ℝ)
    have hval : (similitude 1 ℝ Mgsp : ℝ) = Mmat.det := by
      apply similitude_unique (g := 1) (R := ℝ)
      rw [← similitude_spec Mgsp]
      exact hMsim
    rw [hval]
    simpa [Mmat, Matrix.det_reindex_self] using hdet⟩
  gspPosConj Mpos (standardSiegelPoint 1)

end GSpShimura
end VasiuICM

#print axioms VasiuICM.GSpShimura.J_g_det_eq_one
#print axioms VasiuICM.GSpShimura.mem_ker_similitude_iff
#print axioms VasiuICM.GSpShimura.SiegelHodgeDomain.polarization_isSymm
#print axioms VasiuICM.GSpShimura.hodgeF0_isotropic
#print axioms VasiuICM.GSpShimura.hodgeF0_isCompl
#print axioms VasiuICM.GSpShimura.fin2_transpose_mul_J1_mul
#print axioms VasiuICM.GSpShimura.reindex_standardSiegelPoint_one_eq_hImaginaryMatrix
