import RequestProject.Vasiu.StandardModularDeckCharacter

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

/-!
# The prime-to-`p` adelic lift of the residual deck involution

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the compact open subgroup `𝒽₀` of the
  stabilizer `𝒽 ⊆ G₂(𝔸_f^p)` of the selected connected component.
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement, whose kernel at
  level three is the deck involution `σ : B ↦ B + C, C ↦ -C` of
  `StandardModularDeckInvolution`.

## What is constructed here

The residual order-two deck symmetry of the cover-to-adjoint map is realized at
level three by the residue class of the integral matrix

`δ₀ = [[1, 1], [0, -1]]`,

of determinant `-1`, which is the nontrivial class of `(ℤ/3)ˣ`.  This module
lifts it to an actual prime-to-`p` finite-adelic element

`deckLift ∈ G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`

— the pair `(δ₀, 1)` — and proves the four facts that the corrected compact
open subgroup `H₀⁺ = ⟨K(3), δ⟩` needs:

* `deckLift_mul_self` — `δ² = 1` on the nose, so in particular `δ² ∈ K(3)`;
* `standardModularDeckCharacter_deckLift` — its determinant character is
  nontrivial (`det δ = -1`);
* `deckLift_notMem_levelThreeCompactOpen` — consequently `δ ∉ K(3)`;
* `deckLift_conj_mem`, `deckLift_normalizes` — `δ K(3) δ⁻¹ = K(3)` at the
  actual finite-adelic group, by normality of the principal congruence level
  inside the integral compact subgroup
  (`integralPointLevelThree_normal`).
-/


open IsDedekindDomain
namespace VasiuICM
namespace StandardModularDeckLift
open GeneralLinearCoordinate StandardModularDeckCharacter
noncomputable section
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
/-- The integral matrix `[[1,1],[0,-1]]`. -/
def deckIntMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, -1]

theorem deckIntMatrix_mul_self : deckIntMatrix * deckIntMatrix = 1 := by
  rw [deckIntMatrix]
  norm_num [Matrix.mul_fin_two, ← Matrix.one_fin_two]

/-- The residual deck involution as an element of `GL₂(ℤ)`. -/
def deckIntGL : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := deckIntMatrix
  inv := deckIntMatrix
  val_inv := deckIntMatrix_mul_self
  inv_val := deckIntMatrix_mul_self

/-- The deck involution as a finite-adelic matrix. -/
def deckMatrix : GeneralLinearTwoFiniteAdeleMatrixGroup :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleRing) deckIntGL

theorem deckMatrix_entry (i j : Fin 2) :
    (deckMatrix : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j =
      ((deckIntMatrix i j : ℤ) : RationalFiniteAdeleRing) := rfl

theorem deckMatrix_inv_entry (i j : Fin 2) :
    ((deckMatrix⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
      Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j =
      ((deckIntMatrix i j : ℤ) : RationalFiniteAdeleRing) := rfl

theorem deckMatrix_det :
    ((Matrix.GeneralLinearGroup.det deckMatrix : RationalFiniteAdeleRingˣ) :
      RationalFiniteAdeleRing) = -1 := by
  show (deckMatrix : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).det = -1
  rw [Matrix.det_fin_two, deckMatrix_entry, deckMatrix_entry, deckMatrix_entry,
    deckMatrix_entry]
  norm_num [deckIntMatrix]

/-! ## 2. The deck lift in the ambient group -/

/-- The deck involution as a point of the represented `GL₂(𝔸_f)`. -/
def deckCoverPoint : ModularCurveShimura.rationalGroup.Points RationalFiniteAdeleRing :=
  (affineGroupPointsMulEquiv (Fin 2) ℚ).symm deckMatrix

/-- **The deck lift**: the prime-to-`p` finite-adelic element of
`G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` whose `GL₂`-component is the level-three residual
deck involution `[[1,1],[0,-1]]` and whose toric component is trivial. -/
def deckLift : AmbientGroup :=
  (AffineGroupHopf.pointsDirectProductEquiv
    (G := ModularCurveShimura.rationalGroup)
    (H := AffineGroupHopf.multiplicativeGroup ℚ)
    (A := RationalFiniteAdeleRing)).symm (deckCoverPoint, 1)

theorem deckLift_cover :
    AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
      ModularCurveToricTarget.toCover deckLift = deckCoverPoint := by
  have h := (AffineGroupHopf.pointsDirectProductEquiv
    (G := ModularCurveShimura.rationalGroup)
    (H := AffineGroupHopf.multiplicativeGroup ℚ)
    (A := RationalFiniteAdeleRing)).apply_symm_apply (deckCoverPoint, 1)
  exact congrArg Prod.fst h

theorem deckLift_torus :
    AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
      ModularCurveToricTarget.toTorus deckLift = 1 := by
  have h := (AffineGroupHopf.pointsDirectProductEquiv
    (G := ModularCurveShimura.rationalGroup)
    (H := AffineGroupHopf.multiplicativeGroup ℚ)
    (A := RationalFiniteAdeleRing)).apply_symm_apply (deckCoverPoint, 1)
  exact congrArg Prod.snd h

theorem deckIntGL_mul_self : deckIntGL * deckIntGL = 1 :=
  Units.ext deckIntMatrix_mul_self

theorem deckMatrix_mul_self : deckMatrix * deckMatrix = 1 := by
  rw [deckMatrix, ← map_mul, deckIntGL_mul_self, map_one]

theorem deckCoverPoint_mul_self : deckCoverPoint * deckCoverPoint = 1 := by
  rw [deckCoverPoint, ← map_mul, deckMatrix_mul_self, map_one]

/-- **The deck lift is an involution**: its square is the identity. -/
theorem deckLift_mul_self : deckLift * deckLift = 1 := by
  set e := AffineGroupHopf.pointsDirectProductEquiv
    (G := ModularCurveShimura.rationalGroup)
    (H := AffineGroupHopf.multiplicativeGroup ℚ)
    (A := RationalFiniteAdeleRing) with he
  have h : ((deckCoverPoint, (1 : (AffineGroupHopf.multiplicativeGroup ℚ).Points
      RationalFiniteAdeleRing)) * (deckCoverPoint, 1)) = 1 :=
    Prod.ext deckCoverPoint_mul_self (mul_one 1)
  calc deckLift * deckLift
      = e.symm ((deckCoverPoint, 1) * (deckCoverPoint, 1)) := (map_mul e.symm _ _).symm
    _ = e.symm 1 := by rw [h]
    _ = 1 := map_one e.symm

/-! ## 3. The deck lift has nontrivial determinant character -/

theorem coverDeterminant_deckLift :
    coverDeterminant deckLift = (-1 : RationalFiniteAdeleRingˣ) := by
  apply Units.ext
  show ((Matrix.GeneralLinearGroup.det
      (affineGroupPointsMulEquiv (Fin 2) ℚ
        (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
          ModularCurveToricTarget.toCover deckLift)) :
      RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) =
    ((-1 : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing)
  rw [deckLift_cover, deckCoverPoint, MulEquiv.apply_symm_apply, deckMatrix_det,
    Units.val_neg, Units.val_one]

/-- **The deck lift is not in the kernel of the standard modular deck
character.** -/
theorem standardModularDeckCharacter_deckLift :
    standardModularDeckCharacter deckLift ≠ 1 := by
  rw [standardModularDeckCharacter_apply, coverDeterminant_deckLift]
  exact levelThreeIdeleCharacter_neg_one

/-! ## 4. The principal level-three compact open subgroup -/

/-- `K(3)`: the actual principal level-three compact open subgroup of
`G₂(𝔸_f)`. -/
def levelThreeCompactOpen (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) : Subgroup AmbientGroup :=
  (toricTargetPrimeToPFiniteAdelicLevel p hp (ModularPrincipalLevelIndex.three p hp hp5)).subgroup

/-- **The deck lift is not in `K(3)`.** -/
theorem deckLift_notMem_levelThreeCompactOpen (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    deckLift ∉ levelThreeCompactOpen p hp hp5 := by
  intro h
  exact standardModularDeckCharacter_deckLift
    (standardModularDeckCharacter_eq_one_of_levelThree p hp hp5 deckLift h)

theorem intCast_mem_integralSet (n : ℤ) :
    ((n : RationalFiniteAdeleRing)) ∈ rationalFiniteAdeleIntegralSet := by
  rw [RationalFiniteAdeleIntegralSet.mem_iff]
  intro v
  have hv : (n : RationalFiniteAdeleRing) v = ((n : ℤ) : v.adicCompletion ℚ) :=
    map_intCast (StandardModularDeckCharacter.adeleComponentHom v) n
  rw [hv]
  exact intCast_mem _ n

/-! ## 5. The deck lift normalizes `K(3)` -/

theorem deckLift_inv : deckLift⁻¹ = deckLift :=
  inv_eq_of_mul_eq_one_right deckLift_mul_self

theorem deckMatrix_integral : generalLinearTwoMatrixIntegral deckMatrix := by
  constructor
  · intro i j
    rw [deckMatrix_entry]
    exact intCast_mem_integralSet _
  · intro i j
    rw [deckMatrix_inv_entry]
    exact intCast_mem_integralSet _

theorem deckCoverPoint_mem_integral :
    deckCoverPoint ∈ generalLinearTwoFiniteAdeleIntegralLevel := by
  show affineGroupPointsMulEquiv (Fin 2) ℚ deckCoverPoint ∈
    generalLinearTwoMatrixIntegralSubgroup
  rw [deckCoverPoint, MulEquiv.apply_symm_apply]
  exact deckMatrix_integral

theorem coverLevelThree_le_integral (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (standardModularCoverPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp hp5)).subgroup ≤
      generalLinearTwoFiniteAdeleIntegralLevel := by
  rw [standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal]
  exact generalLinearTwoFiniteAdelePrincipalLevel_le_integral 3

/-- Conjugation by the deck involution preserves the `GL₂` principal
level-three subgroup: principal congruence level is normal in the integral
compact subgroup. -/
theorem deckCoverPoint_conj_mem (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (k : ModularCurveShimura.rationalGroup.Points RationalFiniteAdeleRing)
    (hk : k ∈ (standardModularCoverPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp hp5)).subgroup) :
    deckCoverPoint * k * deckCoverPoint⁻¹ ∈
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup := by
  haveI := integralPointLevelThree_normal p hp hp5
  have hkint : k ∈ generalLinearTwoFiniteAdeleIntegralLevel :=
    coverLevelThree_le_integral p hp hp5 hk
  have hmem : (⟨k, hkint⟩ : generalLinearTwoFiniteAdeleIntegralLevel) ∈
      ((standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup.comap
          generalLinearTwoFiniteAdeleIntegralLevel.subtype) := hk
  have hconj := (integralPointLevelThree_normal p hp hp5).conj_mem
    ⟨k, hkint⟩ hmem ⟨deckCoverPoint, deckCoverPoint_mem_integral⟩
  exact hconj

/-- **The deck lift normalizes `K(3)`**, at the actual finite-adelic group. -/
theorem deckLift_conj_mem (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (g : AmbientGroup) (hg : g ∈ levelThreeCompactOpen p hp hp5) :
    deckLift * g * deckLift⁻¹ ∈ levelThreeCompactOpen p hp hp5 := by
  have hcov : AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
      ModularCurveToricTarget.toCover (deckLift * g * deckLift⁻¹) =
      deckCoverPoint *
        (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
          ModularCurveToricTarget.toCover g) * deckCoverPoint⁻¹ := by
    rw [map_mul, map_mul, map_inv, deckLift_cover]
  have htor : AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
      ModularCurveToricTarget.toTorus (deckLift * g * deckLift⁻¹) =
      AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
        ModularCurveToricTarget.toTorus g := by
    rw [map_mul, map_mul, map_inv, deckLift_torus, one_mul, inv_one, mul_one]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_comap.2 ?_, Subgroup.mem_comap.2 ?_⟩
  · rw [hcov]
    exact deckCoverPoint_conj_mem p hp hp5 _ hg.1
  · rw [htor]
    exact hg.2

/-- **Normalization in subgroup form**: `δ K(3) δ⁻¹ = K(3)`. -/
theorem deckLift_normalizes (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Subgroup.map (MulAut.conj deckLift).toMonoidHom (levelThreeCompactOpen p hp hp5) =
      levelThreeCompactOpen p hp hp5 := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact deckLift_conj_mem p hp hp5 g hg
  · intro g hg
    refine ⟨deckLift * g * deckLift⁻¹, deckLift_conj_mem p hp hp5 g hg, ?_⟩
    show deckLift * (deckLift * g * deckLift⁻¹) * deckLift⁻¹ = g
    rw [deckLift_inv]
    calc deckLift * (deckLift * g * deckLift) * deckLift
        = (deckLift * deckLift) * g * (deckLift * deckLift) := by group
      _ = g := by rw [deckLift_mul_self, one_mul, mul_one]

end
end StandardModularDeckLift
end VasiuICM

#print axioms VasiuICM.StandardModularDeckLift.deckLift_mul_self
#print axioms VasiuICM.StandardModularDeckLift.coverDeterminant_deckLift
#print axioms VasiuICM.StandardModularDeckLift.standardModularDeckCharacter_deckLift
#print axioms VasiuICM.StandardModularDeckLift.deckLift_notMem_levelThreeCompactOpen
#print axioms VasiuICM.StandardModularDeckLift.deckLift_conj_mem
#print axioms VasiuICM.StandardModularDeckLift.deckLift_normalizes
