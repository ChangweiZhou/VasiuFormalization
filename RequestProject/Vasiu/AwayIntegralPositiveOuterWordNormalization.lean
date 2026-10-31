import RequestProject.Vasiu.AwayIntegralSinglePositiveWordEncoding
import RequestProject.Vasiu.ModularPrimeUnitDrinfeldIndex

/-! Normalize arbitrary positive-degree five-factor words
without commuting a diagonal across an integral factor. Degree-one cases
collapse adjacent integral maps and use the checked single-word encoding. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree

def awayPrimePositiveDegree (p : ℕ) (hp : p.Prime) (n : ℕ)
    (hn : 0<n) (hnp : Nat.Coprime n p) :
    originalInvertiblePositiveDegrees ((basePrime p hp).localRing) :=
  ⟨n,hn,modularCoordinate_natCast_isUnit_of_coprime p hp n hnp⟩

theorem awayPrime_two_coprime (p : ℕ) (hp : p.Prime) (hp5 : 5≤p) : Nat.Coprime 2 p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have := Nat.le_of_dvd (by decide : 0<2) h
  omega

theorem awayPositive_mul_two_bound (f : ℕ) (hf : 0<f) : 2≤f*2 := by omega

def awayIntegralPositiveOuterWord (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
    (e d : ℕ) (he : 0<e) (hd : 0<d) (hep : Nat.Coprime e p) (hdp : Nat.Coprime d p)
    (a g c : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :=
  awayIntegralLevelOriginalLimitMap p hp hp5 a ≫
    originalPositiveDegreeLimitMap ((basePrime p hp).localRing) (awayPrimePositiveDegree p hp e he hep) ≫
    awayIntegralLevelOriginalLimitMap p hp hp5 g ≫
    originalPositiveDegreeLimitMap ((basePrime p hp).localRing) (awayPrimePositiveDegree p hp d hd hdp) ≫
    awayIntegralLevelOriginalLimitMap p hp hp5 c

def awayIntegralOutgoingOuterWord (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
    (e d : ℕ) (he : 2≤e) (hd : 2≤d) (hep : Nat.Coprime e p) (hdp : Nat.Coprime d p)
    (a g c : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :=
  awayIntegralLevelOriginalLimitMap p hp hp5 a ≫
    originalCyclicOutgoingLimitMap ((basePrime p hp).localRing) e he
      (modularCoordinate_natCast_isUnit_of_coprime p hp e hep) ≫
    awayIntegralLevelOriginalLimitMap p hp hp5 g ≫
    originalCyclicOutgoingLimitMap ((basePrime p hp).localRing) d hd
      (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp) ≫
    awayIntegralLevelOriginalLimitMap p hp hp5 c

def awayIntegralOuterInverseMatrix (p : ℕ) (hp : p.Prime) (e d : ℕ)
    (a g c : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :=
  (awayIntegralLevelMatrixHom p hp a⁻¹).val.val * weightedDiagonalTwo e *
    (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d *
    (awayIntegralLevelMatrixHom p hp c⁻¹).val.val

structure AwayIntegralPositiveOuterNormalizationData (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
    (e d : ℕ) (he : 0<e) (hd : 0<d) (hep : Nat.Coprime e p) (hdp : Nat.Coprime d p)
    (a g c : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) where
  E : ℕ
  D : ℕ
  scale : ℕ
  E_two_le : 2≤E
  D_two_le : 2≤D
  E_coprime : Nat.Coprime E p
  D_coprime : Nat.Coprime D p
  scale_pos : 0<scale
  scale_coprime : Nat.Coprime scale p
  A : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)
  G : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)
  C : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)
  word_eq : awayIntegralPositiveOuterWord p hp hp5 e d he hd hep hdp a g c =
    awayIntegralOutgoingOuterWord p hp hp5 E D E_two_le D_two_le E_coprime D_coprime A G C
  matrix_eq : awayIntegralOuterInverseMatrix p hp E D A G C =
    (scale:RationalAwayFromPAdeleRing p hp) • awayIntegralOuterInverseMatrix p hp e d a g c

private theorem awayIntegralSinglePositive_outgoingEncoding
    (p : ℕ) (hp : p.Prime) (hp5 : 5≤p) (f : ℕ) (hf : 0<f) (hfp : Nat.Coprime f p)
    (L U : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :
    (awayIntegralLevelOriginalLimitMap p hp hp5 L ≫
      originalPositiveDegreeLimitMap ((basePrime p hp).localRing) (awayPrimePositiveDegree p hp f hf hfp) ≫
      awayIntegralLevelOriginalLimitMap p hp hp5 U) =
    awayIntegralOutgoingOuterWord p hp hp5 (f*2) 2 (awayPositive_mul_two_bound f hf) (by decide)
      (hfp.mul_left (awayPrime_two_coprime p hp hp5)) (awayPrime_two_coprime p hp hp5)
      L (awayIntegralLevelUnsignedSwap p hp) (U*awayIntegralLevelUnsignedSwap p hp) := by
  have hh := awayIntegralSinglePositiveWord_encoding p hp hp5
    (awayPrimePositiveDegree p hp f hf hfp)
    (awayPrimePositiveDegree p hp 2 (by decide) (awayPrime_two_coprime p hp hp5)) L U
  rw [originalPositiveDegreeLimitMap_of_two_le ((basePrime p hp).localRing)
      ((awayPrimePositiveDegree p hp f hf hfp) *
        (awayPrimePositiveDegree p hp 2 (by decide) (awayPrime_two_coprime p hp hp5)))
      (awayPositive_mul_two_bound f hf),
    originalPositiveDegreeLimitMap_of_two_le ((basePrime p hp).localRing)
      (awayPrimePositiveDegree p hp 2 (by decide) (awayPrime_two_coprime p hp hp5))
      (by decide : 2≤2)] at hh
  exact hh

private theorem weightedDiagonalTwo_one_small {S : Type} [CommRing S] :
    (weightedDiagonalTwo 1 : Matrix (Fin 2) (Fin 2) S)=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightedDiagonalTwo]

theorem awayIntegralPositiveOuterWord_normalization_exists
    (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
    (e d : ℕ) (he : 0<e) (hd : 0<d) (hep : Nat.Coprime e p) (hdp : Nat.Coprime d p)
    (a g c : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :
    Nonempty (AwayIntegralPositiveOuterNormalizationData p hp hp5 e d he hd hep hdp a g c) := by
  have h2p := awayPrime_two_coprime p hp hp5
  by_cases he1 : e=1
  · have helem : awayPrimePositiveDegree p hp e he hep=1 := Subtype.ext he1
    refine ⟨{
      E := d*2, D := 2, scale := 2,
      E_two_le := awayPositive_mul_two_bound d hd, D_two_le := by decide,
      E_coprime := hdp.mul_left h2p, D_coprime := h2p,
      scale_pos := by decide, scale_coprime := h2p,
      A := g*a, G := awayIntegralLevelUnsignedSwap p hp,
      C := c*awayIntegralLevelUnsignedSwap p hp,
      word_eq := ?_, matrix_eq := ?_ }⟩
    · have hh := awayIntegralSinglePositive_outgoingEncoding p hp hp5 d hd hdp (g*a) c
      simpa only [awayIntegralPositiveOuterWord, helem, originalPositiveDegreeLimitMap_one,
        awayIntegralLevelOriginalLimitMap_mul, Category.id_comp, Category.assoc] using hh
    · have hh := awayIntegralSinglePositiveWord_inverse_matrix p hp
        (awayPrimePositiveDegree p hp d hd hdp)
        (awayPrimePositiveDegree p hp 2 (by decide) h2p) (g*a) c
      simpa only [awayIntegralOuterInverseMatrix, awayPrimePositiveDegree, he1,
        weightedDiagonalTwo_one_small, mul_inv_rev, map_mul, Subgroup.coe_mul, Units.val_mul,
        one_mul, mul_one, Matrix.mul_assoc] using hh
  · by_cases hd1 : d=1
    · have hdelem : awayPrimePositiveDegree p hp d hd hdp=1 := Subtype.ext hd1
      refine ⟨{
        E := e*2, D := 2, scale := 2,
        E_two_le := awayPositive_mul_two_bound e he, D_two_le := by decide,
        E_coprime := hep.mul_left h2p, D_coprime := h2p,
        scale_pos := by decide, scale_coprime := h2p,
        A := a, G := awayIntegralLevelUnsignedSwap p hp,
        C := (c*g)*awayIntegralLevelUnsignedSwap p hp,
        word_eq := ?_, matrix_eq := ?_ }⟩
      · have hh := awayIntegralSinglePositive_outgoingEncoding p hp hp5 e he hep a (c*g)
        simpa only [awayIntegralPositiveOuterWord, hdelem, originalPositiveDegreeLimitMap_one,
          awayIntegralLevelOriginalLimitMap_mul, Category.id_comp, Category.assoc] using hh
      · have hh := awayIntegralSinglePositiveWord_inverse_matrix p hp
          (awayPrimePositiveDegree p hp e he hep)
          (awayPrimePositiveDegree p hp 2 (by decide) h2p) a (c*g)
        simpa only [awayIntegralOuterInverseMatrix, awayPrimePositiveDegree, hd1,
          weightedDiagonalTwo_one_small, mul_inv_rev, map_mul, Subgroup.coe_mul, Units.val_mul,
          one_mul, mul_one, Matrix.mul_assoc] using hh
    · have he2 : 2≤e := by omega
      have hd2 : 2≤d := by omega
      refine ⟨{
        E := e, D := d, scale := 1, E_two_le := he2, D_two_le := hd2,
        E_coprime := hep, D_coprime := hdp, scale_pos := by decide,
        scale_coprime := Nat.coprime_one_left p, A := a, G := g, C := c,
        word_eq := ?_, matrix_eq := ?_ }⟩
      · unfold awayIntegralPositiveOuterWord awayIntegralOutgoingOuterWord
        rw [originalPositiveDegreeLimitMap_of_two_le ((basePrime p hp).localRing)
            (awayPrimePositiveDegree p hp e he hep) he2,
          originalPositiveDegreeLimitMap_of_two_le ((basePrime p hp).localRing)
            (awayPrimePositiveDegree p hp d hd hdp) hd2]
        rfl
      · simp only [Nat.cast_one, one_smul]

end VasiuICM
#print axioms VasiuICM.awayPrimePositiveDegree
#print axioms VasiuICM.awayIntegralPositiveOuterWord_normalization_exists
