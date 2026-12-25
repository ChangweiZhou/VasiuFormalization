import RequestProject.Vasiu.FullIntegralAwayPrincipalRestriction
import RequestProject.Vasiu.StandardModularIntegralMatrixResidueThree
import RequestProject.Vasiu.RationalAwayIntegralUnitPatch
import RequestProject.Vasiu.RationalAwayIntegralResidueKernel

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Residues of full integral adelic matrices at a level prime to `p`

For `N` prime to `p`, the residue map `GL₂(Ẑ) → GL₂(ℤ/N)` obtained by restricting away from `p`
is surjective, its kernel is the full principal level `K(N)`, and at `N = 3` it is the residue map
used by the level-three uniformization.
-/
noncomputable section
open IsDedekindDomain
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)

/-- Forget the component at `p` of an integral finite adele. -/
def integralProductAway : RationalFiniteAdeleIntegralProduct →+* RationalAwayFromPIntegralProduct p :=
  RingHom.pi fun v => Pi.evalRingHom _ v.1

theorem awayIntegralMatrixLift_restriction
    (z : Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleIntegralProduct)
    (k : generalLinearTwoMatrixIntegralSubgroup)
    (hk : k.val = Matrix.GeneralLinearGroup.map
      GeneralLinearTwoFiniteAdeleCompactness.integralRingHom z) :
    awayIntegralMatrixLift p hp (fullIntegralAwayMatrixRestriction p hp k) =
      Matrix.GeneralLinearGroup.map (integralProductAway p) z := by
  apply awayIntegralMatrixMap_injective p hp
  rw [awayIntegralMatrixLift_spec]
  change Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) k.val = _
  rw [hk]
  rfl

theorem awayIntegralMatrixResidue_restriction (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p)
    (z : Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleIntegralProduct)
    (k : generalLinearTwoMatrixIntegralSubgroup)
    (hk : k.val = Matrix.GeneralLinearGroup.map
      GeneralLinearTwoFiniteAdeleCompactness.integralRingHom z) :
    awayIntegralMatrixResidue p hp N hN hNp (fullIntegralAwayMatrixRestriction p hp k) =
      Matrix.GeneralLinearGroup.map
        ((rationalAwayIntegralResidue p hp N hN hNp).comp (integralProductAway p)) z := by
  change Matrix.GeneralLinearGroup.map (rationalAwayIntegralResidue p hp N hN hNp)
    (awayIntegralMatrixLift p hp (fullIntegralAwayMatrixRestriction p hp k)) = _
  rw [awayIntegralMatrixLift_restriction p hp z k hk]
  rfl

/-- The integral matrix attached to an invertible matrix over the full integral product. -/
def integralMatrixOfProduct
    (z : Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleIntegralProduct) :
    generalLinearTwoMatrixIntegralSubgroup :=
  ⟨Matrix.GeneralLinearGroup.map GeneralLinearTwoFiniteAdeleCompactness.integralRingHom z, by
    constructor
    · intro i j
      exact ⟨z.val i j, rfl⟩
    · intro i j
      exact ⟨z.inv i j, rfl⟩⟩

/-- An integral adele equal to `d` at the primes dividing `N` and to `1` elsewhere. -/
def integralUnitPatch (N d : ℕ) : RationalFiniteAdeleIntegralProduct :=
  fun v => if (Rat.HeightOneSpectrum.primesEquiv v).val ∣ N
    then (d : v.adicCompletionIntegers ℚ) else 1

theorem integralUnitPatch_isUnit (N d : ℕ) (hd : Nat.Coprime d N) :
    IsUnit (integralUnitPatch N d) := by
  rw [Pi.isUnit_iff]
  intro v
  dsimp only [integralUnitPatch]
  split_ifs with h
  · exact rationalLocal_nat_isUnit v d (hd.coprime_dvd_right h)
  · exact isUnit_one

theorem residue_integralUnitPatch (N d : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p) :
    rationalAwayIntegralResidue p hp N hN hNp (integralProductAway p (integralUnitPatch N d)) =
      (d : ZMod N) := by
  have hz := (rationalAwayIntegralResidue_eq_zero_iff_dvd p hp N hN hNp _).mpr
    (rationalAwayIntegralUnitPatch_sub_dvd p N d hN)
  rw [map_sub, map_natCast, sub_eq_zero] at hz
  exact hz

/-- Every invertible matrix modulo `N` is the residue of a full integral adelic matrix. -/
theorem fullIntegralAwayMatrixResidue_surjective (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    ∃ k : generalLinearTwoMatrixIntegralSubgroup,
      awayIntegralMatrixResidue p hp N hN hNp (fullIntegralAwayMatrixRestriction p hp k) = C := by
  letI : NeZero N := ⟨hN⟩
  let e := Matrix.GeneralLinearGroup.det C
  have hd : Nat.Coprime e.val.val N := by
    apply (ZMod.isUnit_iff_coprime e.val.val N).mp
    rw [ZMod.natCast_zmod_val]
    exact e.isUnit
  obtain ⟨u, hu⟩ := integralUnitPatch_isUnit N e.val.val hd
  have hur : rationalAwayIntegralResidue p hp N hN hNp (integralProductAway p u.val) = e.val := by
    rw [hu, residue_integralUnitPatch, ZMod.natCast_zmod_val]
  let D : Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleIntegralProduct :=
    Matrix.GeneralLinearGroup.mk'' !![u.val, 0; 0, 1] (by simp)
  let f : RationalFiniteAdeleIntegralProduct →+* ZMod N :=
    (rationalAwayIntegralResidue p hp N hN hNp).comp (integralProductAway p)
  let E : Matrix.GeneralLinearGroup (Fin 2) (ZMod N) :=
    Matrix.GeneralLinearGroup.map
      ((rationalAwayIntegralResidue p hp N hN hNp).comp (integralProductAway p)) D
  have hE : Matrix.GeneralLinearGroup.det E = e := by
    apply Units.ext
    change Matrix.det (E.val) = e.val
    have : E.val = !![e.val, 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact hur
      · exact map_zero f
      · exact map_zero f
      · exact map_one f
    rw [this]; simp
  let S : Matrix.GeneralLinearGroup (Fin 2) (ZMod N) := E⁻¹ * C
  have hS : Matrix.det S.val = 1 := by
    have : Matrix.GeneralLinearGroup.det S = 1 := by
      rw [map_mul, map_inv, hE]; exact inv_mul_cancel e
    exact congrArg Units.val this
  obtain ⟨s, hs⟩ := IntegerMatrixLifting.specialLinear_mod_surjective N ⟨S.val, hS⟩
  let z : Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleIntegralProduct :=
    D * Matrix.GeneralLinearGroup.map (Int.castRingHom _) (s : Matrix.GeneralLinearGroup (Fin 2) ℤ)
  refine ⟨integralMatrixOfProduct z, ?_⟩
  rw [awayIntegralMatrixResidue_restriction p hp N hN hNp z _ rfl, map_mul]
  have h2 : Matrix.GeneralLinearGroup.map
      ((rationalAwayIntegralResidue p hp N hN hNp).comp (integralProductAway p))
      (Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleIntegralProduct)
        (s : Matrix.GeneralLinearGroup (Fin 2) ℤ)) = S := by
    apply Units.ext
    ext i j
    have := congrArg (fun t : Matrix.SpecialLinearGroup (Fin 2) (ZMod N) => t.val i j) hs
    refine Eq.trans ?_ this
    exact map_intCast ((rationalAwayIntegralResidue p hp N hN hNp).comp (integralProductAway p)) _
  rw [h2]
  exact mul_inv_cancel_left E C

/-- For `N` prime to `p` the kernel of the residue map is the full principal level. -/
theorem mem_principalLevel_of_awayResidue_eq_one (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p)
    (u : generalLinearTwoMatrixIntegralSubgroup)
    (hu : awayIntegralMatrixResidue p hp N hN hNp (fullIntegralAwayMatrixRestriction p hp u) = 1) :
    u.val ∈ generalLinearTwoMatrixPrincipalLevel N := by
  refine ⟨u.property, fun i j => ?_⟩
  have h := (awayIntegralMatrixResidue_eq_one_iff p hp N hN hNp _).1 hu i j
  apply (finiteAdeleIntegralMultiple_iff_away p N hp hNp.symm hN _ ?_).mpr
  · have he : rationalFiniteAdeleAwayRestriction p hp (u.val.val i j - if i = j then 1 else 0) =
        (fullIntegralAwayMatrixRestriction p hp u).val.val i j - (if i = j then 1 else 0) := by
      rw [map_sub]
      split_ifs <;> simp only [map_one, map_zero] <;> rfl
    rw [he]
    exact h
  · rw [sub_eq_add_neg]
    exact RationalFiniteAdeleIntegralSet.add_mem (u.property.1 i j)
      (RationalFiniteAdeleIntegralSet.neg_mem (RationalFiniteAdeleIntegralSet.ite_eq_mem i j))

/-- At `N = 3` the away-from-`p` residue is the residue used by the level-three uniformization. -/
theorem awayIntegralMatrixResidue_three_eq (h3p : Nat.Coprime 3 p)
    (k : generalLinearTwoMatrixIntegralSubgroup) :
    awayIntegralMatrixResidue p hp 3 (by decide) h3p (fullIntegralAwayMatrixRestriction p hp k) =
      integralMatrixModThree k := by
  obtain ⟨a, ha⟩ := IntegerMatrixLifting.generalLinear_mod_three_surjective (integralMatrixModThree k)
  let z : generalLinearTwoMatrixIntegralSubgroup := integralMatrixOfProduct
    (Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleIntegralProduct) a)
  have hz3 : integralMatrixModThree z = integralMatrixModThree k := by
    rw [← ha]
    apply integralMatrixModThree_of_integer
    apply Units.ext
    ext i j : 1
    exact map_intCast GeneralLinearTwoFiniteAdeleCompactness.integralRingHom _
  have hzN : awayIntegralMatrixResidue p hp 3 (by decide) h3p
      (fullIntegralAwayMatrixRestriction p hp z) = integralMatrixModThree k := by
    rw [awayIntegralMatrixResidue_restriction p hp 3 (by decide) h3p _ z rfl, ← ha]
    apply Units.ext
    ext i j : 1
    exact map_intCast ((rationalAwayIntegralResidue p hp 3 (by decide) h3p).comp
      (integralProductAway p)) _
  have hker : (z⁻¹ * k) ∈ integralMatrixModThree.ker := by
    change integralMatrixModThree (z⁻¹ * k) = 1
    rw [map_mul, map_inv, hz3, inv_mul_cancel]
  rw [integralMatrixModThree_ker] at hker
  have h1 := fullIntegralAwayMatrixRestriction_principal_residue p hp 3 (by decide) h3p
    ⟨(z⁻¹ * k).val, hker⟩
  have hk : k = z * (z⁻¹ * k) := (mul_inv_cancel_left z k).symm
  conv_lhs => rw [hk]
  rw [map_mul, map_mul, hzN]
  exact (congrArg (integralMatrixModThree k * ·) h1).trans (mul_one _)

end VasiuICM
#print axioms VasiuICM.fullIntegralAwayMatrixResidue_surjective
#print axioms VasiuICM.mem_principalLevel_of_awayResidue_eq_one
#print axioms VasiuICM.awayIntegralMatrixResidue_three_eq
