import RequestProject.Vasiu.StandardModularGL2PrimeToPPrincipalLevel

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Equality of assembled and full prime-to-p principal levels

For an integer N coprime to p, divisibility by N imposes no condition at p
beyond integrality. The proof constructs the actual integral division
witness componentwise using Mathlib's completion-to-p-adic equivalence.
Applying this to matrix entries identifies the existing represented
assembled subgroup with the full integral principal subgroup.

This is a subgroup equality at the production level, not yet a construction
of its residue map or an adelic quotient comparison.
-/

open IsDedekindDomain
namespace VasiuICM
noncomputable section

private theorem completion_natCast_isUnit (p N : ℕ) (hp : p.Prime)
    (hc : p.Coprime N) (v : HeightOneSpectrum ℤ)
    (hv : v.asIdeal = Ideal.span {(p : ℤ)}) :
    IsUnit (N : v.adicCompletionIntegers ℚ) := by
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  letI : Fact (Rat.HeightOneSpectrum.primesEquiv v).val.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  have hg : Rat.HeightOneSpectrum.natGenerator v = p := by
    apply Eq.symm
    apply (hp.dvd_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v).ne_one).mp
    apply (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr
    rw [hv, Ideal.map_span]
    simp only [Set.image_singleton, map_natCast]
    exact Ideal.subset_span (by simp)
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have hu : IsUnit (e (N : v.adicCompletionIntegers ℚ)) := by
    rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    change (Rat.HeightOneSpectrum.natGenerator v).Coprime N
    rw [hg]
    exact hc
  have hback := hu.map e.symm.toRingEquiv.toRingHom
  change IsUnit (e.symm (e (N : v.adicCompletionIntegers ℚ))) at hback
  rw [e.symm_apply_apply] at hback
  exact hback

private theorem completion_natCast_ne_zero (v : HeightOneSpectrum ℤ) (N : ℕ) (hN : N ≠ 0) :
    (N : v.adicCompletion ℚ) ≠ 0 := by
  letI : Fact (Rat.HeightOneSpectrum.primesEquiv v).val.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  intro h
  have he := congrArg (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v) h
  have hh : (N : Padic (Rat.HeightOneSpectrum.primesEquiv v)) = 0 := by
    simpa only [map_natCast, map_zero] using! he
  exact hN (Nat.cast_eq_zero.mp hh)

theorem finiteAdeleIntegralMultiple_iff_away (p N : ℕ) (hp : p.Prime)
    (hc : p.Coprime N) (hN : N ≠ 0) (x : RationalFiniteAdeleRing)
    (hx : x ∈ rationalFiniteAdeleIntegralSet) :
    finiteAdeleIntegralMultiple N x ↔
      awayFromPIntegralMultiple p hp N (rationalFiniteAdeleAwayRestriction p hp x) := by
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨rationalFiniteAdeleAwayRestriction p hp a, ?_, ?_⟩
    · rw [RationalAwayFromPIntegralSet.mem_iff]
      intro v
      exact ((RationalFiniteAdeleIntegralSet.mem_iff _).mp ha) v.1
    · simpa only [map_mul,map_natCast] using! congrArg (rationalFiniteAdeleAwayRestriction p hp) h
  · rintro ⟨a,ha,h⟩
    have hlocal (v : HeightOneSpectrum ℤ) :
        x v / (N : v.adicCompletion ℚ) ∈ v.adicCompletionIntegers ℚ := by
      have hn := completion_natCast_ne_zero v N hN
      by_cases hv : v.asIdeal = Ideal.span {(p : ℤ)}
      · obtain ⟨u,hu⟩ := completion_natCast_isUnit p N hp hc v hv
        have he : (N : v.adicCompletion ℚ) = (u.val : v.adicCompletion ℚ) := by
          exact congrArg (fun t : v.adicCompletionIntegers ℚ => (t : v.adicCompletion ℚ)) hu.symm
        have hi : (N : v.adicCompletion ℚ)⁻¹ ∈ v.adicCompletionIntegers ℚ := by
          rw [he]
          have hh : (u.val : v.adicCompletion ℚ)⁻¹ = (u.inv : v.adicCompletion ℚ) := by
            apply inv_eq_of_mul_eq_one_left
            exact congrArg (fun t : v.adicCompletionIntegers ℚ => (t : v.adicCompletion ℚ)) u.inv_val
          rw [hh]
          exact u.inv.property
        exact (v.adicCompletionIntegers ℚ).mul_mem (x v) (N : v.adicCompletion ℚ)⁻¹
          ((RationalFiniteAdeleIntegralSet.mem_iff _).mp hx v) hi
      · have he := congrArg (fun t : RationalAwayFromPAdeleRing p hp => t ⟨v,hv⟩) h
        change x v = (N : v.adicCompletion ℚ) * a ⟨v,hv⟩ at he
        rw [he, mul_div_cancel_left₀ _ hn]
        exact (RationalAwayFromPIntegralSet.mem_iff _).mp ha ⟨v,hv⟩
    refine ⟨rationalFiniteAdeleIntegralMap (fun v => ⟨x v / N, hlocal v⟩),
      ⟨_, rfl⟩, ?_⟩
    apply Subtype.ext
    funext v
    change x v = (N : v.adicCompletion ℚ) * (x v / N)
    have hn := completion_natCast_ne_zero v N hN
    field_simp

open GeneralLinearCoordinate

private theorem restriction_integral (p : ℕ) (hp : p.Prime)
    (g : GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
    (hg : generalLinearTwoMatrixIntegral (affineGroupPointsMulEquiv (Fin 2) ℚ g)) :
    generalLinearTwoAwayFromPMatrixIntegral
      (affineGroupPointsMulEquiv (Fin 2) ℚ (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp g)) := by
  constructor
  · intro i j
    rw [RationalAwayFromPIntegralSet.mem_iff]
    intro v
    exact (RationalFiniteAdeleIntegralSet.mem_iff _).mp (hg.1 i j) v.1
  · intro i j
    rw [generalLinearTwoAwayFromPPoint_inverse_entry, RationalAwayFromPIntegralSet.mem_iff]
    intro v
    have h := hg.2 i j
    rw [generalLinearTwoPoint_inverse_entry] at h
    exact (RationalFiniteAdeleIntegralSet.mem_iff _).mp h v.1

theorem assembledPrincipalLevel_eq_full (p N : ℕ) (hp : p.Prime)
    (hc : p.Coprime N) (hN : N ≠ 0) :
    generalLinearTwoPrimeToPAssembledPrincipalLevel p hp N =
      generalLinearTwoFiniteAdelePrincipalLevel N := by
  ext g
  change (generalLinearTwoMatrixIntegral (affineGroupPointsMulEquiv (Fin 2) ℚ g) ∧
    (generalLinearTwoAwayFromPMatrixIntegral (affineGroupPointsMulEquiv (Fin 2) ℚ
      (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp g)) ∧
     generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N (affineGroupPointsMulEquiv (Fin 2) ℚ
      (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp g)))) ↔
    (generalLinearTwoMatrixIntegral (affineGroupPointsMulEquiv (Fin 2) ℚ g) ∧
      generalLinearTwoMatrixPrincipalCongruent N (affineGroupPointsMulEquiv (Fin 2) ℚ g))
  have he (i j : Fin 2) :
      rationalFiniteAdeleAwayRestriction p hp (g (entry (Fin 2) ℚ i j) - if i=j then 1 else 0) =
      (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp g) (entry (Fin 2) ℚ i j) -
        (if i=j then 1 else 0) := by
    rw [map_sub]
    split_ifs <;> simp only [map_one,map_zero] <;> rfl
  have hint (hg : generalLinearTwoMatrixIntegral (affineGroupPointsMulEquiv (Fin 2) ℚ g))
      (i j : Fin 2) :
      g (entry (Fin 2) ℚ i j) - (if i=j then 1 else 0) ∈ rationalFiniteAdeleIntegralSet := by
    rw [sub_eq_add_neg]
    exact RationalFiniteAdeleIntegralSet.add_mem (hg.1 i j)
      (RationalFiniteAdeleIntegralSet.neg_mem (RationalFiniteAdeleIntegralSet.ite_eq_mem i j))
  constructor
  · rintro ⟨hg,_,hc'⟩
    refine ⟨hg, fun i j => ?_⟩
    apply (finiteAdeleIntegralMultiple_iff_away p N hp hc hN _ (hint hg i j)).mpr
    rw [he]
    exact hc' i j
  · rintro ⟨hg,hc'⟩
    refine ⟨hg,restriction_integral p hp g hg, fun i j => ?_⟩
    have h := (finiteAdeleIntegralMultiple_iff_away p N hp hc hN _ (hint hg i j)).mp (hc' i j)
    rw [he] at h
    exact h

theorem standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    (standardModularCoverPrimeToPFiniteAdelicLevel p hp c).subgroup =
      generalLinearTwoFiniteAdelePrincipalLevel c.1 :=
  assembledPrincipalLevel_eq_full p c.1 hp c.2.2.symm c.ne_zero

end
end VasiuICM
