import RequestProject.Vasiu.OriginalPrescribedFullLocalDomain
import RequestProject.Vasiu.OriginalPrescribedLocalPolynomialRepresentatives
import RequestProject.Vasiu.NormalStageClearedFraction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Normality of the actual original full-limit local rings, obtained by
finite monic-equation descent. No Noetherian hypothesis on the full limit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace VasiuICM

 theorem map_eval_scaleRoots_monic
    {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (f : A →+* B) (q : A[X]) (hq : q.Monic) (a b : A) :
    f ((q.scaleRoots b).eval a) =
      ((q.map f).scaleRoots (f b)).eval (f a) := by
  rw [← eval₂_at_apply, ← eval_map, map_scaleRoots]
  rw [hq.leadingCoeff, map_one]
  exact one_ne_zero

namespace StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

theorem originalFullLocalization_isIntegrallyClosed (h3 : IsUnit (3 : R)) :
    IsIntegrallyClosed (Localization.AtPrime P) := by
  letI := originalFullLocalization_isDomain R P h3
  apply (isIntegrallyClosed_iff (FractionRing (Localization.AtPrime P))).mpr
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Localization.AtPrime P) x
  obtain ⟨q, hq, hqx⟩ := hx
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hclear : (q.scaleRoots b).eval a = 0 := by
    apply IsFractionRing.injective (Localization.AtPrime P) (FractionRing (Localization.AtPrime P))
    rw [map_zero, ← eval₂_at_apply]
    apply scaleRoots_eval₂_eq_zero_of_eval₂_div_eq_zero
      (IsFractionRing.injective (Localization.AtPrime P) (FractionRing (Localization.AtPrime P)))
    · rw [hab]
      exact hqx
    · exact hb
  obtain ⟨j, hij, Q, hQ, hQmap⟩ := originalStageLocal_exists_monicPolynomial_above R P
    (originalUnitDrinfeldLevelThree R) q hq
  obtain ⟨k, hjk, v, hv⟩ := originalStageLocal_exists_tuple_above R P j 2
    (fun t => if t.val = 0 then a else b)
  let A := v 0
  let B := v 1
  let Qk := Q.map (originalStageLocalTransition R P hjk)
  have hQk : Qk.Monic := hQ.map _
  have hQkm : Qk.map (originalStageLocalToFull R P k) = q := by
    dsimp only [Qk]
    rw [Polynomial.map_map, originalStageLocalToFull_comp_transition, hQmap]
  have hA : originalStageLocalToFull R P k A = a := by simpa [A] using! hv 0
  have hB : originalStageLocalToFull R P k B = b := by simpa [B] using! hv 1
  have hz : originalStageLocalToFull R P k ((Qk.scaleRoots B).eval A) = 0 := by
    rw [map_eval_scaleRoots_monic _ Qk hQk, hQkm, hA, hB]
    exact hclear
  obtain ⟨l, hkl, hzero⟩ := originalStageLocal_eventually_zero R P k
    ((Qk.scaleRoots B).eval A) hz
  letI := (originalStageLocal_domain_normal R P h3 l).1
  letI := (originalStageLocal_domain_normal R P h3 l).2
  let t := originalStageLocalTransition R P hkl
  let f := originalStageLocalToFull R P l
  have hta : f (t A) = a := by
    exact (congrArg (fun g => g A)
      (originalStageLocalToFull_comp_transition R P hkl)).trans hA
  have htb : f (t B) = b := by
    exact (congrArg (fun g => g B)
      (originalStageLocalToFull_comp_transition R P hkl)).trans hB
  have hrel : ((Qk.map t).scaleRoots (t B)).eval (t A) = 0 := by
    rw [← map_eval_scaleRoots_monic t Qk hQk]
    exact hzero
  obtain ⟨c, hc⟩ := normalStage_fraction_mem_range f (t A) (t B)
    (by rw [htb]; exact hb0) (Qk.map t) (hQk.map t) hrel
  refine ⟨c, ?_⟩
  rw [hta, htb, hab] at hc
  exact hc

/-- Both local algebra properties concern the stalks of the literal original
full scheme, not stalks of a substitute finite stage. -/
theorem originalPrescribedDrinfeldLimitScheme_stalk_domain_normal
    (h3 : IsUnit (3 : R)) (x : originalPrescribedDrinfeldLimitScheme R) :
    IsDomain ((originalPrescribedDrinfeldLimitScheme R).presheaf.stalk x) ∧
      IsIntegrallyClosed ((originalPrescribedDrinfeldLimitScheme R).presheaf.stalk x) := by
  letI := originalFullLocalization_isDomain R x.asIdeal h3
  letI := originalFullLocalization_isIntegrallyClosed R x.asIdeal h3
  let e := (Spec.stalkIso (originalPrescribedDrinfeldLimitRing R) x).commRingCatIsoToRingEquiv
  exact ⟨Function.Injective.isDomain e.toRingHom e.injective,
    IsIntegrallyClosed.of_equiv e.symm⟩

end StandardModularUniversalProjectiveCurve
end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_isIntegrallyClosed
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitScheme_stalk_domain_normal
