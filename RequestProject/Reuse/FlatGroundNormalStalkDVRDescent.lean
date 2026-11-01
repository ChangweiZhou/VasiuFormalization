import RequestProject.Reuse.AffineAwayNormalStalkDVRDescent
import RequestProject.Reuse.FlatGroundAwayLocalInputs

/-! Original flat-ground specialization. The nonzero local denominator and
actual generic-open injection are consequences of flatness over the ground
domain. Only the actual DVR extension leaf is retained. -/
noncomputable section
namespace VasiuICM
variable (O A : Type*) [CommRing O] [IsDomain O] [CommRing A]
  [Algebra O A] [Module.Flat O A]

theorem flatGround_existsUnique_of_normal_maximal_stalk_dvr_lifts
    (pi : O) (hpi : pi ≠ 0)
    (hdom : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m))
    (hnoeth : ∀ (m : Ideal A) [m.IsMaximal], IsNoetherianRing (Localization.AtPrime m))
    (hnormal : ∀ (m : Ideal A) [m.IsMaximal], IsIntegrallyClosed (Localization.AtPrime m))
    {B : Type*} [CommRing B] (f : B →+* Localization.Away (algebraMap O A pi))
    (hdvr : ∀ (m : Ideal A) [m.IsMaximal],
      letI := hdom m
      ∀ q : Ideal (Localization.AtPrime m), ∀ hq : q.IsPrime,
      ∀ _ : @IsDiscreteValuationRing (Localization.AtPrime q) _
        (IsLocalization.isDomain_of_local_atPrime hq),
      ∃ g : B →+* Localization.AtPrime q,
        (Localization.mapToFractionRing (FractionRing (Localization.AtPrime m))
          q.primeCompl (Localization.AtPrime q)
          (@Ideal.primeCompl_le_nonZeroDivisors (Localization.AtPrime m) _ _ q hq)).toRingHom.comp g =
            (affineAwayToLocalFraction A (algebraMap O A pi) m (flatGround_atPrime_ne_zero O A pi hpi m)).comp f) :
    ∃! g : B →+* A,
      (algebraMap A (Localization.Away (algebraMap O A pi))).comp g = f := by
  exact affineAway_existsUnique_of_normal_maximal_stalk_dvr_lifts
    A (algebraMap O A pi) hdom hnoeth hnormal
    (fun m _ => flatGround_atPrime_ne_zero O A pi hpi m) f
    (flatGround_away_injective O A pi hpi) hdvr

end VasiuICM
#print axioms VasiuICM.flatGround_existsUnique_of_normal_maximal_stalk_dvr_lifts
