import RequestProject.Reuse.AffineAwayLocalFractionComparison
import RequestProject.Reuse.NormalDomainDVRLocalRingHomExtension

/-! Actual generic-open ring-map descent through normal Noetherian maximal
stalks. The affine ring A itself is not assumed Noetherian or a domain.
The target ring B is arbitrary. Actual DVR lifts remain the explicit geometric
input; no normal-scheme EP or local-neighborhood conclusion is assumed. -/
noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (t : A)

theorem affineAway_existsUnique_of_normal_maximal_stalk_dvr_lifts
    (hdom : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m))
    (hnoeth : ∀ (m : Ideal A) [m.IsMaximal], IsNoetherianRing (Localization.AtPrime m))
    (hnormal : ∀ (m : Ideal A) [m.IsMaximal], IsIntegrallyClosed (Localization.AtPrime m))
    (ht : ∀ (m : Ideal A) [m.IsMaximal], algebraMap A (Localization.AtPrime m) t ≠ 0)
    {B : Type*} [CommRing B] (f : B →+* Localization.Away t)
    (hinj : Function.Injective (algebraMap A (Localization.Away t)))
    (hdvr : ∀ (m : Ideal A) [m.IsMaximal],
      letI := hdom m
      ∀ q : Ideal (Localization.AtPrime m), ∀ hq : q.IsPrime,
      ∀ _ : @IsDiscreteValuationRing (Localization.AtPrime q) _
        (IsLocalization.isDomain_of_local_atPrime hq),
      ∃ g : B →+* Localization.AtPrime q,
        (Localization.mapToFractionRing (FractionRing (Localization.AtPrime m))
          q.primeCompl (Localization.AtPrime q)
          (@Ideal.primeCompl_le_nonZeroDivisors (Localization.AtPrime m) _ _ q hq)).toRingHom.comp g =
            (affineAwayToLocalFraction A t m (ht m)).comp f) :
    ∃! g : B →+* A, (algebraMap A (Localization.Away t)).comp g = f := by
  apply affineAwayRingHom_existsUnique_of_maximal_local_lifts A t f hinj
  intro m hm
  letI : m.IsMaximal := hm
  letI := hdom m
  letI := hnoeth m
  letI := hnormal m
  obtain ⟨g,hg,_⟩ :=
    NormalFractionSeparator.existsUnique_ringHom_of_dvr_local_lifts
      (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
      ((affineAwayToLocalFraction A t m (ht m)).comp f) (hdvr m)
  refine ⟨g,fun b => ?_⟩
  apply affineAwayLocalCoefficient_eq_of_fraction_eq A t m (ht m)
  exact congrArg (fun k : B →+* FractionRing (Localization.AtPrime m) => k b) hg

/-- Any structural ground map is retained by the same descended ring map,
using only the actual generic-open injection. -/
theorem affineAway_descended_respects_ground
    (O : Type*) [CommRing O] [Algebra O A]
    {B : Type*} [CommRing B] [Algebra O B]
    (f : B →+* Localization.Away t) (g : B →+* A)
    (hinj : Function.Injective (algebraMap A (Localization.Away t)))
    (hg : (algebraMap A (Localization.Away t)).comp g = f)
    (hf : f.comp (algebraMap O B) =
      (algebraMap A (Localization.Away t)).comp (algebraMap O A)) :
    g.comp (algebraMap O B) = algebraMap O A := by
  ext r
  apply hinj
  calc
    algebraMap A (Localization.Away t) (g (algebraMap O B r)) =
        f (algebraMap O B r) :=
      congrArg (fun k : B →+* Localization.Away t => k (algebraMap O B r)) hg
    _ = algebraMap A (Localization.Away t) (algebraMap O A r) :=
      congrArg (fun k : O →+* Localization.Away t => k r) hf

end VasiuICM
#print axioms VasiuICM.affineAway_existsUnique_of_normal_maximal_stalk_dvr_lifts
#print axioms VasiuICM.affineAway_descended_respects_ground
