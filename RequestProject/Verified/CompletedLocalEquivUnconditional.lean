import RequestProject.Bridge
import RequestProject.Verified.CompleteLocalNakayamaSurjectivity

/-!
# The completed-local bridge without the Cohen/Nakayama hypothesis

`RequestProject/Verified/CompleteLocalNakayamaSurjectivity.lean` proves the complete-local
package `VasiuICM.CompleteLocalTangentSurjectivityPackage` that the wrappers of
`RequestProject/Bridge.lean` carried as a hypothesis named `Cohen`.  This file records the
consequences: the completed-local equivalence of Proposition `prop:completed-local`
(equation (6.4)) of `Vasiu_integral_models_streamlined.tex`, and the local formal
smoothness conclusion drawn from it, no longer take that package as an argument.

Nothing else changes: the remaining hypotheses of each wrapper (the comparison data, the
dimension inputs, and — for smoothness — the isolated completed-local smoothness
criterion) are exactly as before.
-/

universe uO uA uR uS uH uI uE u v w

namespace VasiuICM

/-- **Proposition `prop:completed-local`, §6.2, with the Cohen/Nakayama input discharged.**

`VasiuICM.completedLocal_equiv` without its `Cohen` argument: the completed-local
equivalence (6.4) now follows from the presentation data alone. -/
noncomputable def completedLocal_equiv_unconditional
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (D : HodgeCompletedLocalPresentation O R S) :
    R ≃ₐ[O] S :=
  completedLocal_equiv completeLocalTangentSurjectivityPackage D

/-- **Lemma `lem:tangent` and Proposition `prop:completed-local`, §6.2, with the
Cohen/Nakayama input discharged.**

`VasiuICM.completedLocal_equiv_ofCotangentComparison` without its `Cohen` argument. -/
noncomputable def completedLocal_equiv_ofCotangentComparison_unconditional
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : @HodgeCotangentComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  completedLocal_equiv_ofCotangentComparison completeLocalTangentSurjectivityPackage
    theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison

/-- **Lemma `lem:tangent` and Proposition `prop:completed-local`, §6.2, with the
Cohen/Nakayama input discharged.**

`VasiuICM.completedLocal_equiv_ofLieTangentComparison` without its `Cohen` argument. -/
noncomputable def completedLocal_equiv_ofLieTangentComparison_unconditional
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : @HodgeLieTangentComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  completedLocal_equiv_ofLieTangentComparison completeLocalTangentSurjectivityPackage
    theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison

/-- **Lemma `lem:tangent` and Proposition `prop:completed-local`, §6.2, with the
Cohen/Nakayama input discharged.**

`VasiuICM.completedLocal_equiv_ofKodairaSpencerComparison` without its `Cohen`
argument. -/
noncomputable def completedLocal_equiv_ofKodairaSpencerComparison_unconditional
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : @HodgeKodairaSpencerComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  completedLocal_equiv_ofKodairaSpencerComparison completeLocalTangentSurjectivityPackage
    theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison

/-- **Proposition `prop:completed-local`, §6.2, two-tier form, with the Cohen/Nakayama
input discharged.**

`VasiuICM.completedLocal_equiv_ofTwoTierTensorComparison` without its `Cohen`
argument. -/
noncomputable def completedLocal_equiv_ofTwoTierTensorComparison_unconditional
    {O : Type u} {R : Type v} {S : Type w}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : let _ := local_R; let _ := local_S
      HodgeTwoTierTensorComparison theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  completedLocal_equiv_ofTwoTierTensorComparison completeLocalTangentSurjectivityPackage
    theta local_R local_S noetherian_R noetherian_S domain_R domain_S
    Hlocal Hres finiteDimension dimension_eq comparison

/-- **Proposition `prop:completed-local`, §6.2 — local formal smoothness, with the
Cohen/Nakayama input discharged.**

`VasiuICM.local_formallySmooth_of_completedPowerSeries` without its `Cohen` argument.
The isolated completed-local smoothness criterion is a separate hypothesis and is
untouched. -/
theorem local_formallySmooth_of_completedPowerSeries_unconditional
    {O : Type uO} {A : Type uA} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing A] [CommRing R] [CommRing S]
    [Algebra O A] [Algebra O R] [Algebra O S]
    (SmoothCriterion : CompletedLocalSmoothnessCriterionPackage.{uO, uA, uR, uS})
    (D : HodgeLocalSmoothnessPresentation O A R S) :
    Algebra.FormallySmooth O A :=
  local_formallySmooth_of_completedPowerSeries completeLocalTangentSurjectivityPackage
    SmoothCriterion D

end VasiuICM
