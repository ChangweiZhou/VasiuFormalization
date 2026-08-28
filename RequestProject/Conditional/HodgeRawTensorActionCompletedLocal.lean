import RequestProject.Conditional.HodgeCompletedLocalRing
import RequestProject.Conditional.HodgeRawTensorActionComparison

/-!
# Completed local ring from a raw tensor-action comparison

This file carries the preferred raw-action formulation of Lemma `lem:tangent`
through Proposition `prop:completed-local` of
`Vasiu_integral_models_streamlined.tex` by reusing the established
Kodaira--Spencer, cotangent, Cohen--Nakayama, and dimension pipeline.
-/

universe uO uR uS uH uI uE

namespace VasiuICM
namespace HodgeCompletedLocalPresentation

/-- **Completed-local equivalence from raw tensor actions in Lemma `lem:tangent`
and Proposition `prop:completed-local`.**  No common-kernel equality, duality,
Cohen--Nakayama argument, or dimension argument is re-assumed or repeated. -/
noncomputable def completedLocalEquiv_ofRawTensorActionComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    {ι : Type uI}
    (comparison : let _ := local_R; let _ := local_S
      HodgeRawTensorActionComparison.{uO, uR, uS, uH, uI, uE}
        theta Hlocal Hres ι) :
    R ≃ₐ[O] S :=
  completedLocalEquiv_ofKodairaSpencerComparison Cohen theta local_R local_S
    noetherian_R noetherian_S domain_R domain_S Hlocal Hres finiteDimension
    dimension_eq comparison.toHodgeKodairaSpencerComparison

end HodgeCompletedLocalPresentation
end VasiuICM

namespace VasiuICM.HodgeCompletedLocalPresentation

/-- **Completed-local equivalence from actual mixed tensors — Lemma
`lem:tangent` and Proposition `prop:completed-local`.**  The raw maps are
constructed from the ambient representation and supplied tensor family; all
quotient, tangent, cotangent, and completed-local arguments are reused. -/
noncomputable def completedLocalEquiv_ofMixedTensorActionComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    {ι : Type uI} [Fintype ι]
    (comparison : let _ := local_R; let _ := local_S
      HodgeMixedTensorActionComparison.{uO, uR, uS, uH, uI, uE}
        theta Hlocal Hres ι) : R ≃ₐ[O] S :=
  completedLocalEquiv_ofRawTensorActionComparison Cohen theta local_R local_S
    noetherian_R noetherian_S domain_R domain_S Hlocal Hres finiteDimension
    dimension_eq comparison.toHodgeRawTensorActionComparison

end VasiuICM.HodgeCompletedLocalPresentation
