import RequestProject.Conditional.HodgeCompletedLocalRing
import RequestProject.Conditional.HodgeTensorFamilyComparison

/-!
# Completed local ring from an indexed Hodge tensor family

This file preserves the legacy indexed tensor-family compatibility formulation of
Lemma `lem:tangent` through Proposition `prop:completed-local` of
`Vasiu_integral_models_streamlined.tex`.
-/

universe uO uR uS uH uI uE

namespace VasiuICM

namespace HodgeCompletedLocalPresentation

/-- **Completed-local equivalence from the indexed tensor family in Lemma
`lem:tangent` and Proposition `prop:completed-local`.**

The family comparison first derives the simultaneous equation and then the
single tensor-equation comparison.  The already verified tangent/cotangent,
Cohen–Nakayama, and equal-dimension arguments supply the equivalence. -/
noncomputable def completedLocalEquiv_ofTensorFamilyComparison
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
      HodgeTensorFamilyComparison theta Hlocal Hres ι) :
    R ≃ₐ[O] S :=
  completedLocalEquiv_ofTensorEquationComparison Cohen theta local_R local_S
    noetherian_R noetherian_S domain_R domain_S Hlocal Hres finiteDimension
    dimension_eq comparison.toHodgeTensorEquationComparison

end HodgeCompletedLocalPresentation
end VasiuICM
