import RequestProject.Verified.SurjectiveEqualDimension
import RequestProject.Conditional.HodgeTensorEquationComparison

/-!
# The completed-local-ring step in the Hodge branch

This file gives a source-faithful presentation of the algebraic data surrounding
(6.4) in `Vasiu_integral_models_streamlined.tex`, Proposition
`prop:completed-local`.  Surjectivity uses both residue-field and cotangent
surjectivity; injectivity then follows from equal finite Krull dimension.
-/

universe uO uR uS

namespace VasiuICM

/-- **Completed-local presentation for equation (6.4), Proposition
`prop:completed-local`.**

This records the completed-ring hypotheses supplied by the group-adapted
deformation.  It does not store surjectivity, injectivity, an equivalence, or
formal smoothness.  Residue-field surjectivity makes explicit the source's
identification of the two closed-point residue fields. -/
structure HodgeCompletedLocalPresentation
    (O : Type uO) (R : Type uR) (S : Type uS)
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S] where
  theta : R →ₐ[O] S
  local_R : IsLocalRing R
  local_S : IsLocalRing S
  noetherian_R : IsNoetherianRing R
  noetherian_S : IsNoetherianRing S
  domain_R : IsDomain R
  domain_S : IsDomain S
  completeLocalHypotheses : @CompleteLocalRingHypotheses O R S _ _ _ _ _
    local_R local_S theta
  residueFieldMapSurjective :
    @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      completeLocalHypotheses.local_map
  tangentMapSurjective : @CotangentMapSurjective O R S _ _ _ _ _
    local_R local_S theta
  finiteDimension : ringKrullDim R < ⊤
  dimension_eq : ringKrullDim R = ringKrullDim S

namespace HodgeCompletedLocalPresentation

/-- **Completed-local presentation constructed from Lemma `lem:tangent`.**

The cotangent-surjectivity field is derived from the concrete comparison with
the common Lie cotangent model; it is not accepted as a separate input. -/
noncomputable def ofCotangentComparison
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
    HodgeCompletedLocalPresentation O R S where
  theta := theta
  local_R := local_R
  local_S := local_S
  noetherian_R := noetherian_R
  noetherian_S := noetherian_S
  domain_R := domain_R
  domain_S := domain_S
  completeLocalHypotheses := Hlocal
  residueFieldMapSurjective := Hres
  tangentMapSurjective := comparison.toCotangentMapSurjective
  finiteDimension := finiteDimension
  dimension_eq := dimension_eq

/-- **Completed-local presentation derived from the Lie tangent model in
Lemma `lem:tangent`.**

This proceeds through `toHodgeCotangentComparison` and reuses the existing
Cohen/Nakayama-facing constructor without repeating its proof. -/
noncomputable def ofLieTangentComparison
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
    HodgeCompletedLocalPresentation O R S :=
  ofCotangentComparison theta local_R local_S noetherian_R noetherian_S
    domain_R domain_S Hlocal Hres finiteDimension dimension_eq
    comparison.toHodgeCotangentComparison

variable {O : Type uO} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing R] [CommRing S]
variable [Algebra O R] [Algebra O S]

/-- **Completed-local presentation derived from the actual Kodaira–Spencer
range statement in Lemma `lem:tangent`.**

This factors through the derived Lie tangent comparison, so neither duality nor
the Cohen/Nakayama and dimension arguments are repeated. -/
noncomputable def ofKodairaSpencerComparison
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
    HodgeCompletedLocalPresentation O R S :=
  ofLieTangentComparison theta local_R local_S noetherian_R noetherian_S
    domain_R domain_S Hlocal Hres finiteDimension dimension_eq
    comparison.toHodgeLieTangentComparison

/-- **Completed-local presentation derived from the linearized tensor equations
in Lemma `lem:tangent`.**

This preferred constructor first derives the exact Kodaira–Spencer range and
then reuses the existing comparison pipeline; no quotient calculation,
duality, Cohen–Nakayama, or dimension argument is repeated. -/
noncomputable def ofTensorEquationComparison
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
    (comparison : @HodgeTensorEquationComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    HodgeCompletedLocalPresentation O R S :=
  ofKodairaSpencerComparison theta local_R local_S noetherian_R noetherian_S
    domain_R domain_S Hlocal Hres finiteDimension dimension_eq
    comparison.toHodgeKodairaSpencerComparison

/-- **Surjectivity step of Proposition `prop:completed-local`.**

The common residue field, the tangent/cotangent condition of Lemma
`lem:tangent`, completeness, and Noetherianity give surjectivity through the
corrected Cohen/Nakayama interface. -/
theorem theta_surjective
    (P : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (D : HodgeCompletedLocalPresentation O R S) :
    Function.Surjective D.theta := by
  letI := D.local_R
  letI := D.local_S
  letI := D.noetherian_R
  letI := D.noetherian_S
  exact P.surjective (O := O) (R := R) (S := S) D.theta
    D.completeLocalHypotheses D.residueFieldMapSurjective D.tangentMapSurjective

/-- **Injectivity step of Proposition `prop:completed-local`.**

Once corrected Cohen/Nakayama gives surjectivity, equality and finiteness of
Krull dimensions force the kernel of (6.4) to vanish. -/
theorem theta_injective
    (P : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (D : HodgeCompletedLocalPresentation O R S) :
    Function.Injective D.theta := by
  letI := D.local_R
  letI := D.local_S
  letI := D.noetherian_R
  letI := D.noetherian_S
  letI := D.domain_R
  letI := D.domain_S
  exact RingHom.injective_of_surjective_of_ringKrullDim_eq D.theta.toRingHom
    (D.theta_surjective P) D.finiteDimension D.dimension_eq

/-- **Completed local-ring equivalence, Proposition `prop:completed-local`.**

The homomorphism (6.4) becomes an algebra equivalence, derived from corrected
Cohen/Nakayama surjectivity and the equal-dimension domain argument. -/
noncomputable def completedLocalEquiv
    (P : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (D : HodgeCompletedLocalPresentation O R S) :
    R ≃ₐ[O] S := by
  letI := D.local_R
  letI := D.local_S
  letI := D.noetherian_R
  letI := D.noetherian_S
  letI := D.domain_R
  letI := D.domain_S
  exact AlgEquiv.ofSurjectiveOfRingKrullDimEq D.theta
    (D.theta_surjective P) D.finiteDimension D.dimension_eq

/-- Application formula for the completed-local equivalence of Proposition
`prop:completed-local`: its forward map is exactly (6.4). -/
@[simp] theorem completedLocalEquiv_apply
    (P : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (D : HodgeCompletedLocalPresentation O R S) (r : R) :
    D.completedLocalEquiv P r = D.theta r := by
  letI := D.local_R
  letI := D.local_S
  letI := D.noetherian_R
  letI := D.noetherian_S
  letI := D.domain_R
  letI := D.domain_S
  rfl

/-- **Completed-local equivalence derived from the concrete content of Lemma
`lem:tangent`.**

The exact remaining geometric boundary is the pair of cotangent
identifications with the common Lie quotient model and their compatibility,
packaged by `comparison`. -/
noncomputable def completedLocalEquiv_ofCotangentComparison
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
    (comparison : @HodgeCotangentComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  (ofCotangentComparison theta local_R local_S noetherian_R noetherian_S
    domain_R domain_S Hlocal Hres finiteDimension dimension_eq comparison).completedLocalEquiv Cohen

/-- **Completed-local equivalence derived from the actual Lie quotient tangent
model in Lemma `lem:tangent` and Proposition `prop:completed-local`.**

The construction deliberately factors through
`completedLocalEquiv_ofCotangentComparison`, so the Cohen/Nakayama and
dimension arguments remain centralized. -/
noncomputable def completedLocalEquiv_ofLieTangentComparison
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
    (comparison : @HodgeLieTangentComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  completedLocalEquiv_ofCotangentComparison Cohen theta local_R local_S
    noetherian_R noetherian_S domain_R domain_S Hlocal Hres finiteDimension
    dimension_eq comparison.toHodgeCotangentComparison

/-- **Completed-local equivalence derived from the actual Kodaira–Spencer
range assertion in Lemma `lem:tangent` and Proposition
`prop:completed-local`.**

The construction factors through the derived Lie tangent comparison and its
existing completed-local constructor. -/
noncomputable def completedLocalEquiv_ofKodairaSpencerComparison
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
    (comparison : @HodgeKodairaSpencerComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  completedLocalEquiv_ofLieTangentComparison Cohen theta local_R local_S
    noetherian_R noetherian_S domain_R domain_S Hlocal Hres finiteDimension
    dimension_eq comparison.toHodgeLieTangentComparison

/-- **Completed-local equivalence derived from the linearized tensor-equation
form of Lemma `lem:tangent` and Proposition `prop:completed-local`.**

It factors through the derived exact-range Kodaira–Spencer comparison and the
existing completed-local pipeline. -/
noncomputable def completedLocalEquiv_ofTensorEquationComparison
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
    (comparison : @HodgeTensorEquationComparison O R S _ _ _ _ _ local_R local_S
      theta Hlocal Hres) :
    R ≃ₐ[O] S :=
  completedLocalEquiv_ofKodairaSpencerComparison Cohen theta local_R local_S
    noetherian_R noetherian_S domain_R domain_S Hlocal Hres finiteDimension
    dimension_eq comparison.toHodgeKodairaSpencerComparison

end HodgeCompletedLocalPresentation

end VasiuICM
