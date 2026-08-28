import Mathlib.LinearAlgebra.Dual.Lemmas
import RequestProject.Conditional.HodgeTangentComparison
import RequestProject.Conditional.LieQuotientTangentModel

/-!
# Source-faithful Hodge–Lie tangent comparison

This file replaces direct cotangent identifications at the geometric boundary
of Lemma `lem:tangent` in `Vasiu_integral_models_streamlined.tex`.  Its common
model is the actual quotient `𝔤_k/(𝔤_k∩𝔮_k)`, and the slice identification is
derived from transversality.
-/

universe uO uR uS uH

namespace VasiuICM

/-- **Source-faithful geometric input for Lemma `lem:tangent`.**

`TensorLie` is `𝔤_k`, `SiegelParabolicLie` is the ambient `𝔮_k`, and
`SliceLie` is the tangent space of the chosen formal slice.  The source tangent
space is identified with the actual quotient `𝔤_k/(𝔤_k∩𝔮_k)` while the target
tangent is identified with the transverse slice.  No tangent/cotangent
bijectivity, completed-local equivalence, or smoothness conclusion is stored. -/
structure HodgeLieTangentComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S)
    (Hlocal : CompleteLocalRingHypotheses theta)
    (Hres : ResidueFieldMapSurjective theta Hlocal.local_map) where
  AmbientLie : Type uH
  ambientAddCommGroup : AddCommGroup AmbientLie
  ambientModule : Module (IsLocalRing.ResidueField R) AmbientLie
  TensorLie : Submodule (IsLocalRing.ResidueField R) AmbientLie
  SiegelParabolicLie : Submodule (IsLocalRing.ResidueField R) AmbientLie
  SliceLie : Submodule (IsLocalRing.ResidueField R) TensorLie
  sliceTransverse :
    IsCompl SliceLie (LieParabolicSubmodule TensorLie SiegelParabolicLie)
  sourceTangentIdentification :
    ClosedPointTangent R ≃ₗ[IsLocalRing.ResidueField R]
      LieQuotientTangentModel TensorLie SiegelParabolicLie
  targetSliceIdentification :
    TransportedClosedPointTangent R S theta Hlocal.local_map Hres
      ≃ₗ[IsLocalRing.ResidueField R] SliceLie
  compatibility : sourceTangentIdentification.toLinearMap.comp
      (closedPointTangentMap theta Hlocal.local_map Hres) =
    (sliceComplementEquivLieQuotient TensorLie SiegelParabolicLie SliceLie
      sliceTransverse).toLinearMap.comp targetSliceIdentification.toLinearMap

namespace HodgeLieTangentComparison

variable {O : Type uO} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing R] [CommRing S]
variable [Algebra O R] [Algebra O S]
variable [IsLocalRing R] [IsLocalRing S]
variable {theta : R →ₐ[O] S}
variable {Hlocal : CompleteLocalRingHypotheses theta}
variable {Hres : ResidueFieldMapSurjective theta Hlocal.local_map}

attribute [local instance] HodgeLieTangentComparison.ambientAddCommGroup
attribute [local instance] HodgeLieTangentComparison.ambientModule
/-- **Actual tangent isomorphism supplied by Lemma `lem:tangent`.**

Its forward map is precisely the tangent map dual to equation (6.4).  The
inverse is derived from the two source-faithful identifications with
`𝔤_k/(𝔤_k∩𝔮_k)`, using transversality for the slice side. -/
noncomputable def tangentLinearEquiv
    (C : HodgeLieTangentComparison theta Hlocal Hres) :
    TransportedClosedPointTangent R S theta Hlocal.local_map Hres
      ≃ₗ[IsLocalRing.ResidueField R] ClosedPointTangent R :=
  LinearEquiv.of_comp_eq (closedPointTangentMap theta Hlocal.local_map Hres)
    (C.targetSliceIdentification.trans
      (sliceComplementEquivLieQuotient C.TensorLie C.SiegelParabolicLie C.SliceLie
        C.sliceTransverse))
    C.sourceTangentIdentification C.compatibility

/-- The underlying map of the tangent equivalence in Lemma `lem:tangent` is
the actual tangent map. -/
@[simp] theorem tangentLinearEquiv_apply
    (C : HodgeLieTangentComparison theta Hlocal Hres)
    (v : TransportedClosedPointTangent R S theta Hlocal.local_map Hres) :
    C.tangentLinearEquiv v = closedPointTangentMap theta Hlocal.local_map Hres v := by
  apply LinearEquiv.of_comp_eq_apply

/-- The actual tangent map of equation (6.4) is bijective, derived from the Lie
quotient and transverse slice. -/
theorem tangentMap_bijective
    (C : HodgeLieTangentComparison theta Hlocal Hres) :
    Function.Bijective (closedPointTangentMap theta Hlocal.local_map Hres) :=
  LinearEquiv.of_comp_eq_bijective _
    (C.targetSliceIdentification.trans
      (sliceComplementEquivLieQuotient C.TensorLie C.SiegelParabolicLie C.SliceLie
        C.sliceTransverse))
    C.sourceTangentIdentification C.compatibility

/-- Injectivity of the actual tangent map in Lemma `lem:tangent`. -/
theorem tangentMap_injective
    (C : HodgeLieTangentComparison theta Hlocal Hres) :
    Function.Injective (closedPointTangentMap theta Hlocal.local_map Hres) :=
  C.tangentMap_bijective.1

/-- Surjectivity of the actual tangent map in Lemma `lem:tangent`. -/
theorem tangentMap_surjective
    (C : HodgeLieTangentComparison theta Hlocal Hres) :
    Function.Surjective (closedPointTangentMap theta Hlocal.local_map Hres) :=
  C.tangentMap_bijective.2

/-- Bijectivity of the actual cotangent map in Lemma `lem:tangent`, obtained by
duality from the Lie-quotient tangent isomorphism. -/
theorem cotangentMap_bijective
    (C : HodgeLieTangentComparison theta Hlocal Hres) :
    Function.Bijective (closedPointCotangentMap theta Hlocal.local_map Hres) :=
  LinearMap.dualMap_bijective_iff.mp C.tangentMap_bijective

/-- **Existing cotangent comparison derived from the Lie tangent model in
Lemma `lem:tangent`.**

The model identifications in the resulting structure are reconstructed from
the now-bijective actual cotangent map, rather than accepted as primitive
geometric fields. -/
noncomputable def toHodgeCotangentComparison
    (C : HodgeLieTangentComparison theta Hlocal Hres) :
    HodgeCotangentComparison theta Hlocal Hres :=
  HodgeCotangentComparison.ofCotangentMapBijective theta Hlocal Hres
    C.cotangentMap_bijective

/-- The Lie tangent comparison supplies the exact cotangent-surjectivity input
used by Cohen/Nakayama in Proposition `prop:completed-local`. -/
theorem toHodgeCotangentComparison_toCotangentMapSurjective
    (C : HodgeLieTangentComparison theta Hlocal Hres) :
    CotangentMapSurjective theta :=
  C.toHodgeCotangentComparison.toCotangentMapSurjective

end HodgeLieTangentComparison

end VasiuICM
