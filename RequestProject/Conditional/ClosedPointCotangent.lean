import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Cotangent
import RequestProject.Conditional.CompleteLocalTangentSurjectivity

/-!
# The closed-point cotangent map

This file makes concrete the covariant map on `𝔪/𝔪²` induced by equation
(6.4) in Proposition `prop:completed-local` of
`Vasiu_integral_models_streamlined.tex`.
-/

universe uO uR uS

namespace VasiuICM

/-- **Closed-point cotangent space used in Lemma `lem:tangent`.**

This is Mathlib's actual residue-field vector space `𝔪_R/𝔪_R²`. -/
abbrev ClosedPointCotangent (R : Type uR) [CommRing R] [IsLocalRing R] :=
  IsLocalRing.CotangentSpace R

/-- **Residue-field identification implicit in equation (6.4).**

A surjective induced map between residue fields is bijective because its
source is a field, and therefore gives a ring equivalence.  The two residue
fields are kept as distinct types rather than identified by equality. -/
noncomputable def residueFieldRingEquiv
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (hlocal : IsLocalHom theta.toRingHom)
    (hsurj : ResidueFieldMapSurjective theta hlocal) :
    IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S := by
  letI : IsLocalHom theta.toRingHom := hlocal
  exact RingEquiv.ofBijective (IsLocalRing.ResidueField.map theta.toRingHom)
    ⟨RingHom.injective _, hsurj⟩

/-- **Target cotangent space with scalars transported for Lemma
`lem:tangent`.**

The underlying additive group is `𝔪_S/𝔪_S²`; scalars from `κ_R` act through
the residue-field equivalence induced by `theta`. -/
def TransportedClosedPointCotangent
    {O : Type uO} (R : Type uR) (S : Type uS)
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (hlocal : IsLocalHom theta.toRingHom)
    (hsurj : ResidueFieldMapSurjective theta hlocal) : Type uS :=
  let _ := hsurj
  ClosedPointCotangent S

noncomputable instance transportedClosedPointCotangentAddCommGroup
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (hlocal : IsLocalHom theta.toRingHom)
    (hsurj : ResidueFieldMapSurjective theta hlocal) :
    AddCommGroup (TransportedClosedPointCotangent R S theta hlocal hsurj) :=
  inferInstanceAs (AddCommGroup (ClosedPointCotangent S))

noncomputable instance transportedClosedPointCotangentModule
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (hlocal : IsLocalHom theta.toRingHom)
    (hsurj : ResidueFieldMapSurjective theta hlocal) :
    Module (IsLocalRing.ResidueField R)
      (TransportedClosedPointCotangent R S theta hlocal hsurj) :=
  Module.compHom (ClosedPointCotangent S)
    (residueFieldRingEquiv theta hlocal hsurj).toRingHom

/-- **Actual covariant cotangent map induced by equation (6.4).**

It sends the class of `x ∈ 𝔪_R` to the class of `theta x ∈ 𝔪_S` and is
linear over `κ_R` after transporting target scalars along the derived
residue-field equivalence. -/
noncomputable def closedPointCotangentMap
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (hlocal : IsLocalHom theta.toRingHom)
    (hsurj : ResidueFieldMapSurjective theta hlocal) :
    ClosedPointCotangent R →ₗ[IsLocalRing.ResidueField R]
      TransportedClosedPointCotangent R S theta hlocal hsurj := by
  letI : IsLocalHom theta.toRingHom := hlocal
  letI : Algebra R S := theta.toRingHom.toAlgebra
  let hmax : IsLocalRing.maximalIdeal R ≤
      (IsLocalRing.maximalIdeal S).comap (algebraMap R S) :=
    fun x hx => map_nonunit theta.toRingHom x hx
  let fR := Ideal.mapCotangent (R := R) (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal S) (IsScalarTower.toAlgHom R R S) hmax
  refine
    { toFun := fR
      map_add' := fR.map_add
      map_smul' := ?_ }
  intro a x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal R).toCotangent_surjective x
  exact fR.map_smul a ((IsLocalRing.maximalIdeal R).toCotangent x)

/-- **Closed-point tangent space in Lemma `lem:tangent`.**

It is the linear dual of the genuine cotangent space `𝔪/𝔪²`. -/
abbrev ClosedPointTangent (R : Type uR) [CommRing R] [IsLocalRing R] :=
  Module.Dual (IsLocalRing.ResidueField R) (ClosedPointCotangent R)

/-- **Transported target tangent space in Lemma `lem:tangent`.**

This is the dual, over the source residue field, of the target cotangent space
whose scalars were transported along the derived residue-field equivalence. -/
abbrev TransportedClosedPointTangent
    {O : Type uO} (R : Type uR) (S : Type uS)
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (hlocal : IsLocalHom theta.toRingHom)
    (hsurj : ResidueFieldMapSurjective theta hlocal) :=
  Module.Dual (IsLocalRing.ResidueField R)
    (TransportedClosedPointCotangent R S theta hlocal hsurj)

/-- **Actual contravariant tangent map induced by equation (6.4).**

It is the dual of the covariant cotangent map, hence has direction from the
tangent space at the closed point of `Spec S` to that of `Spec R`. -/
noncomputable def closedPointTangentMap
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (hlocal : IsLocalHom theta.toRingHom)
    (hsurj : ResidueFieldMapSurjective theta hlocal) :
    TransportedClosedPointTangent R S theta hlocal hsurj →ₗ[IsLocalRing.ResidueField R]
      ClosedPointTangent R :=
  (closedPointCotangentMap theta hlocal hsurj).dualMap

/-- Application formula for the tangent map of equation (6.4): it acts by
precomposition with the actual cotangent map. -/
@[simp] theorem closedPointTangentMap_apply
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (hlocal : IsLocalHom theta.toRingHom)
    (hsurj : ResidueFieldMapSurjective theta hlocal)
    (v : TransportedClosedPointTangent R S theta hlocal hsurj)
    (x : ClosedPointCotangent R) :
    closedPointTangentMap theta hlocal hsurj v x =
      v (closedPointCotangentMap theta hlocal hsurj x) := by
  rfl

/-- Formula for the actual cotangent map of Lemma `lem:tangent` on a class
represented by an element of the source maximal ideal. -/
@[simp] theorem closedPointCotangentMap_toCotangent
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (hlocal : IsLocalHom theta.toRingHom)
    (hsurj : ResidueFieldMapSurjective theta hlocal)
    (x : IsLocalRing.maximalIdeal R) :
    closedPointCotangentMap theta hlocal hsurj
        ((IsLocalRing.maximalIdeal R).toCotangent x) =
      (IsLocalRing.maximalIdeal S).toCotangent
        ⟨theta x, by
          letI : IsLocalHom theta.toRingHom := hlocal
          exact map_nonunit theta.toRingHom x x.2⟩ := by
  rfl

end VasiuICM
