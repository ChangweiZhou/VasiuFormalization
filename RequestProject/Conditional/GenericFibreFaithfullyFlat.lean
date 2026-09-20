import RequestProject.Conditional.CorrectedPreabelianTransferSourceData

/-!
# The generic fibre of a faithfully flat morphism is an epimorphism

Informal source reference: `Va3_src/Va3_2003.tex`, §3.2.3 1) — the generic
fibre `𝓜_L` of an integral model is the actual base change
`𝓜 ×_{Spec O} Spec L`.

`ICMGeometry.isPullback_genericFibreMap` already exhibits the generic fibre of
an `O`-morphism as its base change along the generic-fibre projection.  Here
that square is used to propagate flatness and surjectivity, hence — by
`AlgebraicGeometry.Flat.epi_of_flat_of_surjective` (Stacks 02VW) — the
property of being an actual epimorphism of schemes.

This is what makes the comparison of the abstract compact-level quotient with
the concrete adjoint object work on generic fibres: the generic fibre of a
pro-étale (in particular faithfully flat) quotient projection is still an
epimorphism, so a morphism out of the quotient is determined by its
composition with the projection.
-/

noncomputable section

namespace VasiuICM

namespace ICMGeometry

open AlgebraicGeometry CategoryTheory Limits

variable {O : Type} [CommRing O]

/-- The generic fibre of a flat `O`-morphism is flat, being its base change. -/
theorem flat_genericFibreMap {M N : Scheme.{0}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} (v : M ⟶ N) (hv : v ≫ fN = fM) (hflat : Flat v) :
    Flat (genericFibreMap v hv) :=
  MorphismProperty.of_isPullback (isPullback_genericFibreMap v hv).flip hflat

/-- The generic fibre of a surjective `O`-morphism is surjective, being its
base change. -/
theorem surjective_genericFibreMap {M N : Scheme.{0}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} (v : M ⟶ N) (hv : v ≫ fN = fM) (hsurj : Surjective v) :
    Surjective (genericFibreMap v hv) :=
  MorphismProperty.of_isPullback (isPullback_genericFibreMap v hv).flip hsurj

/-- **The generic fibre of a faithfully flat `O`-morphism is an epimorphism of
schemes** (`AlgebraicGeometry.Flat.epi_of_flat_of_surjective`, Stacks 02VW):
flatness and surjectivity are stable under the base change realizing the
generic fibre. -/
theorem epi_genericFibreMap {M N : Scheme.{0}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} (v : M ⟶ N) (hv : v ≫ fN = fM) (hflat : Flat v)
    (hsurj : Surjective v) : Epi (genericFibreMap v hv) := by
  haveI := flat_genericFibreMap v hv hflat
  haveI := surjective_genericFibreMap v hv hsurj
  exact Flat.epi_of_flat_of_surjective _

end ICMGeometry

end VasiuICM
