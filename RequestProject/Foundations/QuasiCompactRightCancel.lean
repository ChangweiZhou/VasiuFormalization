import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Quasi-compactness descends along a surjection of sources

Informal source reference: `Va3_src/Va3_2003.tex`, Lemma 6.2.3, where the
finite-type clauses for the compact quotient `𝒞_p/𝒽₀` are read off from the
corresponding clauses for `𝒞_p`, the projection being surjective.

The elementary topological fact used there is not in pinned Mathlib and is
proved here in general: if `f : X ⟶ Y` is surjective on points and the
composite `f ≫ g : X ⟶ Z` is quasi-compact, then `g : Y ⟶ Z` is quasi-compact.
Indeed the preimage under `g` of a quasi-compact open of `Z` is the image under
`f` of the preimage under `f ≫ g`, hence quasi-compact as a continuous image of
a quasi-compact set.
-/

namespace VasiuICM

open AlgebraicGeometry CategoryTheory

/-- **Right cancellation of quasi-compactness along a surjection.**  If the
composite `f ≫ g` is quasi-compact and `f` is surjective on points, then `g` is
quasi-compact. -/
theorem quasiCompact_of_surjective_comp {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Function.Surjective f.base) (h : QuasiCompact (f ≫ g)) : QuasiCompact g := by
  refine ⟨fun U hU hU' => ?_⟩
  have hcomp := h.1 U hU hU'
  have himg : g.base ⁻¹' U = f.base '' ((f ≫ g).base ⁻¹' U) := by
    rw [Scheme.Hom.comp_base]
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨x, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [himg]
  exact hcomp.image (by fun_prop)

end VasiuICM
