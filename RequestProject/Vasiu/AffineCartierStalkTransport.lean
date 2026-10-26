import RequestProject.Vasiu.AbelianIdentityCartierChart
import Mathlib.AlgebraicGeometry.Stalk

/-! Source-only candidate: transport a checked affine Cartier equation into
one and the same native scheme stalk, without a domain hypothesis. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace nonZeroDivisors

namespace VasiuICM

/-- A regular section of an affine open remains regular in its stalk.
Localization preserves regular elements even when the ambient ring has
zero divisors and the localization map is not injective. -/
theorem affine_germ_mem_nonZeroDivisors {X : Scheme.{u}}
    (W : X.affineOpens) (x : X) (hx : x ∈ W.1)
    {t : Γ(X, W.1)} (ht : t ∈ nonZeroDivisors Γ(X, W.1)) :
    (X.presheaf.germ W.1 x hx).hom t ∈ nonZeroDivisors (X.presheaf.stalk x) := by
  letI : Algebra Γ(X, W.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ W.1 x hx).hom.toAlgebra
  haveI := W.2.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.nonZeroDivisors_le_comap
    (M := (W.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
    (S := X.presheaf.stalk x) ht

/-- The affine equation on any neighbourhood gives the equation for the
image of the global ideal in the native stalk. No choice of an unrelated
local ring, comparison map, or independently supplied local generator occurs. -/
theorem affine_cartier_top_ideal_stalk {X : Scheme.{u}} [IsAffine X]
    (I : X.IdealSheafData) (W : X.affineOpens) (x : X) (hx : x ∈ W.1)
    {t : Γ(X, W.1)} (ht : t ∈ nonZeroDivisors Γ(X, W.1))
    (hI : I.ideal W = Ideal.span {t}) :
    ∃ τ ∈ nonZeroDivisors (X.presheaf.stalk x),
      (I.ideal ⟨⊤, isAffineOpen_top X⟩).map
        (X.presheaf.germ ⊤ x (by trivial)).hom = Ideal.span {τ} := by
  refine ⟨(X.presheaf.germ W.1 x hx).hom t,
    affine_germ_mem_nonZeroDivisors W x hx ht, ?_⟩
  have heq := I.map_ideal (U := W) (V := ⟨⊤, isAffineOpen_top X⟩)
    (by change W.1 ≤ ⊤; exact le_top)
  apply_fun Ideal.map (X.presheaf.germ W.1 x hx).hom at heq
  simp only [Ideal.map_map, ← CommRingCat.hom_comp, TopCat.Presheaf.germ_res'] at heq
  rw [heq, hI, Ideal.map_span, Set.image_singleton]

end VasiuICM

#print axioms VasiuICM.affine_germ_mem_nonZeroDivisors
#print axioms VasiuICM.affine_cartier_top_ideal_stalk
