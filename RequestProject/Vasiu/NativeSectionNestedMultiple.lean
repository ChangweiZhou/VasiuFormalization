import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

/-! Actual nested multiplication on native sections, with no geometry assumptions. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R] (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem native_nsmul_nested_product {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (a b : ℕ) (P : SchemeHomOver t G.hom) :
    G.toAnthropicRelativeGroupLaw.nsmul t a (G.toAnthropicRelativeGroupLaw.nsmul t b P) =
      G.toAnthropicRelativeGroupLaw.nsmul t (a*b) P := by
  apply Subtype.ext
  rw [G.native_nsmul_val,G.native_nsmul_val,G.native_nsmul_val,
    Category.assoc,← G.mulByN_mul,Nat.mul_comm b a]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.native_nsmul_nested_product
