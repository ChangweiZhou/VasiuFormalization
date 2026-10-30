import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

/-! Arbitrary native section multiplication projects through the SAME
base-change fibre product. Only the native base-change group law is used. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R B : Type u} [CommRing R] [CommRing B]
  (G : CommGroupSchemeOver (Spec (.of R))) (t : Spec (.of B) ⟶ Spec (.of R))

theorem nativeBaseChangeSection_nsmul_projection
    (s : SchemeHomOver (𝟙 (Spec (.of B))) (G.baseChange t).hom) (r : ℕ) :
    ((G.baseChange t).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r s).val ≫ pullback.fst G.hom t =
      s.val ≫ pullback.fst G.hom t ≫ G.mulByN r := by
  rw [(G.baseChange t).native_nsmul_val, Category.assoc, G.mulByN_baseChange]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.nativeBaseChangeSection_nsmul_projection
