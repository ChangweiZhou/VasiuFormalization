import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

/-! Literal nested [3]([N]P) equals [3*N]P for the existing native group. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R] (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem native_nsmul_three_nsmul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (N : ℕ) (P : SchemeHomOver t G.hom) :
    G.toAnthropicRelativeGroupLaw.nsmul t 3 (G.toAnthropicRelativeGroupLaw.nsmul t N P) =
      G.toAnthropicRelativeGroupLaw.nsmul t (3*N) P := by
  apply Subtype.ext
  rw [G.native_nsmul_val,G.native_nsmul_val,G.native_nsmul_val,
    Category.assoc,← G.mulByN_mul,Nat.mul_comm N 3]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.native_nsmul_three_nsmul
