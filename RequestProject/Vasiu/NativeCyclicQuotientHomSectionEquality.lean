import RequestProject.Vasiu.NativeCubicCyclicQuotientCommGroup

/-! Equality of the actual defining cyclic sections identifies the same
constructed native quotient map. Unit/fullness witnesses are proofs; no
geometric quotient-comparison premise is inserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic

theorem nativeCyclicQuotientHom_heq_of_sections_eq
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d : ℕ) [NeZero d] (hu hu' : IsUnit (d : R))
    (P Q P' Q' : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
    (hd : 2 ≤ d)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d (𝟙 _) P Q)
    (hb' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d (𝟙 _) P' Q')
    (hP : P=P') (hQ : Q=Q') :
    HEq (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom
      (nativeCyclicQuotientGroupHom W d hu' P' Q' hd hb').hom.hom := by
  cases hP
  cases hQ
  rfl
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientHom_heq_of_sections_eq
