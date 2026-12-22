import RequestProject.Vasiu.OriginalOrderThreeGlobalProjOverBase

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Strengthened actual global chart readbacks retaining BOTH facts needed
for the same-coefficient cubic: D lies in the original Cartier chart U and
C is disjoint from the original identity image. -/
def HasOrderThreeSupportedGlobalProjReadback (U : A.carrier.Opens)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))) : Prop :=
    let M := A.identityDivisorModule 3
    let s := A.identityDivisorOrderThreeSections x y
    ∃ (D : A.carrier.affineOpens) (C : A.carrier.Opens),
      D.1 ≤ U ∧ A.one ⁻¹ᵁ D.1 = ⊤ ∧ D.1 ⊔ C = ⊤ ∧
      (∀ p ∈ C, p ∉ Set.range A.one.base) ∧
      ∃ (hD : IsFrameOn (M.presheaf.map (homOfLE le_top).op (s 2)) D.1)
        (hC : IsFrameOn (Hom.app (A.unitToIdentityDivisor 3) C
          (1 : Γ(A.carrier,C))) C),
      ∃ (h0 : M.presheaf.map (homOfLE le_top).op (s 0) =
        Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C))),
        D.1.ι ≫ φ = framedThreeSectionsLocalProj A.hom M s D.1 _ hD 2 rfl ∧
        C.ι ≫ φ = framedThreeSectionsLocalProj A.hom M s C _ hC 0 h0

theorem HasOrderThreeSupportedGlobalProjReadback.forget
    {U : A.carrier.Opens}
    {x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤)}
    {y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)}
    {φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))}
    (h : HasOrderThreeSupportedGlobalProjReadback A U x y φ) :
    HasOrderThreeGlobalProjReadback A x y φ := by
  obtain ⟨D,C,hDU,hpre,hcover,hoff,hD,hC,h0,hφD,hφC⟩ := h
  exact ⟨D,C,hpre,hcover,hD,hC,h0,hφD,hφC⟩

/-- Produce the supported readbacks directly from the original frame-cover
producer, rather than attempting to recover discarded support information. -/
theorem exists_identityDivisor_orderThree_supported_globalProj
    [IsAffine S] [SmoothOfRelativeDimension 1 A.hom]
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (ξ : Γ((A.one.ker ^ 3).toModules,U.1)) (hξ : IsFrameOn ξ U.1)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξ y = 1) :
    ∃ φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)),
      HasOrderThreeSupportedGlobalProjReadback A U.1 x y φ ∧
      φ ≫ threeProjectiveSpaceOverAffine S = A.hom := by
  let M := A.identityDivisorModule 3
  let s := A.identityDivisorOrderThreeSections x y
  obtain ⟨D,C,hDU,hDpre,hcover,hoff,hyD,hC⟩ :=
    A.exists_identityDivisor_two_section_frame_cover 3 U hpre ξ hξ y hy
  have hD : IsFrameOn (M.presheaf.map (homOfLE (show D.1 ≤ ⊤ from le_top)).op (s 2)) D.1 := by
    simpa only [s,identityDivisorOrderThreeSections,if_neg (by decide : (2 : Fin 3) ≠ 0),
      if_neg (by decide : (2 : Fin 3) ≠ 1)] using hyD
  have h0 : M.presheaf.map (homOfLE (show C ≤ ⊤ from le_top)).op (s 0) =
      Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C)) := by
    simpa only [s,identityDivisorOrderThreeSections,if_pos rfl] using!
      A.identityDivisor_unit_global_restrict 3 C
  let φD := framedThreeSectionsLocalProj A.hom M s D.1 _ hD 2 rfl
  let φC := framedThreeSectionsLocalProj A.hom M s C _ hC 0 h0
  have hover : A.carrier.homOfLE (show D.1 ⊓ C ≤ D.1 from inf_le_left) ≫ φD =
      A.carrier.homOfLE (show D.1 ⊓ C ≤ C from inf_le_right) ≫ φC :=
    framedThreeSectionsLocalProj_overlap A.hom M s D.1 C (D.1 ⊓ C)
      inf_le_left inf_le_right _ _ hD hC 2 0 rfl h0
  obtain ⟨φ,hφ,huniq⟩ := existsUnique_scheme_morphism_of_two_open_cover D.1 C hcover φD φC hover
  have hdata : HasOrderThreeSupportedGlobalProjReadback A U.1 x y φ :=
    ⟨D,C,hDU,hDpre,hcover,hoff,hD,hC,h0,hφ.1,hφ.2⟩
  exact ⟨φ,hdata,A.identityDivisor_orderThree_globalProj_over_base x y φ
    (HasOrderThreeSupportedGlobalProjReadback.forget A hdata)⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_orderThree_supported_globalProj
