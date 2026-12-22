import RequestProject.Vasiu.OriginalDivisorEvaluationEpi
import RequestProject.Vasiu.FramedThreeSectionsLocalProj

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The actual three order-three sections, with no replacement of x or y. -/
def identityDivisorOrderThreeSections
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)) :
    Fin 3 → Γ(A.identityDivisorModule 3,⊤) := fun i =>
  if i = 0 then Hom.app (A.unitToIdentityDivisor 3) ⊤ (1 : Γ(A.carrier,⊤))
  else if i = 1 then A.identityDivisorBaseOrderMap (show 2 ≤ 3 by decide) x else y

theorem identityDivisor_unit_global_restrict (n : ℕ) (W : A.carrier.Opens) :
    (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op
      (Hom.app (A.unitToIdentityDivisor n) ⊤ (1 : Γ(A.carrier,⊤))) =
    Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)) := by
  have hh := ConcreteCategory.congr_hom
    ((Hom.mapPresheaf (A.unitToIdentityDivisor n)).naturality
      (homOfLE (show W ≤ ⊤ from le_top)).op) (1 : Γ(A.carrier,⊤))
  change Hom.app (A.unitToIdentityDivisor n) W
      (A.carrier.presheaf.map (homOfLE le_top).op (1 : Γ(A.carrier,⊤))) = _ at hh
  simpa only [map_one] using! hh.symm

/-- Two genuine projective chart maps from the same three sections. Their
coordinate normalizations and full coordinate-open readbacks are retained.
No overlap equality, morphism over S, or embedding is asserted here. -/
theorem exists_identityDivisor_orderThree_two_chart_localProj
    [IsAffine S] [SmoothOfRelativeDimension 1 A.hom]
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (ξ : Γ((A.one.ker ^ 3).toModules,U.1)) (hξ : IsFrameOn ξ U.1)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hy : IdentityChart.augmentationRingHom A.one U ⟨⊤,isAffineOpen_top S⟩ hpre
      (A.identityDivisorFrameCoefficient 3 U.1 ξ
        ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op
          (y : Γ(A.identityDivisorModule 3,⊤)))) = 1) :
    let M := A.identityDivisorModule 3
    let s := A.identityDivisorOrderThreeSections x y
    ∃ (D : A.carrier.affineOpens) (C : A.carrier.Opens),
      D.1 ≤ U.1 ∧ A.one ⁻¹ᵁ D.1 = ⊤ ∧ D.1 ⊔ C = ⊤ ∧
      ∃ (hD : IsFrameOn (M.presheaf.map (homOfLE le_top).op (s 2)) D.1)
        (hC : IsFrameOn (Hom.app (A.unitToIdentityDivisor 3) C
          (1 : Γ(A.carrier,C))) C),
      ∃ (h0 : M.presheaf.map (homOfLE le_top).op (s 0) =
        Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C))),
      ∃ (φ : D.1.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
        (ψ : C.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))),
        φ = framedThreeSectionsLocalProj A.hom M s D.1 _ hD 2 rfl ∧
        ψ = framedThreeSectionsLocalProj A.hom M s C _ hC 0 h0 ∧
        (∀ i : Fin 3, φ ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) (MvPolynomial.X i) =
          D.1.toScheme.basicOpen (framedThreeSectionCoordinates M s D.1
            (M.presheaf.map (homOfLE le_top).op (s 2)) hD i)) ∧
        (∀ i : Fin 3, ψ ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) (MvPolynomial.X i) =
          C.toScheme.basicOpen (framedThreeSectionCoordinates M s C
            (Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C))) hC i)) ∧
        framedThreeSectionCoordinates M s D.1
          (M.presheaf.map (homOfLE le_top).op (s 2)) hD 2 = 1 ∧
        framedThreeSectionCoordinates M s C
          (Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C))) hC 0 = 1 := by
  classical
  dsimp only
  let M := A.identityDivisorModule 3
  let s := A.identityDivisorOrderThreeSections x y
  obtain ⟨D,C,hDU,hDpre,hcover,hCoff,hyD,huC⟩ :=
    A.exists_identityDivisor_two_section_frame_cover 3 U hpre ξ hξ y hy
  have hD : IsFrameOn (M.presheaf.map (homOfLE (show D.1 ≤ ⊤ from le_top)).op (s 2)) D.1 := by
    simpa only [s,identityDivisorOrderThreeSections,if_neg (by decide : (2 : Fin 3) ≠ 0),
      if_neg (by decide : (2 : Fin 3) ≠ 1)] using hyD
  have h0 : M.presheaf.map (homOfLE (show C ≤ ⊤ from le_top)).op (s 0) =
      Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C)) := by
    simpa only [s,identityDivisorOrderThreeSections,if_pos rfl] using!
      A.identityDivisor_unit_global_restrict 3 C
  refine ⟨D,C,hDU,hDpre,hcover,hD,huC,h0,
    framedThreeSectionsLocalProj A.hom M s D.1 _ hD 2 rfl,
    framedThreeSectionsLocalProj A.hom M s C _ huC 0 h0,rfl,rfl,?_,?_,?_,?_⟩
  · intro i
    exact framedThreeSectionsLocalProj_preimage_basicOpen A.hom M s D.1 _ hD 2 rfl i
  · intro i
    exact framedThreeSectionsLocalProj_preimage_basicOpen A.hom M s C _ huC 0 h0 i
  · exact framedThreeSectionCoordinates_normalized M s D.1 _ hD 2 rfl
  · exact framedThreeSectionCoordinates_normalized M s C _ huC 0 h0

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_orderThree_two_chart_localProj
