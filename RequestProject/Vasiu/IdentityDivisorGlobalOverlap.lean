import RequestProject.Vasiu.IdentityChartGlobalPrincipalParts
import RequestProject.Vasiu.IdentityDivisorOffIdentityFrame

/-! The normalized numerator of an original global positive-divisor section
agrees on the actual overlap with its canonical off-identity regular function.
No global function field, Weierstrass presentation, or reciprocity is assumed.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisor_global_section_overlap
    (n : ℕ) (U W : A.carrier.Opens)
    (hW : ∀ p ∈ W, p ∉ Set.range A.one.base)
    (t : Γ(A.carrier, U))
    (η : Γ(A.identityDivisorModule n, U)) (hη : Scheme.Modules.IsFrameOn η U)
    (hcan : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U
      (1 : Γ(A.carrier, U)) = t ^ n • η)
    (w : Γ(A.identityDivisorModule n, ⊤)) :
    let c := (Scheme.Modules.frameSelfEquiv η hη).symm
      ((A.identityDivisorModule n).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op w)
    let b := (Scheme.Modules.frameSelfEquiv
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W)))
      (A.identityDivisor_unit_section_frame_off_identity n W hW)).symm
      ((A.identityDivisorModule n).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op w)
    A.carrier.presheaf.map (homOfLE (show U ⊓ W ≤ U from inf_le_left)).op c =
      (A.carrier.presheaf.map (homOfLE (show U ⊓ W ≤ U from inf_le_left)).op t) ^ n *
        A.carrier.presheaf.map (homOfLE (show U ⊓ W ≤ W from inf_le_right)).op b := by
  let M := A.identityDivisorModule n
  let i := A.unitToIdentityDivisor n
  let c := (Scheme.Modules.frameSelfEquiv η hη).symm
    (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op w)
  let b := (Scheme.Modules.frameSelfEquiv
    (Scheme.Modules.Hom.app i W (1 : Γ(A.carrier, W)))
    (A.identityDivisor_unit_section_frame_off_identity n W hW)).symm
    (M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op w)
  have hc : c • η = M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op w :=
    (Scheme.Modules.frameSelfEquiv η hη).apply_symm_apply _
  have hb : b • Scheme.Modules.Hom.app i W (1 : Γ(A.carrier, W)) =
      M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op w :=
    (Scheme.Modules.frameSelfEquiv _ (A.identityDivisor_unit_section_frame_off_identity n W hW)).apply_symm_apply _
  have hn (T : A.carrier.Opens) (hT : U ⊓ W ≤ T) :
      M.presheaf.map (homOfLE hT).op
        (Scheme.Modules.Hom.app i T (1 : Γ(A.carrier, T))) =
      Scheme.Modules.Hom.app i (U ⊓ W) (1 : Γ(A.carrier, U ⊓ W)) := by
    have h := ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf i).naturality (homOfLE hT).op)
      (1 : Γ(A.carrier, T))
    change Scheme.Modules.Hom.app i (U ⊓ W)
      (A.carrier.presheaf.map (homOfLE hT).op (1 : Γ(A.carrier, T))) =
      M.presheaf.map (homOfLE hT).op
        (Scheme.Modules.Hom.app i T (1 : Γ(A.carrier, T))) at h
    rw [map_one] at h
    exact h.symm
  have hr (T : A.carrier.Opens) (hT : U ⊓ W ≤ T) :
      M.presheaf.map (homOfLE hT).op
        (M.presheaf.map (homOfLE (show T ≤ ⊤ from le_top)).op w) =
      M.presheaf.map (homOfLE (show U ⊓ W ≤ ⊤ from le_top)).op w := by
    rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
    rfl
  have hnorm : M.presheaf.map (homOfLE (show U ⊓ W ≤ W from inf_le_right)).op
      (Scheme.Modules.Hom.app i W (1 : Γ(A.carrier, W))) =
      (A.carrier.presheaf.map (homOfLE (show U ⊓ W ≤ U from inf_le_left)).op t) ^ n •
        M.presheaf.map (homOfLE (show U ⊓ W ≤ U from inf_le_left)).op η := by
    rw [hn W inf_le_right, ← hn U inf_le_left, hcan, M.map_smul, map_pow]
  apply (hη.bijective (show U ⊓ W ≤ U from inf_le_left) inf_le_left).injective
  change _ • M.presheaf.map (homOfLE (show U ⊓ W ≤ U from inf_le_left)).op η =
    (_ * _) • M.presheaf.map (homOfLE (show U ⊓ W ≤ U from inf_le_left)).op η
  rw [← M.map_smul, hc, hr U inf_le_left, mul_comm, mul_smul, ← hnorm,
    ← M.map_smul, hb, hr W inf_le_right]

/-- The original normalized producer supplies the frame and its canonical
normalization; no divisor frame is an assumption of this interface. -/
theorem identityDivisor_global_section_overlap_on_chart
    (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier, U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hIdeal : A.one.ker.ideal U = Ideal.span {t}) (n : ℕ) :
    ∃ η : Γ(A.identityDivisorModule n, U.1),
      ∃ hη : Scheme.Modules.IsFrameOn η U.1,
        Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1
          (1 : Γ(A.carrier, U.1)) = t ^ n • η ∧
        ∀ (W : A.carrier.Opens) (hW : ∀ p ∈ W, p ∉ Set.range A.one.base)
          (w : Γ(A.identityDivisorModule n, ⊤)),
    let c := (Scheme.Modules.frameSelfEquiv η hη).symm
      ((A.identityDivisorModule n).presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op w)
    let b := (Scheme.Modules.frameSelfEquiv
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W)))
      (A.identityDivisor_unit_section_frame_off_identity n W hW)).symm
      ((A.identityDivisorModule n).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op w)
    A.carrier.presheaf.map (homOfLE (show U.1 ⊓ W ≤ U.1 from inf_le_left)).op c =
      (A.carrier.presheaf.map (homOfLE (show U.1 ⊓ W ≤ U.1 from inf_le_left)).op t) ^ n *
        A.carrier.presheaf.map (homOfLE (show U.1 ⊓ W ≤ W from inf_le_right)).op b := by
  obtain ⟨η, hη, hcan, E, hE⟩ :=
    A.identity_principal_parts_normalized_pushforward_quotient_on_chart
      U V hUV hpre t ht hIdeal n
  refine ⟨η, hη, hcan, ?_⟩
  intro W hW w
  exact A.identityDivisor_global_section_overlap n U.1 W hW t η hη hcan w

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_global_section_overlap

#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_global_section_overlap_on_chart
