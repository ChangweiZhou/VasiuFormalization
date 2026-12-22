import RequestProject.Vasiu.OriginalCoefficientAbelianModelCertificate

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME actual coefficient abelian core has a canonical original-carrier
comparison pointed at the original identity. The certificate's merely
existential unpointed iso is not reused without justification. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j k : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j) (h : k ⟶ j)
  (heq : O.CoefficientSixLawEquations h) (hc : O.AbelianModelCertificate h heq)

theorem coefficientAbelianSchemeCore_noetherian_relativeOne :
    IsNoetherianRing k.unop.1 ∧
      SmoothOfRelativeDimension 1 (O.coefficientAbelianSchemeCore h heq hc).hom :=
  ⟨hc.1.1.1,hc.1.1.2.1⟩

theorem coefficientAbelianSchemeCore_pointed_original_comparison :
    let A0 := O.coefficientAbelianSchemeCore h heq hc
    let q := (finiteCoefficientSpecCone D R).π.app k
    ∃ E : pullback A0.hom q ≅ A.carrier,
      E.inv ≫ pullback.snd _ _ = A.hom ∧
      (pullback.lift (q ≫ A0.one) (𝟙 _)
        (by simp [Category.assoc,A0.one_hom])) ≫ E.hom = A.one := by
  let A0 := O.coefficientAbelianSchemeCore h heq hc
  let q := (finiteCoefficientSpecCone D R).π.app k
  let H := finiteCoefficientBaseChangeProjection_isPullback p0 k
  let E : pullback A0.hom q ≅ A.carrier := H.isoPullback.symm ≪≫ e
  have hE : E.inv ≫ pullback.snd _ _ = A.hom := by
    change (e.inv ≫ H.isoPullback.hom) ≫ pullback.snd _ _ = A.hom
    rw [Category.assoc,H.isoPullback_hom_snd]
    exact he
  have hcert := hc.1.1
  rcases hcert with ⟨hN,hsm,hfp,hqc,hqs,hsep,hcarrier,hOne,hInv,hMul⟩
  have hfst : H.isoPullback.hom ≫ pullback.fst A0.hom q =
      finiteCoefficientBaseChangeProjection p0 k := H.isoPullback_hom_fst
  have hsnd : H.isoPullback.hom ≫ pullback.snd A0.hom q =
      pullback.snd p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) :=
    H.isoPullback_hom_snd
  have hpoint : (pullback.lift (q ≫ A0.one) (𝟙 _)
      (by simp [Category.assoc,A0.one_hom]) : Spec (.of R) ⟶ pullback A0.hom q) =
        A.one ≫ E.inv := by
    change (pullback.lift (q ≫ A0.one) (𝟙 _)
      (by simp [Category.assoc,A0.one_hom]) : Spec (.of R) ⟶ pullback A0.hom q) =
        A.one ≫ (e.inv ≫ H.isoPullback.hom)
    apply pullback.hom_ext
    · simp only [pullback.lift_fst,Category.assoc,hfst]
      exact hOne
    · simp only [pullback.lift_snd,Category.assoc,hsnd,he,A.one_hom]
  refine ⟨E,hE,?_⟩
  exact (congrArg (fun f => f ≫ E.hom) hpoint).trans (by
    simp only [Category.assoc,E.inv_hom_id,Category.comp_id])
end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.coefficientAbelianSchemeCore_noetherian_relativeOne
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.coefficientAbelianSchemeCore_pointed_original_comparison
