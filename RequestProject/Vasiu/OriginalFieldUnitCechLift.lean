import RequestProject.Vasiu.OriginalPrincipalPartsCechWitness
import RequestProject.Vasiu.OriginalPositiveDivisorFieldCechH1

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Every actual field unit cocycle is the difference
of order-one divisor local sections. Their principal parts genuinely glue
to an original global principal part. This is the geometric input to boundary
generation, without assuming a rank-one basis or a relative H1 conclusion. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ActualCech ArithCoh.SheafCoh ArithCoh.Curves
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]

theorem field_unit_cech_cycle_divisor_lift
    {ι : Type u} (U : ι → A.carrier.Opens) (hcover : iSup U = ⊤)
    (z : C1 A.hom (SheafOfModules.unit A.carrier.ringCatSheaf) U)
    (hz : differentialOne A.hom (SheafOfModules.unit A.carrier.ringCatSheaf) U z = 0) :
    ∃ (b : C0 A.hom (A.identityDivisorModule 1) U)
      (p : Γ(A.identityPrincipalPartsModule 1,⊤)),
      (∀ i j, Scheme.Modules.Hom.app (A.unitToIdentityDivisor 1) (U i ⊓ U j)
        (z (i,j)) =
          (A.identityDivisorModule 1).presheaf.map (homOfLE inf_le_left).op (b i) -
          (A.identityDivisorModule 1).presheaf.map (homOfLE inf_le_right).op (b j)) ∧
      (∀ i, Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection 1) (U i) (b i) =
        (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op p) := by
  classical
  let O : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let L := A.identityDivisorModule 1
  let P := A.identityPrincipalPartsModule 1
  have hc := (differentialOne_eq_zero_iff A.hom O U z).mp hz
  let d : ∀ i j, Γ(L,U i ⊓ U j) := fun i j =>
    Scheme.Modules.Hom.app (A.unitToIdentityDivisor 1) (U i ⊓ U j) (z (i,j))
  have hd : ∀ i j k,
      sres (modAb L) (triple_le₁₂ U i j k) (d i j) +
        sres (modAb L) (triple_le₂₃ U i j k) (d j k) =
      sres (modAb L) (triple_le₁₃ U i j k) (d i k) := by
    intro i j k
    have h := congrArg
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor 1) (U i ⊓ U j ⊓ U k))
      (hc i j k)
    change Scheme.Modules.Hom.app (A.unitToIdentityDivisor 1) _
      ((Scheme.Modules.presheaf O).map (homOfLE (triple_le₁₂ U i j k)).op (z (i,j)) +
       (Scheme.Modules.presheaf O).map (homOfLE (triple_le₂₃ U i j k)).op (z (j,k))) =
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor 1) _
       ((Scheme.Modules.presheaf O).map (homOfLE (triple_le₁₃ U i j k)).op (z (i,k))) at h
    change L.presheaf.map (homOfLE (triple_le₁₂ U i j k)).op (d i j) +
      L.presheaf.map (homOfLE (triple_le₂₃ U i j k)).op (d j k) =
      L.presheaf.map (homOfLE (triple_le₁₃ U i j k)).op (d i k)
    dsimp only [O] at h
    simpa only [map_add,moduleHom_app_restrict,d,L] using! h
  obtain ⟨b',hb'⟩ := A.identityDivisorModule_field_cechH1Trivial 0 U hcover d hd
  let b : C0 A.hom L U := fun i => -(b' i)
  have hb i j : Scheme.Modules.Hom.app (A.unitToIdentityDivisor 1) (U i ⊓ U j)
      (z (i,j)) =
      L.presheaf.map (homOfLE inf_le_left).op (b i) -
        L.presheaf.map (homOfLE inf_le_right).op (b j) := by
    have h := hb' i j
    change d i j = L.presheaf.map (homOfLE inf_le_right).op (b' j) -
      L.presheaf.map (homOfLE inf_le_left).op (b' i) at h
    change d i j = L.presheaf.map (homOfLE inf_le_left).op (-(b' i)) -
      L.presheaf.map (homOfLE inf_le_right).op (-(b' j))
    rw [map_neg,map_neg,h]
    abel
  let v : C0 A.hom P U := fun i =>
    Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection 1) (U i) (b i)
  have hv : differential A.hom P U v = 0 := by
    funext ij
    have h := congrArg
      (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection 1) (U ij.1 ⊓ U ij.2))
      (hb ij.1 ij.2)
    have hzero := ConcreteCategory.congr_hom
      (congrArg (fun f : O ⟶ P => Scheme.Modules.Hom.app f (U ij.1 ⊓ U ij.2))
        (A.identityDivisorShortComplex 1).zero) (z ij)
    change Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection 1) _
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor 1) _ (z ij)) =
      (0 : Γ(P,U ij.1 ⊓ U ij.2)) at hzero
    rw [hzero,map_sub,moduleHom_app_restrict,moduleHom_app_restrict] at h
    exact h.symm
  let E := globalSectionsKernelEquiv A.hom P U hcover
  let p := E.symm ⟨v,hv⟩
  refine ⟨b,p,hb,?_⟩
  intro i
  have h := congrArg (fun t => t.val i) (E.apply_symm_apply ⟨v,hv⟩)
  exact h.symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.field_unit_cech_cycle_divisor_lift
