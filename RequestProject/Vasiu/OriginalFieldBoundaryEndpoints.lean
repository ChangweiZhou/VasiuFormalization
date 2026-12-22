import RequestProject.Vasiu.PrincipalPartsBoundaryZeroLift
import RequestProject.Vasiu.OriginalFieldCechBoundaryGeneration
import RequestProject.Vasiu.OriginalPositiveDivisorFieldDimension
import RequestProject.Vasiu.ActualCechPushforwardTop

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Genuine field endpoints for any nonzero ACTUAL
order-one global principal part: boundary-line injectivity and quotient-d1
injectivity. Source-generator nonvanishing after base change is NOT asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
open ActualCech
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]

theorem identityPrincipalParts_field_orderOne_derived_injective :
    Function.Injective (A.identityPrincipalPartsBaseDerivedLinear 1 ⊤) := by
  letI := (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  obtain ⟨b⟩ := A.identityPrincipalParts_field_global_basis 1
  letI := Module.Finite.of_basis b
  have hdim := (A.identityPrincipalPartsBaseDerivedLinear 1 ⊤).finrank_range_add_finrank_ker
  have himage := A.identityPrincipalParts_field_positive_image_finrank 0
  have hk : finrank Γ(Spec (.of K),⊤)
      (A.identityPrincipalPartsBaseDerivedLinear 1 ⊤).ker = 0 := by
    simpa only [himage,Module.finrank_eq_card_basis b,Fintype.card_fin,
      Nat.add_eq_left] using hdim
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)

theorem identityPrincipalParts_field_orderOne_span
    (z : baseSections A.hom (A.identityPrincipalPartsModule 1) ⊤) (hz : z ≠ 0) :
    ∀ p : baseSections A.hom (A.identityPrincipalPartsModule 1) ⊤,
      ∃ r : Γ(Spec (.of K),⊤), p = r • z := by
  letI := (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  obtain ⟨b⟩ := A.identityPrincipalParts_field_global_basis 1
  let b' := b.map (pushforwardTopSectionsEquiv A.hom (A.identityPrincipalPartsModule 1)).symm
  have hd : finrank Γ(Spec (.of K),⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule 1) ⊤) = 1 := by
    simp only [Module.finrank_eq_card_basis b',Fintype.card_fin]
  intro p
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp hd p
  exact ⟨r,hr.symm⟩

variable {ι : Type u} {U : ι → A.carrier.Opens}
    (hcover : iSup U = ⊤)
    {z : Γ(A.identityPrincipalPartsModule 1,⊤)}
    (w : A.PrincipalPartsCechWitness 1 ⊤ U (fun _ => le_top) z)

include hcover in
theorem PrincipalPartsCechWitness.field_orderOne_boundaryClass_ne_zero (hz : z ≠ 0) :
    PrincipalPartsCechWitness.boundaryClass A w ≠ 0 := by
  letI := (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  intro h
  have hd := (PrincipalPartsCechWitness.boundaryClass_eq_zero_iff_derived A hcover w).mp h
  have hd' : A.identityPrincipalPartsBaseDerivedLinear 1 ⊤ z = 0 := hd
  apply hz
  exact A.identityPrincipalParts_field_orderOne_derived_injective
    (hd'.trans (map_zero (A.identityPrincipalPartsBaseDerivedLinear 1 ⊤)).symm)

include hcover in
theorem PrincipalPartsCechWitness.field_orderOne_boundaryLine_injective (hz : z ≠ 0) :
    Function.Injective (PrincipalPartsCechWitness.boundaryLine A w) := by
  letI := (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  exact smul_left_injective Γ(Spec (.of K),⊤)
    (PrincipalPartsCechWitness.field_orderOne_boundaryClass_ne_zero A hcover w hz)

include hcover in
theorem PrincipalPartsCechWitness.field_orderOne_firstCokernel_kernel_le_line
    (hz : z ≠ 0) :
    LinearMap.ker (firstCokernelDifferential A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U) ≤
      LinearMap.range (PrincipalPartsCechWitness.boundaryLine A w) := by
  classical
  let O : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let δ := differential A.hom O U
  let α := PrincipalPartsCechWitness.boundaryLine A w
  intro q hq
  obtain ⟨c,rfl⟩ := (LinearMap.range δ).mkQ_surjective q
  change differentialOne A.hom O U c = 0 at hq
  obtain ⟨r,a,ha⟩ := A.field_unit_cech_cycle_boundary_generation U hcover z w
    (A.identityPrincipalParts_field_orderOne_span z hz) c hq
  refine ⟨r,?_⟩
  have hδ : (LinearMap.range δ).mkQ (δ a) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩
  rw [ha,map_add,map_smul,hδ,add_zero]
  rfl

include hcover in
theorem PrincipalPartsCechWitness.field_orderOne_boundaryQuotientDifferential_injective
    (hz : z ≠ 0) :
    Function.Injective (PrincipalPartsCechWitness.boundaryQuotientDifferential A w) := by
  apply LinearMap.ker_eq_bot.mp
  unfold PrincipalPartsCechWitness.boundaryQuotientDifferential
  apply Submodule.ker_liftQ_eq_bot
  exact PrincipalPartsCechWitness.field_orderOne_firstCokernel_kernel_le_line A hcover w hz

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_field_orderOne_derived_injective
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.field_orderOne_boundaryLine_injective
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.field_orderOne_boundaryQuotientDifferential_injective
