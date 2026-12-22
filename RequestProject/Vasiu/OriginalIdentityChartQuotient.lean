import RequestProject.Vasiu.IdentityChartAugmentation
import RequestProject.Vasiu.AbelianSchemeBaseChange
import Mathlib.RingTheory.Ideal.Quotient.Operations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)

/-- The actual original identity ideal on any affine chart containing the
ENTIRE identity has quotient the actual base section ring. No target cubic
quotient calculation or reducedness hypothesis is used. -/
theorem exists_identityChart_quotient_equiv
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤) :
    ∃ E : (Γ(A.carrier,U.1) ⧸ A.one.ker.ideal U) ≃+* Γ(S,⊤),
      ∀ a : Γ(A.carrier,U.1), E (Ideal.Quotient.mk _ a) =
        IdentityChart.augmentationRingHom A.one U ⟨⊤,isAffineOpen_top S⟩ hpre a := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  let ε := IdentityChart.augmentationRingHom A.one U ⟨⊤,isAffineOpen_top S⟩ hpre
  have hs : Function.Surjective ε := by
    intro b
    exact ⟨IdentityChart.structureMap A.hom U ⟨⊤,isAffineOpen_top S⟩ (by simp) b,
      IdentityChart.augmentationRingHom_structureMap A.hom A.one
        A.toCommGroupSchemeOver.one_hom U ⟨⊤,isAffineOpen_top S⟩ (by simp) hpre b⟩
  have hk : RingHom.ker ε = A.one.ker.ideal U :=
    IdentityChart.augmentationRingHom_ker A.one U ⟨⊤,isAffineOpen_top S⟩ hpre
  rw [← hk]
  exact ⟨ε.quotientKerEquivOfSurjective hs,fun a =>
    RingHom.quotientKerEquivOfSurjective_apply_mk hs a⟩

/-- Literal structural coefficients already surject onto the quotient by the
SOURCE identity ideal. This is the precise input needed for finite-module
Nakayama near the identity, without assuming a target quotient is the base. -/
theorem identityChart_structural_quotient_surjective
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤) :
    Function.Surjective ((Ideal.Quotient.mk (A.one.ker.ideal U)).comp
      (A.hom.appLE ⊤ U.1 (by simp)).hom) := by
  obtain ⟨E,hE⟩ := A.exists_identityChart_quotient_equiv U hpre
  intro z
  refine ⟨E z,?_⟩
  apply E.injective
  change E (Ideal.Quotient.mk _ ((A.hom.appLE ⊤ U.1 (by simp)).hom (E z))) = E z
  rw [hE]
  exact IdentityChart.augmentationRingHom_structureMap A.hom A.one
    A.toCommGroupSchemeOver.one_hom U ⟨⊤,isAffineOpen_top S⟩ (by simp) hpre (E z)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityChart_quotient_equiv
#print axioms VasiuICM.AbelianSchemeCore.identityChart_structural_quotient_surjective
