import RequestProject.Vasiu.IdentityPrincipalPartsDerivedObstruction
import RequestProject.Vasiu.AbelianCurveGlobalDifferentialSections
import RequestProject.Vasiu.ModuleSectionConnectingLinear

/-! # Original differential coefficients for the principal-parts boundary

The existing actual global differential frame induces a coefficient-linear
isomorphism on the original derived section groups. The transported principal-
parts boundary retains its literal original projection and global-lift kernel.
This supplies the omega_* delta input to the direct residue reduction; it does
NOT construct a proper trace or compare that trace with the local residue.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- Postcomposition with the literal sheaf isomorphism supplied by a global
differential frame. The coefficient sheaf, not the curve or cohomology model,
is changed. -/
def differentialDerivedSectionsEquivOfFrame
    (ω : Γ(A.hom.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤) (q : ℕ) :
    Scheme.Modules.moduleDerivedSections
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) q ≃+
    Scheme.Modules.moduleDerivedSections A.hom.kaehler q where
  toFun α := α.comp (Ext.mk₀ (Scheme.Modules.unitIsoOfGlobalFrame ω hω).hom) (add_zero q)
  invFun α := α.comp (Ext.mk₀ (Scheme.Modules.unitIsoOfGlobalFrame ω hω).inv) (add_zero q)
  left_inv α := by
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.hom_inv_id, Ext.comp_mk₀_id]
  right_inv α := by
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.inv_hom_id, Ext.comp_mk₀_id]
  map_add' α β := Ext.add_comp _ _ _ _

/-- The original boundary, with coefficients transported by the SAME actual
global differential frame. No trace or residue-annihilation premise occurs. -/
def identityPrincipalPartsDifferentialObstructionOfFrame
    (ω : Γ(A.hom.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤) (n : ℕ) :
    Γ(A.identityPrincipalPartsModule n, ⊤) →+
      Scheme.Modules.moduleDerivedSections A.hom.kaehler 1 :=
  (A.differentialDerivedSectionsEquivOfFrame ω hω 1).toAddMonoidHom.comp
    (A.identityPrincipalPartsDerivedObstruction n)

theorem identityPrincipalPartsDifferentialObstructionOfFrame_eq_zero_iff
    (ω : Γ(A.hom.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤)) :
    A.identityPrincipalPartsDifferentialObstructionOfFrame ω hω n z = 0 ↔
      ∃ w : Γ(A.identityDivisorModule n, ⊤),
        Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) ⊤ w = z := by
  change (A.differentialDerivedSectionsEquivOfFrame ω hω 1)
    (A.identityPrincipalPartsDerivedObstruction n z) = 0 ↔ _
  rw [AddEquiv.map_eq_zero_iff]
  exact A.identityPrincipalPartsDerivedObstruction_eq_zero_iff n z

/-- The same transport is linear for the actual global-function action on Ext. -/
def differentialDerivedSectionsLinearEquivOfFrame
    (ω : Γ(A.hom.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤) (q : ℕ) :
    Scheme.Modules.moduleDerivedSections
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) q ≃ₗ[Γ(A.carrier, ⊤)]
    Scheme.Modules.moduleDerivedSections A.hom.kaehler q where
  toAddEquiv := A.differentialDerivedSectionsEquivOfFrame ω hω q
  map_smul' r α := Ext.smul_comp α _ (add_zero q) r

omit [SmoothOfRelativeDimension 1 A.hom] in
/-- Original global functions act through the actual structural pullback,
so this records base-scalar compatibility without installing a second action. -/
theorem differentialDerivedSectionsLinearEquivOfFrame_base_smul
    (ω : Γ(A.hom.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤) (q : ℕ)
    (r : Γ(Spec (CommRingCat.of K), ⊤))
    (α : Scheme.Modules.moduleDerivedSections
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) q) :
    A.differentialDerivedSectionsLinearEquivOfFrame ω hω q (A.hom.appTop r • α) =
      A.hom.appTop r • A.differentialDerivedSectionsLinearEquivOfFrame ω hω q α :=
  map_smul _ _ _

/-- The original linear connecting map, transported to the actual differential sheaf. -/
def identityPrincipalPartsDifferentialLinearOfFrame
    (ω : Γ(A.hom.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤) (n : ℕ) :
    Γ(A.identityPrincipalPartsModule n, ⊤) →ₗ[Γ(A.carrier, ⊤)]
      Scheme.Modules.moduleDerivedSections A.hom.kaehler 1 :=
  (A.differentialDerivedSectionsLinearEquivOfFrame ω hω 1).toLinearMap.comp
    (Scheme.Modules.sectionConnectingLinear (A.identityDivisorShortComplex_shortExact n))

@[simp] theorem identityPrincipalPartsDifferentialLinearOfFrame_apply
    (ω : Γ(A.hom.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤)) :
    A.identityPrincipalPartsDifferentialLinearOfFrame ω hω n z =
      (A.identityPrincipalPartsDerivedObstruction n z).comp
        (Ext.mk₀ (Scheme.Modules.unitHomOfTopSection ω)) (add_zero 1) := rfl

/-- The producer is the already constructed original global differential frame,
not a supplied frame, a supplied trace, or a chosen replacement curve. -/
def differentialDerivedSectionsLinearEquiv (q : ℕ) :
    Scheme.Modules.moduleDerivedSections
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) q ≃ₗ[Γ(A.carrier, ⊤)]
    Scheme.Modules.moduleDerivedSections A.hom.kaehler q :=
  A.differentialDerivedSectionsLinearEquivOfFrame
    A.exists_global_differential_frame.choose A.exists_global_differential_frame.choose_spec q

def identityPrincipalPartsDifferentialLinear (n : ℕ) :
    Γ(A.identityPrincipalPartsModule n, ⊤) →ₗ[Γ(A.carrier, ⊤)]
      Scheme.Modules.moduleDerivedSections A.hom.kaehler 1 :=
  A.identityPrincipalPartsDifferentialLinearOfFrame
    A.exists_global_differential_frame.choose A.exists_global_differential_frame.choose_spec n

theorem identityPrincipalPartsDifferentialLinear_eq_zero_iff
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤)) :
    A.identityPrincipalPartsDifferentialLinear n z = 0 ↔
      ∃ w : Γ(A.identityDivisorModule n, ⊤),
        Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) ⊤ w = z :=
  A.identityPrincipalPartsDifferentialObstructionOfFrame_eq_zero_iff
    A.exists_global_differential_frame.choose A.exists_global_differential_frame.choose_spec n z

/-- The transported ORIGINAL boundary kills every projected original global section.
This is not a statement that its residue vanishes: the proper trace and its local
residue comparison are still missing. -/
theorem identityPrincipalPartsDifferentialLinear_projection
    (n : ℕ) (w : Γ(A.identityDivisorModule n, ⊤)) :
    A.identityPrincipalPartsDifferentialLinear n
      (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) ⊤ w) = 0 :=
  (A.identityPrincipalPartsDifferentialLinear_eq_zero_iff n _).2 ⟨w, rfl⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.differentialDerivedSectionsLinearEquiv
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsDifferentialLinearOfFrame_apply
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsDifferentialLinear_eq_zero_iff
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsDifferentialLinear_projection
