import RequestProject.Vasiu.GeometricallyConnectedBaseChange
import RequestProject.Vasiu.AbelianSchemeFieldConnected
import RequestProject.Vasiu.ProperReducedConnectedGlobalSections

/-! # Actual global functions on every field fibre of the original family

For an arbitrary original abelian scheme A/S and any field point Spec K → S,
the actual pullback fibre is reduced and connected. Its proper structure
morphism and the pullback of the original identity identify K with all its
global functions. The inverse is evaluation at that actual identity section.

This computes H0 on field fibres. It does not assert relative cohomology,
commutation of pushforward with base change, or positive-divisor ranks.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  {K : Type u} [Field K] (s : Spec (CommRingCat.of K) ⟶ S)

/-- The literal pullback of the original identity section to this field fibre. -/
def fieldFibreIdentity : Spec (CommRingCat.of K) ⟶ pullback A.hom s :=
  pullback.lift (s ≫ A.one) (𝟙 _) (by simp only [Category.assoc, A.one_hom,
    Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem fieldFibreIdentity_fst :
    A.fieldFibreIdentity s ≫ pullback.fst A.hom s = s ≫ A.one := by
  simp only [fieldFibreIdentity, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem fieldFibreIdentity_snd :
    A.fieldFibreIdentity s ≫ pullback.snd A.hom s = 𝟙 _ := by
  simp only [fieldFibreIdentity, pullback.lift_snd]

/-- Every actual field fibre is connected by the original geometric hypothesis. -/
theorem fieldFibre_connectedSpace :
    ConnectedSpace ((pullback A.hom s : Scheme.{u}) : Type u) :=
  (A.connected_fibres.pullback_snd s).connectedSpace_of_field

/-- Smoothness makes every actual field fibre reduced. -/
theorem fieldFibre_isReduced : AlgebraicGeometry.IsReduced (pullback A.hom s) :=
  smoothScheme_isReduced_of_integral_base (pullback.snd A.hom s)

/-- Every global function on the actual fibre equals the constant given by
its value at the pullback of the original identity. -/
theorem fieldFibre_globalSections_eq_identity_value
    (g : Γ(pullback A.hom s, ⊤)) :
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (pullback.snd A.hom s).appTop)
      (((A.fieldFibreIdentity s).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom) g) = g := by
  letI := A.fieldFibre_isReduced s
  letI := A.fieldFibre_connectedSpace s
  exact globalSections_eq_section_value (pullback.snd A.hom s)
    (A.fieldFibreIdentity s) (A.fieldFibreIdentity_snd s) g

/-- The literal structural scalar map onto global functions of the fibre is bijective. -/
theorem fieldFibre_globalSections_scalarMap_bijective :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (pullback.snd A.hom s).appTop) := by
  letI := A.fieldFibre_isReduced s
  letI := A.fieldFibre_connectedSpace s
  exact VasiuICM.globalSections_scalarMap_bijective (pullback.snd A.hom s)
    (A.fieldFibreIdentity s) (A.fieldFibreIdentity_snd s)

/-- The canonical field-to-global-functions equivalence for the actual fibre. -/
def fieldFibreGlobalSectionsRingEquiv : K ≃+* Γ(pullback A.hom s, ⊤) :=
  RingEquiv.ofBijective
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (pullback.snd A.hom s).appTop).hom
    (A.fieldFibre_globalSections_scalarMap_bijective s)

/-- The inverse of the actual fibre's scalar equivalence is evaluation at
the pullback of the original identity section. -/
theorem fieldFibreGlobalSectionsRingEquiv_symm_apply
    (g : Γ(pullback A.hom s, ⊤)) :
    (A.fieldFibreGlobalSectionsRingEquiv s).symm g =
      ((A.fieldFibreIdentity s).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom) g := by
  apply (A.fieldFibreGlobalSectionsRingEquiv s).injective
  rw [RingEquiv.apply_symm_apply]
  exact (A.fieldFibre_globalSections_eq_identity_value s g).symm

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.fieldFibreIdentity
#print axioms VasiuICM.AbelianSchemeCore.fieldFibre_connectedSpace
#print axioms VasiuICM.AbelianSchemeCore.fieldFibre_isReduced
#print axioms VasiuICM.AbelianSchemeCore.fieldFibre_globalSections_eq_identity_value
#print axioms VasiuICM.AbelianSchemeCore.fieldFibre_globalSections_scalarMap_bijective
#print axioms VasiuICM.AbelianSchemeCore.fieldFibreGlobalSectionsRingEquiv
#print axioms VasiuICM.AbelianSchemeCore.fieldFibreGlobalSectionsRingEquiv_symm_apply
