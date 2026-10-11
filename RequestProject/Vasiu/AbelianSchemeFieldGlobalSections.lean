import RequestProject.Vasiu.AbelianSchemeFieldConnected
import RequestProject.Vasiu.ProperReducedConnectedGlobalSections

/-! # Constant global functions on the original abelian scheme over a field

The original smoothness and geometric connectedness give reducedness and
connectedness. Properness and the original identity section then identify
all actual global functions with ground-field constants. This is a field
statement; it does not supply relative cohomology or base change.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))

/-- Every global function on the original carrier equals its value at the
original identity section. -/
theorem globalSections_eq_identity_value (g : Γ(A.carrier, ⊤)) :
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ A.hom.appTop)
      ((A.one.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom) g) = g := by
  letI := A.carrier_isReduced_of_field
  letI := A.carrier_connectedSpace_of_field
  exact globalSections_eq_section_value A.hom A.one A.one_hom g

/-- The actual structural scalar map on global sections is bijective. -/
theorem globalSections_scalarMap_bijective :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ A.hom.appTop) := by
  letI := A.carrier_isReduced_of_field
  letI := A.carrier_connectedSpace_of_field
  exact VasiuICM.globalSections_scalarMap_bijective A.hom A.one A.one_hom

/-- The canonical ring equivalence from the ground field to actual global
sections of the original abelian scheme. -/
def globalSectionsRingEquiv : K ≃+* Γ(A.carrier, ⊤) :=
  RingEquiv.ofBijective
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ A.hom.appTop).hom
    A.globalSections_scalarMap_bijective

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.globalSections_eq_identity_value
#print axioms VasiuICM.AbelianSchemeCore.globalSections_scalarMap_bijective
#print axioms VasiuICM.AbelianSchemeCore.globalSectionsRingEquiv
