import RequestProject.Vasiu.OriginalMarkedFamilyIsoclass

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Equality of whole original marked families gives an actual native group
isomorphism, preserving its literal carrier, structure and ordered markings. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
variable {R : Type} [CommRing R]
variable (M L : OriginalMarkedFamily R) (h : M=L)

def equalityCarrierIso : M.family.carrier ≅ L.family.carrier :=
  eqToIso (congrArg (fun X => X.family.carrier) h)

def equalityGroupIso : Grp.mk M.family.toCommGroupSchemeOver.overObj ≅
    Grp.mk L.family.toCommGroupSchemeOver.overObj :=
  eqToIso (congrArg (fun X : OriginalMarkedFamily R => Grp.mk X.family.toCommGroupSchemeOver.overObj) h)

theorem equalityGroupIso_hom_left :
    (equalityGroupIso M L h).hom.hom.hom.left = (equalityCarrierIso M L h).hom := by
  cases h
  rfl

theorem equalityCarrierIso_marked :
    AbelianSchemeCore.OriginalMarkedCarrierComparison M.family L.family
      M.first M.second L.first L.second (equalityCarrierIso M L h) := by
  cases h
  refine ⟨?_,?_,?_,?_⟩ <;> simp [equalityCarrierIso]

theorem equalityCarrierIso_section
    (U : SchemeHomOver (𝟙 (Spec (.of R))) M.family.hom)
    (V : SchemeHomOver (𝟙 (Spec (.of R))) L.family.hom) (hUV : HEq U V) :
    U.val ≫ (equalityCarrierIso M L h).hom = V.val := by
  cases h
  cases hUV
  simp [equalityCarrierIso]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.equalityGroupIso_hom_left
#print axioms VasiuICM.OriginalMarkedFamily.equalityCarrierIso_marked
#print axioms VasiuICM.OriginalMarkedFamily.equalityCarrierIso_section
