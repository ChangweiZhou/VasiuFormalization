import RequestProject.Vasiu.GeometricallyConnectedBaseChange

/-! # Actual base change of the original abelian-scheme package

The existing commutative-group-scheme base change carries the actual
pullback. Smoothness and properness survive base change, and the proved
geometric-connectedness lemma supplies the remaining original hypothesis.
No cohomology or global-section condition is introduced.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S T : Scheme.{u}} (A : AbelianSchemeCore S) (g : T ⟶ S)

/-- Base change of the original abelian scheme using the established
commutative-group-scheme pullback construction. -/
def baseChange : AbelianSchemeCore T where
  toCommGroupSchemeOver := A.toCommGroupSchemeOver.baseChange g
  smooth_hom := by
    change Smooth (pullback.snd A.hom g)
    infer_instance
  isProper_hom := by
    change IsProper (pullback.snd A.hom g)
    infer_instance
  connected_fibres := A.connected_fibres.pullback_snd g

@[simp]
theorem baseChange_carrier : (A.baseChange g).carrier = pullback A.hom g := rfl

@[simp]
theorem baseChange_hom : (A.baseChange g).hom = pullback.snd A.hom g := rfl

@[reassoc (attr := simp)]
theorem baseChange_one_comp_fst :
    (A.baseChange g).one ≫ pullback.fst A.hom g = g ≫ A.one :=
  A.toCommGroupSchemeOver.baseChange_one_comp_fst g

@[reassoc (attr := simp)]
theorem baseChange_one_comp_snd :
    (A.baseChange g).one ≫ pullback.snd A.hom g = 𝟙 T :=
  (A.baseChange g).one_hom

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.baseChange
#print axioms VasiuICM.AbelianSchemeCore.baseChange_one_comp_fst
#print axioms VasiuICM.AbelianSchemeCore.baseChange_one_comp_snd
