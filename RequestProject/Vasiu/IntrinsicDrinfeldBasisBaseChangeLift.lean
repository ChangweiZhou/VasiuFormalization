import RequestProject.Vasiu.IntrinsicDrinfeldBasisActualBaseChange

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R B : Type u} [CommRing R] [CommRing B]
  (G : CommGroupSchemeOver (Spec (.of R))) (g : Spec (.of B) ⟶ Spec (.of R))

def baseChangeLiftSection (P : SchemeHomOver g G.hom) :
    SchemeHomOver (𝟙 (Spec (.of B))) (G.baseChange g).hom :=
  ⟨graphOver G.hom P.1 P.2, graphOver_snd _ _ _⟩

@[simp] theorem baseChangeProjectSection_lift (P : SchemeHomOver g G.hom) :
    G.baseChangeProjectSection g (G.baseChangeLiftSection g P) = P := by
  apply Subtype.ext
  exact graphOver_fst G.hom P.1 P.2

theorem IsDrinfeldBasisOver.actualBaseChange [IsSeparated G.hom]
    (n : ℕ) (P Q : SchemeHomOver g G.hom)
    (hb : G.IsDrinfeldBasisOver n g P Q) :
    (G.baseChange g).IsDrinfeldBasisOver n (𝟙 _)
      (G.baseChangeLiftSection g P) (G.baseChangeLiftSection g Q) := by
  apply (G.isDrinfeldBasisOver_actualBaseChange_iff g n _ _).mpr
  simpa only [baseChangeProjectSection_lift] using! hb
end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.baseChangeProjectSection_lift
#print axioms VasiuICM.CommGroupSchemeOver.IsDrinfeldBasisOver.actualBaseChange
