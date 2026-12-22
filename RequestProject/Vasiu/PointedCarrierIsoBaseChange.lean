import RequestProject.Vasiu.AbelianSchemeIteratedBaseChangeIso

/-! Actual carrier isomorphisms over the base remain pointed after arbitrary
base change. No compatibility with a newly selected group law is required. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S T : Scheme.{u}} (A B : AbelianSchemeCore S)
  (e : A.carrier ≅ B.carrier) (he : e.hom ≫ B.hom = A.hom)

def pointedCarrierIsoBaseChange (g : T ⟶ S) :
    (A.baseChange g).carrier ≅ (B.baseChange g).carrier :=
  asIso (pullback.map A.hom g B.hom g e.hom (𝟙 _) (𝟙 _)
    (by simpa using! he.symm) (by simp))

@[reassoc] theorem pointedCarrierIsoBaseChange_hom_fst (g : T ⟶ S) :
    (A.pointedCarrierIsoBaseChange B e he g).hom ≫ pullback.fst B.hom g =
      pullback.fst A.hom g ≫ e.hom := by
  simp [pointedCarrierIsoBaseChange,pullback.map]

@[reassoc] theorem pointedCarrierIsoBaseChange_hom_hom (g : T ⟶ S) :
    (A.pointedCarrierIsoBaseChange B e he g).hom ≫ (B.baseChange g).hom =
      (A.baseChange g).hom := by
  simp [pointedCarrierIsoBaseChange,pullback.map,baseChange_hom]

@[reassoc] theorem pointedCarrierIsoBaseChange_one_hom
    (hpoint : A.one ≫ e.hom = B.one) (g : T ⟶ S) :
    (A.baseChange g).one ≫ (A.pointedCarrierIsoBaseChange B e he g).hom =
      (B.baseChange g).one := by
  apply pullback.hom_ext
  · rw [Category.assoc,pointedCarrierIsoBaseChange_hom_fst,
      ← Category.assoc,A.baseChange_one_comp_fst,Category.assoc,hpoint,
      B.baseChange_one_comp_fst]
  · change (A.baseChange g).one ≫
      (A.pointedCarrierIsoBaseChange B e he g).hom ≫ (B.baseChange g).hom =
      (B.baseChange g).one ≫ (B.baseChange g).hom
    rw [pointedCarrierIsoBaseChange_hom_hom]
    exact (A.baseChange g).one_hom.trans (B.baseChange g).one_hom.symm

 theorem exists_pointed_baseChange_congr_iso {U : Scheme.{u}}
    (C : AbelianSchemeCore S) {g g' : U ⟶ S} (h : g = g') :
    ∃ E : (C.baseChange g).carrier ≅ (C.baseChange g').carrier,
      E.hom ≫ (C.baseChange g').hom = (C.baseChange g).hom ∧
      (C.baseChange g).one ≫ E.hom = (C.baseChange g').one := by
  subst g'
  exact ⟨Iso.refl _,by simp,by simp⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedCarrierIsoBaseChange
#print axioms VasiuICM.AbelianSchemeCore.pointedCarrierIsoBaseChange_one_hom
#print axioms VasiuICM.AbelianSchemeCore.exists_pointed_baseChange_congr_iso
