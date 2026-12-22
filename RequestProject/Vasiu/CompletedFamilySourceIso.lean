import RequestProject.Vasiu.CoefficientCompletedFamilyPowerRestriction

/-! Canonical base changes of an actual source isomorphism over the original
base, compatible with every literal quotient-to-completion restriction. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of R)) (q : Y ⟶ Spec (.of R))
  (e : X ≅ Y) (he : e.hom ≫ q = p)

def familySourceIsoBaseChange {T : Scheme.{u}} (g : T ⟶ Spec (.of R)) :
    pullback p g ≅ pullback q g :=
  asIso (pullback.map p g q g e.hom (𝟙 _) (𝟙 _)
    (by simpa using! he.symm) (by simp))

@[reassoc] theorem familySourceIsoBaseChange_hom_fst
    {T : Scheme.{u}} (g : T ⟶ Spec (.of R)) :
    (familySourceIsoBaseChange p q e he g).hom ≫ pullback.fst q g =
      pullback.fst p g ≫ e.hom := by
  simp [familySourceIsoBaseChange,pullback.map]

@[reassoc] theorem familySourceIsoBaseChange_hom_snd
    {T : Scheme.{u}} (g : T ⟶ Spec (.of R)) :
    (familySourceIsoBaseChange p q e he g).hom ≫ pullback.snd q g =
      pullback.snd p g := by
  simp [familySourceIsoBaseChange,pullback.map]

theorem completedFamilySourceIso_powerRestriction (a : Ideal R) (n : ℕ) :
    coefficientCompletedFamilyPowerRestriction a p n ≫
      (familySourceIsoBaseChange p q e he (coefficientCompletedBaseStructure a)).hom =
    (familySourceIsoBaseChange p q e he (idealPowerCoefficientStructure a n)).hom ≫
      coefficientCompletedFamilyPowerRestriction a q n := by
  apply pullback.hom_ext
  · simp only [Category.assoc,familySourceIsoBaseChange_hom_fst,
      coefficientCompletedFamilyPowerRestriction_fst,
      coefficientCompletedFamilyPowerRestriction_fst_assoc]
  · simp only [Category.assoc,familySourceIsoBaseChange_hom_snd,
      coefficientCompletedFamilyPowerRestriction_snd,
      familySourceIsoBaseChange_hom_snd_assoc]

/-- The actual section restrictions commute with the original source iso. -/
theorem completedFamilySourceIso_powerRestriction_sections
    (a : Ideal R) (n : ℕ)
    (s : Γ(coefficientCompletedFamily a q,⊤)) :
    (coefficientCompletedFamilyPowerRestriction a p n).appTop.hom
      ((familySourceIsoBaseChange p q e he
        (coefficientCompletedBaseStructure a)).hom.appTop.hom s) =
    (familySourceIsoBaseChange p q e he
      (idealPowerCoefficientStructure a n)).hom.appTop.hom
        ((coefficientCompletedFamilyPowerRestriction a q n).appTop.hom s) := by
  have h := congrArg (fun f => f.appTop)
    (completedFamilySourceIso_powerRestriction p q e he a n)
  try dsimp only at h
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at h
  exact ConcreteCategory.congr_hom h s
end VasiuICM
#print axioms VasiuICM.familySourceIsoBaseChange
#print axioms VasiuICM.completedFamilySourceIso_powerRestriction
#print axioms VasiuICM.completedFamilySourceIso_powerRestriction_sections
