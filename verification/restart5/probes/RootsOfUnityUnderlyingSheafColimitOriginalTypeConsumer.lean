import RequestProject.Reuse.RootsOfUnityUnderlyingSheafColimit
noncomputable section
universe uConsumer
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory VasiuICM
variable (R : Type uConsumer) [CommRing R]
example :
    (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))) ⥤ₗ
      Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1)) := by
  exact VasiuICM.rootsUnityNatSheafColimitLeftExact R

example (p : ℕ) [NeZero p] :
    ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1)) := by
  exact VasiuICM.rootsUnityPrimePowerUnderlyingDiagram R p

example (p : ℕ) [NeZero p] :
    Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1)) := by
  exact VasiuICM.rootsUnityPrimePowerUnderlyingColimit R p

example (p : ℕ) [NeZero p] :
    Cocone (rootsUnityPrimePowerUnderlyingDiagram R p) := by
  exact VasiuICM.rootsUnityPrimePowerUnderlyingCocone R p

example (p : ℕ) [NeZero p] :
    IsColimit (rootsUnityPrimePowerUnderlyingCocone R p) := by
  exact VasiuICM.rootsUnityPrimePowerUnderlyingIsColimit R p

example (p : ℕ) [NeZero p] (r : ℕ) :
    (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶ rootsUnityPrimePowerUnderlyingColimit R p := by
  exact VasiuICM.rootsUnityPrimePowerColimitι R p r

example (p : ℕ) [NeZero p] {r s : ℕ} (hrs : r ≤ s) :
    (rootsUnityLeftExactSheafification R).1.map
        (rootsUnityInclusionOver R (Nat.pow_dvd_pow p hrs)) ≫
      rootsUnityPrimePowerColimitι R p s = rootsUnityPrimePowerColimitι R p r := by
  exact VasiuICM.rootsUnityPrimePowerColimitι_transition R p hrs

example
    (A B : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))) :
    colimit (A ⊗ B) ≅ colimit A ⊗ colimit B := by
  exact VasiuICM.rootsUnityNatColimitProductIso R A B

example
    (A B : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))) (r : ℕ) :
    colimit.ι (A ⊗ B) r ≫ (rootsUnityNatColimitProductIso R A B).hom =
      colimit.ι A r ⊗ₘ colimit.ι B r := by
  exact VasiuICM.rootsUnityNatColimitProductIso_stage R A B r

example
    (A B : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))) (r : ℕ) :
    (colimit.ι A r ⊗ₘ colimit.ι B r) ≫ (rootsUnityNatColimitProductIso R A B).inv =
      colimit.ι (A ⊗ B) r := by
  exact VasiuICM.rootsUnityNatColimitProductIso_inv_stage R A B r

example :
    colimit (𝟙_ (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1)))) ≅
      𝟙_ (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))) := by
  exact VasiuICM.rootsUnityNatColimitUnitIso R

example (r : ℕ) :
    colimit.ι (𝟙_ (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1)))) r ≫
      (rootsUnityNatColimitUnitIso R).hom = 𝟙 _ := by
  exact VasiuICM.rootsUnityNatColimitUnitIso_stage R r

