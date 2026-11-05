import RequestProject.Reuse.RootsOfUnityPrimePowerSheafDiagram
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry VasiuICM
open scoped CategoryTheory.MonObj
variable (R : Type uConsumer) [CommRing R]
example (a : ℕ) [NeZero a] :
    rootsUnityInclusionOver R (dvd_refl a) = 𝟙 (rootsUnityCommGroupScheme R a).overObj := by
  exact VasiuICM.rootsUnityInclusionOver_refl R a

example {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (hab : a ∣ b) (hbc : b ∣ c) :
    rootsUnityInclusionOver R hab ≫ rootsUnityInclusionOver R hbc =
      rootsUnityInclusionOver R (hab.trans hbc) := by
  exact VasiuICM.rootsUnityInclusionOver_trans R hab hbc

example {a b : ℕ} [NeZero a] [NeZero b] (hab : a ∣ b) :
    rootsUnityOriginalCommGrp R a ⟶ rootsUnityOriginalCommGrp R b := by
  exact VasiuICM.rootsUnityOriginalGroupInclusion R hab

example (p : ℕ) [NeZero p] :
    ℕ ⥤ CommGrp (Over (Spec (CommRingCat.of R))) := by
  exact VasiuICM.rootsUnityOriginalPrimePowerDiagram R p

example (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map ((rootsUnityOriginalPrimePowerDiagram R p).map (homOfLE r.le_succ)) =
      rootsUnityPrimePowerTower_transitionOver R p r := by
  exact VasiuICM.rootsUnityOriginalPrimePowerDiagram_transition R p r

example : ℕ ⥤ ℕ := by
  exact VasiuICM.rootsUnityNatSuccessor

example (p : ℕ) [NeZero p] {r s : ℕ} (hrs : r ≤ s) :
    rootsUnityInclusionOver R (Nat.pow_dvd_pow p (Nat.succ_le_succ hrs)) ≫
        rootsUnityPrimePowerDown R p s =
      rootsUnityPrimePowerDown R p r ≫ rootsUnityInclusionOver R (Nat.pow_dvd_pow p hrs) := by
  exact VasiuICM.rootsUnityPrimePowerDown_naturality R p hrs

example (p : ℕ) [NeZero p] :
    rootsUnityNatSuccessor ⋙ rootsUnityOriginalPrimePowerDiagram R p ⟶
      rootsUnityOriginalPrimePowerDiagram R p := by
  exact VasiuICM.rootsUnityOriginalPrimePowerDown R p

example (p : ℕ) [NeZero p] :
    ℕ ⥤ CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))) := by
  exact VasiuICM.rootsUnityPrimePowerSheafDiagram R p

example (p : ℕ) [NeZero p] (r : ℕ) :
    (rootsUnityPrimePowerSheafDiagram R p).obj r = rootsUnityCommGroupSheaf R (p ^ r) := by
  exact VasiuICM.rootsUnityPrimePowerSheafDiagram_obj R p r

example (p : ℕ) [NeZero p] {r s : ℕ} (hrs : r ≤ s) :
    (CommGrp.forget _).map ((rootsUnityPrimePowerSheafDiagram R p).map (homOfLE hrs)) =
      (rootsUnityLeftExactSheafification R).1.map
        (rootsUnityInclusionOver R (Nat.pow_dvd_pow p hrs)) := by
  exact VasiuICM.rootsUnityPrimePowerSheafDiagram_map R p hrs

example (p : ℕ) [NeZero p] :
    rootsUnityNatSuccessor ⋙ rootsUnityPrimePowerSheafDiagram R p ⟶
      rootsUnityPrimePowerSheafDiagram R p := by
  exact VasiuICM.rootsUnityPrimePowerSheafDown R p

example (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map ((rootsUnityPrimePowerSheafDown R p).app r) =
      (rootsUnityLeftExactSheafification R).1.map (rootsUnityPrimePowerDown R p r) := by
  exact VasiuICM.rootsUnityPrimePowerSheafDown_app R p r

