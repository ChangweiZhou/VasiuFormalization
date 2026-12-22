import RequestProject.Vasiu.OriginalDifferentialLocalization
import RequestProject.Vasiu.AffineH1Localizes
import RequestProject.Vasiu.AbelianSheafExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Affine H1 vanishing for the ORIGINAL differential sheaf, derived from its
checked actual principal localization. No frame or quasicoherence premise. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Projective ArithCoh.Curves
namespace VasiuICM
variable {K : Type u} [CommRing K] {X : Scheme.{u}}

private theorem originalDifferential_clearing_of_eq_basicOpen
    (f : X ⟶ Spec (.of K)) (V : X.Opens) (hV : IsAffineOpen V)
    (r : Γ(X,V)) (W : X.Opens) (hWV : W ≤ V) (hW : W = X.basicOpen r) :
    (∀ x : Γ(f.kaehler,W), ∃ (n : ℕ) (y : Γ(f.kaehler,V)),
      f.kaehler.presheaf.map (homOfLE hWV).op y =
        (X.presheaf.map (homOfLE hWV).op r) ^ n • x) ∧
    (∀ y : Γ(f.kaehler,V), f.kaehler.presheaf.map (homOfLE hWV).op y = 0 →
      ∃ n : ℕ, r ^ n • y = 0) := by
  subst W
  letI : Module Γ(X,V) Γ(f.kaehler,X.basicOpen r) :=
    Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
  letI : IsLocalizedModule (Submonoid.powers r)
      (originalModuleBasicRestriction f.kaehler r) :=
    originalDifferentialBasicRestriction_isLocalizedModule f V hV r
  constructor
  · intro x
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalizedModule.surj
      (Submonoid.powers r) (originalModuleBasicRestriction f.kaehler r) x
    refine ⟨n,y,?_⟩
    change X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n) • x =
      f.kaehler.presheaf.map (homOfLE (X.basicOpen_le r)).op y at hy
    simpa only [map_pow] using! hy.symm
  · intro y hy
    have hz : originalModuleBasicRestriction f.kaehler r y =
        originalModuleBasicRestriction f.kaehler r 0 := by
      simpa only [map_zero] using! hy
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers r) (f := originalModuleBasicRestriction f.kaehler r) hz
    exact ⟨n,by simpa using! hn⟩

theorem originalDifferential_localizesOn
    (f : X ⟶ Spec (.of K)) {U : X.Opens} (hU : IsAffineOpen U) :
    LocalizesOn f.kaehler U := by
  intro V hVU hV h
  obtain ⟨g,rfl⟩ := hV
  let V := X.basicOpen g
  let W := V ⊓ X.basicOpen h
  let r : Γ(X,V) := resO (X.basicOpen_le g) h
  have hW : W = X.basicOpen r := by
    dsimp only [W,r,resO,V]
    rw [Scheme.basicOpen_res]
  have hc := originalDifferential_clearing_of_eq_basicOpen f V (hU.basicOpen g)
    r W inf_le_left hW
  constructor
  · intro x
    obtain ⟨n,y,hy⟩ := hc.1 x
    refine ⟨n,y,?_⟩
    change f.kaehler.presheaf.map (homOfLE inf_le_left).op y =
      resO (inf_le_left.trans (X.basicOpen_le g)) h ^ n • x
    have hr : X.presheaf.map (homOfLE (show W ≤ V from inf_le_left)).op r =
        resO (inf_le_left.trans (X.basicOpen_le g)) h :=
      resO_resO (X.basicOpen_le g) inf_le_left h
    rw [← hr]
    exact hy
  · intro y hy
    exact hc.2 y hy

theorem originalDifferential_affineH1_subsingleton
    (f : X ⟶ Spec (.of K)) {U : X.Opens} (hU : IsAffineOpen U) :
    Subsingleton (((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler).H' 1 U) :=
  H1_subsingleton_of_localizesOn (L := f.kaehler) hU
    (originalDifferential_localizesOn f hU)
end VasiuICM
#print axioms VasiuICM.originalDifferential_localizesOn
#print axioms VasiuICM.originalDifferential_affineH1_subsingleton
