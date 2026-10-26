import RequestProject.Vasiu.AffineH1Localizes
import RequestProject.Vasiu.AbelianSheafExt
import Mathlib.RingTheory.Localization.Away.Basic

/-! Actual affine H1 of the original unit module, from native principal
localization. No quasicoherence/localization/vanishing premise. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Projective ArithCoh.Curves
namespace VasiuICM
variable {X : Scheme.{u}}

theorem unitModule_localizesOn {U : X.Opens} (hU : IsAffineOpen U) :
    LocalizesOn (SheafOfModules.unit X.ringCatSheaf : X.Modules) U := by
  intro V hVU hV h
  obtain ⟨g, rfl⟩ := hV
  let V := X.basicOpen g
  let W := V ⊓ X.basicOpen h
  let r : Γ(X, V) := resO (X.basicOpen_le g) h
  letI : Algebra Γ(X, V) Γ(X, W) :=
    (X.presheaf.map (homOfLE (inf_le_left : W ≤ V)).op).hom.toAlgebra
  letI : IsLocalization.Away r Γ(X, W) :=
    (hU.basicOpen g).isLocalization_of_eq_basicOpen r
      (homOfLE inf_le_left) (by
        dsimp [W, r, resO, V]
        rw [Scheme.basicOpen_res])
  have hr : algebraMap Γ(X, V) Γ(X, W) r =
      resO (inf_le_left.trans (X.basicOpen_le g) : W ≤ U) h := by
    exact resO_resO (X.basicOpen_le g) inf_le_left h
  constructor
  · intro x
    change Γ(X, W) at x
    obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj r (show Γ(X, W) from x)
    refine ⟨n, y, ?_⟩
    change algebraMap Γ(X, V) Γ(X, W) y =
      resO (inf_le_left.trans (X.basicOpen_le g) : W ≤ U) h ^ n * x
    rw [← hr]
    exact hy.symm.trans (mul_comm _ _)
  · intro y hy
    change Γ(X, V) at y
    have hy' : algebraMap Γ(X, V) Γ(X, W) (show Γ(X, V) from y) = 0 := hy
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers r) Γ(X, W) (show Γ(X, V) from y)).mp hy'
    obtain ⟨n, hn⟩ := s.property
    change r ^ n = (s : Γ(X, V)) at hn
    refine ⟨n, ?_⟩
    change r ^ n * y = 0
    rw [hn]
    exact hs

theorem unitModule_affineH1_subsingleton {U : X.Opens} (hU : IsAffineOpen U) :
    Subsingleton
      (((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj
        (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H' 1 U) :=
  H1_subsingleton_of_localizesOn
    (L := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) hU (unitModule_localizesOn hU)

end VasiuICM


#print axioms VasiuICM.unitModule_localizesOn
#print axioms VasiuICM.unitModule_affineH1_subsingleton
