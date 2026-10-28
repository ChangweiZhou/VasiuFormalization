import RequestProject.Vasiu.OpenImmersionPullbackTop
import RequestProject.Vasiu.BasicOpenPullbackScalars
import RequestProject.Vasiu.ActualCechH0Kernel

/-! Typed actual open-basechange sections.
The R action is the original structure-map action, not an invented transport.
No affine hypothesis is needed for this geometric/scalar bridge. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
variable {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (V : S.Opens)

/-- The original sections, retaining their original R-module structure. -/
abbrev openPullbackImageSections :=
  ActualCech.baseSections p M ((pullback.fst p V.ι) ''ᵁ ⊤)

/-- Literal map D → sections of O_X on the actual pullback image. -/
def openPullbackImageScalar :
    Γ(V,⊤) ⟶ Γ(X,(pullback.fst p V.ι) ''ᵁ ⊤) :=
  (V.ι.appIso ⊤).inv ≫ p.appLE _ _ (by
    rw [V.ι_image_top, openPullback_image_top])

/-- D acts on these actual original sections by the displayed ring map. -/
def openPullbackImageModule :
    Module Γ(V,⊤) (openPullbackImageSections p M V) :=
  Module.compHom Γ(M,(pullback.fst p V.ι) ''ᵁ ⊤)
    (openPullbackImageScalar p V).hom
attribute [local instance] openPullbackImageModule

/-- Restricting coefficients recovers the literal original R structure map. -/
theorem openPullbackImageScalar_comp :
    V.ι.appLE ⊤ ⊤ (by simp) ≫ openPullbackImageScalar p V =
      p.appLE ⊤ ((pullback.fst p V.ι) ''ᵁ ⊤) (by simp) := by
  dsimp only [openPullbackImageScalar]
  have he : V.ι.appLE ⊤ ⊤ (by simp) = V.ι.appTop := V.ι.appLE_eq_app
  have hj : V.ι.appTop ≫ (V.ι.appIso ⊤).inv =
      S.presheaf.map (homOfLE (show V.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op :=
    V.ι.app_appIso_inv ⊤
  rw [he, ← Category.assoc, hj, Scheme.Hom.map_appLE]

/-- The actual original R action and transported D action form a scalar tower. -/
theorem openPullbackImageScalarTower :
    letI : Algebra Γ(S,⊤) Γ(V,⊤) :=
      (V.ι.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    IsScalarTower Γ(S,⊤) Γ(V,⊤) (openPullbackImageSections p M V) := by
  letI : Algebra Γ(S,⊤) Γ(V,⊤) :=
    (V.ι.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_smul
  intro r s
  dsimp only [openPullbackImageSections, ActualCech.baseSections] at s ⊢
  change (openPullbackImageScalar p V).hom
      ((V.ι.appLE ⊤ ⊤ (by simp)).hom r) • (s : Γ(M,_)) =
    (p.appLE ⊤ ((pullback.fst p V.ι) ''ᵁ ⊤) (by simp)).hom r • (s : Γ(M,_))
  congr 1
  exact ConcreteCategory.congr_hom (openPullbackImageScalar_comp p V) r

/-- The native open pullback comparison is D-linear for the actual map above. -/
def openPullbackImageLinearEquiv :
    ActualCech.baseSections (pullback.snd p V.ι)
      ((Scheme.Modules.pullback (pullback.fst p V.ι)).obj M) ⊤ ≃ₗ[Γ(V,⊤)]
      openPullbackImageSections p M V :=
  { openImmersionPullbackTopEquiv (pullback.fst p V.ι) M with
    map_smul' := by
      intro d s
      dsimp only [ActualCech.baseSections] at s ⊢
      change openImmersionPullbackTopEquiv (pullback.fst p V.ι) M
        (((pullback.snd p V.ι).appLE ⊤ ⊤ (by simp)).hom d • s) =
        (openPullbackImageScalar p V).hom d •
          openImmersionPullbackTopEquiv (pullback.fst p V.ι) M s
      have he : (pullback.snd p V.ι).appLE ⊤ ⊤ (by simp) =
          (pullback.snd p V.ι).appTop := (pullback.snd p V.ι).appLE_eq_app
      rw [openImmersionPullbackTopEquiv_smul, he]
      congr 1
      exact openPullback_appIso_inv_scalar p V d }

/-- The canonical global pullback remains the literal original restriction. -/
theorem openPullbackImageLinearEquiv_pullbackLocalSection (s : Γ(M,⊤)) :
    openPullbackImageLinearEquiv p M V
      (pullbackLocalSection (pullback.fst p V.ι) s) =
      M.presheaf.map (homOfLE
        (show (pullback.fst p V.ι) ''ᵁ ⊤ ≤ ⊤ from le_top)).op s :=
  openImmersionPullbackTopEquiv_pullbackLocalSection (pullback.fst p V.ι) M s

end VasiuICM
#print axioms VasiuICM.openPullbackImageScalar_comp
#print axioms VasiuICM.openPullbackImageScalarTower
#print axioms VasiuICM.openPullbackImageLinearEquiv
#print axioms VasiuICM.openPullbackImageLinearEquiv_pullbackLocalSection
