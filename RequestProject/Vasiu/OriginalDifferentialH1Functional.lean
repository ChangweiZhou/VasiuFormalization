import RequestProject.Vasiu.OriginalDifferentialMayerVietorisExact
import Mathlib.Algebra.Group.Subgroup.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Additive descent to the ORIGINAL native H'1 through actual Mayer--Vietoris
surjectivity and its literal first-minus-second kernel. No K-module structure
on H'1 and no Ext comparison injectivity is asserted. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite
open ArithCoh.SheafCoh
namespace VasiuICM
variable {K : Type u} [CommRing K] {X : Scheme.{u}}
local instance : HasExt.{u} (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt X.toTopCat

def H1CastAddEquiv
    (F : Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {U V : X.Opens} (h : U = V) : F.H' 1 U ≃+ F.H' 1 V := by
  subst V
  exact AddEquiv.refl _

theorem H1CastAddEquiv_apply
    (F : Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {U V : X.Opens} (h : U = V) (z : F.H' 1 U) :
    H1CastAddEquiv F h z = cast (congrArg (fun W => ↥(F.H' 1 W)) h) z := by
  subst V
  rfl

def originalDifferentialMayerVietorisAddHom (f : X ⟶ Spec (.of K))
    (U V : X.Opens) (hcover : U ⊔ V = ⊤) :
    Γ(f.kaehler,U ⊓ V) →+
      ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler).H' 1 ⊤ :=
  let F := (SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler
  (H1CastAddEquiv F hcover).toAddMonoidHom.comp
    (((_root_.Opens.mayerVietorisSquare U V).δ F 0 1 rfl).hom.comp
      (H0AddEquiv F (U ⊓ V)).symm.toAddMonoidHom)

theorem originalDifferentialMayerVietorisAddHom_apply (f : X ⟶ Spec (.of K))
    (U V : X.Opens) (hcover : U ⊔ V = ⊤) (c : Γ(f.kaehler,U ⊓ V)) :
    originalDifferentialMayerVietorisAddHom f U V hcover c =
      originalDifferentialMayerVietorisClass f U V hcover c := by
  change H1CastAddEquiv _ hcover
    ((_root_.Opens.mayerVietorisSquare U V).δ _ 0 1 rfl
      ((H0AddEquiv _ (U ⊓ V)).symm c)) = _
  rw [H1CastAddEquiv_apply]
  rfl

variable (f : X ⟶ Spec (.of K)) (U V : X.Opens) (hcover : U ⊔ V = ⊤)
  {A : Type v} [AddCommGroup A] (ρ : Γ(f.kaehler,U ⊓ V) →+ A)
  (hρU : ∀ a : Γ(f.kaehler,U), ρ (f.kaehler.presheaf.map (homOfLE inf_le_left).op a) = 0)
  (hρV : ∀ b : Γ(f.kaehler,V), ρ (f.kaehler.presheaf.map (homOfLE inf_le_right).op b) = 0)

include hρU hρV in
theorem originalDifferentialMayerVietoris_ker_le :
    (originalDifferentialMayerVietorisAddHom f U V hcover).ker ≤ ρ.ker := by
  intro c hc
  change ρ c = 0
  change originalDifferentialMayerVietorisAddHom f U V hcover c = 0 at hc
  rw [originalDifferentialMayerVietorisAddHom_apply] at hc
  obtain ⟨a,b,rfl⟩ :=
    (originalDifferentialMayerVietorisClass_eq_zero_iff f U V hcover c).mp hc
  rw [map_sub,hρU,hρV,sub_self]

def originalDifferentialH1Functional (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler).H' 1 ⊤ →+ A :=
  (originalDifferentialMayerVietorisAddHom f U V hcover).liftOfSurjective
    (by
      intro z
      obtain ⟨c,hc⟩ := originalDifferentialMayerVietorisClass_surjective f U V hcover hU hV z
      exact ⟨c,(originalDifferentialMayerVietorisAddHom_apply f U V hcover c).trans hc⟩)
    ⟨ρ,originalDifferentialMayerVietoris_ker_le f U V hcover ρ hρU hρV⟩

theorem originalDifferentialH1Functional_apply_class
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (c : Γ(f.kaehler,U ⊓ V)) :
    originalDifferentialH1Functional f U V hcover ρ hρU hρV hU hV
      (originalDifferentialMayerVietorisClass f U V hcover c) = ρ c := by
  rw [← originalDifferentialMayerVietorisAddHom_apply]
  simp only [originalDifferentialH1Functional,AddMonoidHom.liftOfSurjective,
    AddMonoidHom.liftOfRightInverse_comp_apply]

theorem originalDifferentialH1Functional_unique
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (η : ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler).H' 1 ⊤ →+ A)
    (hη : ∀ c : Γ(f.kaehler,U ⊓ V),
      η (originalDifferentialMayerVietorisClass f U V hcover c) = ρ c) :
    η = originalDifferentialH1Functional f U V hcover ρ hρU hρV hU hV := by
  ext z
  obtain ⟨c,rfl⟩ := originalDifferentialMayerVietorisClass_surjective f U V hcover hU hV z
  rw [hη,originalDifferentialH1Functional_apply_class]
end VasiuICM
#print axioms VasiuICM.originalDifferentialH1Functional
#print axioms VasiuICM.originalDifferentialH1Functional_apply_class
#print axioms VasiuICM.originalDifferentialH1Functional_unique
