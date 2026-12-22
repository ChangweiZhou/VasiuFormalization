import RequestProject.Vasiu.OriginalOffIdentityCubicVanishing

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Restrict a native pushforward section and take its coordinate in the
actual effective-unit frame. The coefficient ring remains Γ(carrier,W). -/
def identityDivisorOffIdentityCoordinate (n : ℕ) (W : A.carrier.Opens)
    (hW : ∀ p ∈ W, p ∉ Set.range A.one.base)
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) : Γ(A.carrier,W) :=
  (frameSelfEquiv (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)))
    (A.identityDivisor_unit_section_frame_off_identity n W hW)).symm
    ((A.identityDivisorModule n).presheaf.map (homOfLE le_top).op s)

variable (n : ℕ) (W : A.carrier.Opens)
  (hW : ∀ p ∈ W, p ∉ Set.range A.one.base)

@[simp] theorem identityDivisorOffIdentityCoordinate_add
    (s z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
    A.identityDivisorOffIdentityCoordinate n W hW (s+z) =
      A.identityDivisorOffIdentityCoordinate n W hW s +
      A.identityDivisorOffIdentityCoordinate n W hW z := by
  simp only [identityDivisorOffIdentityCoordinate,map_add]

@[simp] theorem identityDivisorOffIdentityCoordinate_sub
    (s z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
    A.identityDivisorOffIdentityCoordinate n W hW (s-z) =
      A.identityDivisorOffIdentityCoordinate n W hW s -
      A.identityDivisorOffIdentityCoordinate n W hW z := by
  simp only [identityDivisorOffIdentityCoordinate,map_sub]

/-- Literal native structural coefficient transport, not a changed scalar action. -/
theorem identityDivisorOffIdentityCoordinate_smul (a : Γ(S,⊤))
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
    A.identityDivisorOffIdentityCoordinate n W hW (a • s) =
      (A.hom.appLE ⊤ W (by simp)).hom a *
        A.identityDivisorOffIdentityCoordinate n W hW s := by
  have hr : (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op (a • s) =
      (A.hom.appLE ⊤ W (by simp)).hom a •
        (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op s :=
    (A.identityDivisorModule n).map_smul
      (homOfLE (show W ≤ ⊤ from le_top)) (A.hom.appTop.hom a) s
  unfold identityDivisorOffIdentityCoordinate
  rw [hr,_root_.map_smul,smul_eq_mul]

@[simp] theorem identityDivisorOffIdentityCoordinate_constants_one :
    A.identityDivisorOffIdentityCoordinate n W hW
      (A.identityDivisorBaseConstants n ⊤ 1) = 1 := by
  have hr : (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op
      (A.identityDivisorBaseConstants n ⊤ 1) =
      Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)) := by
    change (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op
      (Hom.app (A.unitToIdentityDivisor n) ⊤ (A.hom.appTop 1)) = _
    rw [map_one]
    have hn := ConcreteCategory.congr_hom
      ((Hom.mapPresheaf (A.unitToIdentityDivisor n)).naturality
        (homOfLE (show W ≤ ⊤ from le_top)).op) (1 : Γ(A.carrier,⊤))
    change Hom.app (A.unitToIdentityDivisor n) W
      (A.carrier.presheaf.map (homOfLE le_top).op (1 : Γ(A.carrier,⊤))) = _ at hn
    simpa only [map_one] using! hn.symm
  unfold identityDivisorOffIdentityCoordinate
  rw [hr]
  apply (frameSelfEquiv _ _).injective
  rw [LinearEquiv.apply_symm_apply]
  change Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)) =
    (1 : Γ(A.carrier,W)) • Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))
  exact (one_smul _ _).symm

@[simp] theorem identityDivisorOffIdentityCoordinate_constants (a : Γ(S,⊤)) :
    A.identityDivisorOffIdentityCoordinate n W hW
      (A.identityDivisorBaseConstants n ⊤ a) = (A.hom.appLE ⊤ W (by simp)).hom a := by
  have hc : A.identityDivisorBaseConstants n ⊤ a =
      a • A.identityDivisorBaseConstants n ⊤ 1 := by
    simpa only [smul_eq_mul,mul_one] using!
      (_root_.map_smul (A.identityDivisorBaseConstants n ⊤) a (1 : Γ(S,⊤)))
  rw [hc,A.identityDivisorOffIdentityCoordinate_smul,
    A.identityDivisorOffIdentityCoordinate_constants_one,mul_one]

variable {n}

theorem identityDivisorOffIdentityCoordinate_order {m : ℕ} (h : m ≤ n)
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),⊤)) :
    A.identityDivisorOffIdentityCoordinate n W hW (A.identityDivisorBaseOrderMap h s) =
      A.identityDivisorOffIdentityCoordinate m W hW s := by
  have hr : (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op
      (A.identityDivisorBaseOrderMap h s) =
      Hom.app (A.identityDivisorOrderMap h) W
        ((A.identityDivisorModule m).presheaf.map (homOfLE le_top).op s) := by
    exact (ConcreteCategory.congr_hom
      ((Hom.mapPresheaf (A.identityDivisorOrderMap h)).naturality
        (homOfLE (show W ≤ ⊤ from le_top)).op) s).symm
  unfold identityDivisorOffIdentityCoordinate
  rw [hr]
  exact A.identityDivisor_orderMap_unitFrame_coordinate h W hW _

/-- Actual products become products of functions on the off-identity open. -/
theorem identityDivisorOffIdentityCoordinate_product (m n : ℕ)
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),⊤))
    (z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
    A.identityDivisorOffIdentityCoordinate (m+n) W hW
      (A.identityDivisorBaseProduct m n ⊤ s z) =
      A.identityDivisorOffIdentityCoordinate m W hW s *
        A.identityDivisorOffIdentityCoordinate n W hW z := by
  have hr : (A.identityDivisorModule (m+n)).presheaf.map (homOfLE le_top).op
      (A.identityDivisorBaseProduct m n ⊤ s z) =
      (A.identityDivisorBilinearProduct m n).app W le_top
        ((A.identityDivisorModule m).presheaf.map (homOfLE le_top).op s)
        ((A.identityDivisorModule n).presheaf.map (homOfLE le_top).op z) :=
    (A.identityDivisorBilinearProduct m n).naturality le_top le_top s z
  unfold identityDivisorOffIdentityCoordinate
  rw [hr]
  apply A.identityDivisor_product_frameCoordinates m n W (1 : Γ(A.carrier,W))
    (one_mem _)
    (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W)))
    (A.identityDivisor_unit_section_frame_off_identity m W hW)
    (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)))
    (A.identityDivisor_unit_section_frame_off_identity n W hW)
    (Hom.app (A.unitToIdentityDivisor (m+n)) W (1 : Γ(A.carrier,W)))
    (A.identityDivisor_unit_section_frame_off_identity (m+n) W hW)
  all_goals simp only [one_pow,one_smul]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOffIdentityCoordinate_product
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOffIdentityCoordinate_constants
