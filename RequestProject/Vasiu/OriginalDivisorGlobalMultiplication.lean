import RequestProject.Vasiu.OriginalDivisorBilinearOverlap
import RequestProject.Vasiu.IdentityIdealModuleFrames

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual graded products of original divisor sections on EVERY open.
The Cartier chart cover, local products, overlap equalities and target sheaf
gluing are all produced. No rational-function realization is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identityDivisor_global_bilinear_product (m n : ℕ) :
    ∃ F : LocalBilinearMap (A.identityDivisorModule m) (A.identityDivisorModule n)
        (A.identityDivisorModule (m+n)) ⊤,
      ∀ W : A.carrier.Opens,
        F.app W le_top
          (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W)))
          (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))) =
        Hom.app (A.unitToIdentityDivisor (m+n)) W (1 : Γ(A.carrier,W)) := by
  classical
  have hchart (x : A.carrier) : ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
      ∃ t : Γ(A.carrier,U.1), t ∈ nonZeroDivisors Γ(A.carrier,U.1) ∧
        A.one.ker.ideal U = Ideal.span {t} := by
    obtain ⟨U,hx,t,ht,hI,_⟩ := A.identity_ideal_power_module_localFrame 1 x
    exact ⟨U,hx,t,ht,hI⟩
  choose U hx t ht hI using hchart
  choose F hF using fun x => A.exists_identityDivisor_bilinear_chart m n
    (U x) (t x) (ht x) (hI x)
  have hcover : (⨆ x, (U x).1) = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x,hx x⟩
  have hcompat : ∀ i j (W : A.carrier.Opens) (hi : W ≤ (U i).1) (hj : W ≤ (U j).1)
      (s : Γ(A.identityDivisorModule m,W)) (z : Γ(A.identityDivisorModule n,W)),
      (F i).app W hi s z = (F j).app W hj s z := by
    intro i j W hi hj s z
    exact A.identityDivisor_localBilinearMaps_compatible m n
      (F i) (F j) (hF i) (hF j) W hi hj s z
  refine ⟨ModuleBilinearGlue.gluedLocalBilinearMap (fun x => (U x).1)
    hcover F hcompat,?_⟩
  intro W
  apply ModuleCoverGlue.section_ext (fun x => (U x).1) hcover W
  intro i
  change (A.identityDivisorModule (m+n)).presheaf.map (homOfLE inf_le_left).op
      (ModuleBilinearGlue.glueSection (fun x => (U x).1) hcover F hcompat W
        (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W)))
        (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)))) = _
  rw [ModuleBilinearGlue.glueSection_restrict (fun x => (U x).1) hcover F hcompat W
    (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W)))
    (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))) i]
  have hres (k : ℕ) :
      (A.identityDivisorModule k).presheaf.map
          (homOfLE (show W ⊓ (U i).1 ≤ W from inf_le_left)).op
          (Hom.app (A.unitToIdentityDivisor k) W (1 : Γ(A.carrier,W))) =
        Hom.app (A.unitToIdentityDivisor k) (W ⊓ (U i).1)
          (1 : Γ(A.carrier,W ⊓ (U i).1)) := by
    have hh := ConcreteCategory.congr_hom
      ((Hom.mapPresheaf (A.unitToIdentityDivisor k)).naturality
        (homOfLE (show W ⊓ (U i).1 ≤ W from inf_le_left)).op)
      (1 : Γ(A.carrier,W))
    change Hom.app (A.unitToIdentityDivisor k) (W ⊓ (U i).1)
        (A.carrier.presheaf.map (homOfLE inf_le_left).op (1 : Γ(A.carrier,W))) =
      (A.identityDivisorModule k).presheaf.map (homOfLE inf_le_left).op
        (Hom.app (A.unitToIdentityDivisor k) W (1 : Γ(A.carrier,W))) at hh
    simpa only [map_one] using! hh.symm
  rw [hres m,hres n,hres (m+n)]
  exact hF i (W ⊓ (U i).1) inf_le_right

/-- The chosen actual section product includes bilinearity and restriction
naturality as fields; subsequent laws must be proved, not postulated. -/
def identityDivisorBilinearProduct (m n : ℕ) :
    LocalBilinearMap (A.identityDivisorModule m) (A.identityDivisorModule n)
      (A.identityDivisorModule (m+n)) ⊤ :=
  Classical.choose (A.exists_identityDivisor_global_bilinear_product m n)

theorem identityDivisorBilinearProduct_unit (m n : ℕ) (W : A.carrier.Opens) :
    (A.identityDivisorBilinearProduct m n).app W le_top
      (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W)))
      (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))) =
    Hom.app (A.unitToIdentityDivisor (m+n)) W (1 : Γ(A.carrier,W)) :=
  Classical.choose_spec (A.exists_identityDivisor_global_bilinear_product m n) W

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_global_bilinear_product
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorBilinearProduct_unit
