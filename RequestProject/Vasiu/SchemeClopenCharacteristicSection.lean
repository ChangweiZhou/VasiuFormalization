import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.RingTheory.Idempotents

/-! Literal global characteristic sections of complementary actual scheme
opens. No reducedness, affineness, or cohomology/base-change assertion. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable (X : Scheme.{u})

theorem scheme_exists_characteristic_section (U V : X.Opens)
    (hcover : U ⊔ V = ⊤) (hdisj : U ⊓ V = ⊥) :
    ∃ e : Γ(X,⊤), IsIdempotentElem e ∧
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op e = 1 ∧
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op e = 0 ∧
      X.basicOpen e = U := by
  let W : Bool → X.Opens := fun b => if b then V else U
  have hcov : (⊤ : X.Opens) ≤ ⨆ b, W b := by
    intro x hx
    have hx' : x ∈ U ⊔ V := by rw [hcover]; trivial
    rcases hx' with hxU | hxV
    · exact Opens.mem_iSup.mpr ⟨false,hxU⟩
    · exact Opens.mem_iSup.mpr ⟨true,hxV⟩
  let s (b : Bool) : Γ(X,W b) := by cases b; exact 1; exact 0
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W s := by
    intro i j
    cases i <;> cases j
    · rfl
    · apply TopCat.Presheaf.section_ext X.sheaf
      intro x hx
      have hx' : x ∈ (⊥ : X.Opens) := by
        simpa only [W,Bool.false_eq_true,if_false,if_true,hdisj] using! hx
      exact False.elim hx'
    · apply TopCat.Presheaf.section_ext X.sheaf
      intro x hx
      have hx' : x ∈ (⊥ : X.Opens) := by
        simpa only [W,Bool.false_eq_true,if_false,if_true,inf_comm V U,hdisj] using! hx
      exact False.elim hx'
    · rfl
  obtain ⟨e,he,hunique⟩ := X.sheaf.existsUnique_gluing' W ⊤
    (fun _ => homOfLE le_top) hcov s hcompat
  have heU : X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op e = 1 := he false
  have heV : X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op e = 0 := he true
  have heidem : IsIdempotentElem e := by
    change e * e = e
    apply hunique
    intro b
    cases b
    · change X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (e * e) = (1 : Γ(X,U))
      rw [map_mul,heU,one_mul]
    · change X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (e * e) = (0 : Γ(X,V))
      rw [map_mul,heV,zero_mul]
  have hU : U ⊓ X.basicOpen e = U := by
    simpa only [Scheme.basicOpen_res,Scheme.basicOpen_one] using!
      congrArg (fun z : Γ(X,U) => X.basicOpen z) heU
  have hV : V ⊓ X.basicOpen e = ⊥ := by
    simpa only [Scheme.basicOpen_res,Scheme.basicOpen_zero] using!
      congrArg (fun z : Γ(X,V) => X.basicOpen z) heV
  refine ⟨e,heidem,heU,heV,?_⟩
  calc
    X.basicOpen e = (U ⊔ V) ⊓ X.basicOpen e := by rw [hcover,top_inf_eq]
    _ = U := by rw [inf_sup_right,hU,hV,sup_bot_eq]

end VasiuICM
#print axioms VasiuICM.scheme_exists_characteristic_section
