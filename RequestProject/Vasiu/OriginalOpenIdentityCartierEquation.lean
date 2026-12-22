import RequestProject.Vasiu.RefinedIdentityCartierEquation
import RequestProject.Vasiu.OriginalBaseChangeIdentitySquare
import RequestProject.Vasiu.IdealSheafModuleFrames

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Transport the ORIGINAL regular equation to the EXACT open preimage chart
already chosen by the open-base-change generator producer. -/
theorem exists_open_identity_cartierEquation_on_preimage
    (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (O : (A.baseChange V.1.ι).carrier.affineOpens)
    (hO : O.1 = (CategoryTheory.Limits.pullback.fst A.hom V.1.ι) ⁻¹ᵁ U.1) :
    ∃ τ : Γ((A.baseChange V.1.ι).carrier,O.1),
      τ ∈ nonZeroDivisors Γ((A.baseChange V.1.ι).carrier,O.1) ∧
      (A.baseChange V.1.ι).one.ker.ideal O = Ideal.span {τ} := by
  letI : IsAffine V.1.toScheme := V.2
  let W : V.1.toScheme.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have hWV : W.1 ≤ V.1.ι ⁻¹ᵁ V.1 := by
    rw [V.1.ι_preimage_self]
  obtain ⟨Oeq,hinc,heq,hreg,hideal⟩ :=
    IdentityChart.exists_refined_identity_cartierEquation
      A.hom A.one A.toCommGroupSchemeOver.one_hom V.1.ι U V W
      hUV hWV hpre t ht hI
  have hsame : Oeq = O := by
    apply Subtype.ext
    exact (heq.trans (by simp only [W,Scheme.Hom.preimage_top,inf_top_eq])).trans hO.symm
  subst Oeq
  rw [A.originalSectionBaseChange_eq_baseChange_one V.1.ι] at hideal
  exact ⟨((CategoryTheory.Limits.pullback.fst A.hom V.1.ι).appLE U.1 O.1 hinc).hom t,
    hreg,hideal⟩

/-- All ideal-power frames use ONE actual regular equation on ONE chart. -/
theorem identityIdealPower_frames_of_regularEquation
    (O : A.carrier.affineOpens) (τ : Γ(A.carrier,O.1))
    (hτ : τ ∈ nonZeroDivisors Γ(A.carrier,O.1))
    (hI : A.one.ker.ideal O = Ideal.span {τ}) (n : ℕ) :
    ∃ ξ : Γ((A.one.ker ^ n).toModules,O.1), IsFrameOn ξ O.1 ∧
      Hom.app (A.one.ker ^ n).toModulesι O.1 ξ = τ^n := by
  have hp : (A.one.ker ^ n).ideal O = Ideal.span {τ^n} := by
    change (A.one.ker.ideal O)^n = _
    rw [hI,Ideal.span_singleton_pow]
  exact ⟨(A.one.ker ^ n).regularEquationSection O (τ^n) hp,
    (A.one.ker ^ n).isFrameOn_regularEquationSection O
      ((nonZeroDivisors Γ(A.carrier,O.1)).pow_mem hτ n) hp,
    (A.one.ker ^ n).toModulesι_regularEquationSection O (τ^n) hp⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_open_identity_cartierEquation_on_preimage
