import RequestProject.Vasiu.KernelGraphZeroFibreComponentsIso
import RequestProject.Vasiu.FiniteConstantSchemeFinrank

/-! The degree of the ACTUAL finite flat quotient map is derived from its
scheme graph trivialization, not inferred from a set-theoretic kernel count.
At every target point a residue-field fibre is the actual constant scheme. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {X Y : Scheme} (q : X ⟶ Y) [IsFinite q] [Flat q] [Surjective q]
variable {I : Type} [Fintype I] (l : I → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable [IsIso (Sigma.desc l)]

include l hf in
theorem finiteGraphQuotient_finrank (y : Y) : q.finrank y = Fintype.card I := by
  obtain ⟨x,hx⟩ := q.surjective y
  let K := X.residueField x
  let z : Spec (.of K) ⟶ X := X.fromSpecResidueField x
  let k : Spec (.of K) := default
  let f := pullback.snd q (z ≫ q)
  let e := kernelZeroFibreComponentsIso q z l hf
  have hr : f.finrank k = Fintype.card I := by
    rw [← Scheme.Hom.finrank_comp_left_of_isIso e.hom f]
    change (e.hom ≫ pullback.snd q (z ≫ q)).finrank k = _
    rw [kernelZeroFibreComponentsIso_over]
    exact finiteConstantScheme_finrank K I k
  have hz : (z ≫ q) k = y := by
    rw [Scheme.Hom.comp_apply]
    change q (X.fromSpecResidueField x k) = y
    rw [X.fromSpecResidueField_apply,hx]
  change (pullback.snd q (z ≫ q)).finrank k = _ at hr
  rw [Scheme.Hom.finrank_pullback_snd,hz] at hr
  exact hr

end VasiuICM
#print axioms VasiuICM.finiteGraphQuotient_finrank
