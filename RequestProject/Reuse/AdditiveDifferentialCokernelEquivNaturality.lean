import RequestProject.Reuse.AdditiveDifferentialCokernelEquiv
noncomputable section
namespace VasiuICM
universe uQ₁ uP₁ uQ₂ uP₂ uQ₁' uP₁' uQ₂' uP₂'
variable (Q₁ : Type uQ₁) (P₁ : Type uP₁) (Q₂ : Type uQ₂) (P₂ : Type uP₂)
  (Q₁' : Type uQ₁') (P₁' : Type uP₁') (Q₂' : Type uQ₂') (P₂' : Type uP₂')
  [AddCommGroup Q₁] [AddCommGroup P₁] [AddCommGroup Q₂] [AddCommGroup P₂]
  [AddCommGroup Q₁'] [AddCommGroup P₁'] [AddCommGroup Q₂'] [AddCommGroup P₂']
  (δ₁ : Q₁ →+ P₁) (δ₂ : Q₂ →+ P₂) (δ₁' : Q₁' →+ P₁') (δ₂' : Q₂' →+ P₂')
  (eP₁ : P₁ ≃+ P₁') (eQ₁ : Q₁ ≃+ Q₁') (eP₂ : P₂ ≃+ P₂') (eQ₂ : Q₂ ≃+ Q₂')
  (he₁ : ∀ q, eP₁ (δ₁ q) = δ₁' (eQ₁ q))
  (he₂ : ∀ q, eP₂ (δ₂ q) = δ₂' (eQ₂ q))
  (f : P₁ →+ P₂) (fQ : Q₁ →+ Q₂) (f' : P₁' →+ P₂') (fQ' : Q₁' →+ Q₂')
  (hf : ∀ q, f (δ₁ q) = δ₂ (fQ q))
  (hf' : ∀ q, f' (δ₁' q) = δ₂' (fQ' q))
  (hP : ∀ x, eP₂ (f x) = f' (eP₁ x))
include hP in
/-- Ambient naturality descends to the actual quotient equivalences; no quotient square is assumed. -/
theorem additiveDifferentialCokernelEquiv_natural :
    ∀ z : P₁ ⧸ δ₁.range,
      additiveDifferentialCokernelEquiv Q₂ P₂ Q₂' P₂' δ₂ δ₂' eP₂ eQ₂ he₂
        (additiveDifferentialCokernelMap Q₁ P₁ Q₂ P₂ δ₁ δ₂ f fQ hf z) =
      additiveDifferentialCokernelMap Q₁' P₁' Q₂' P₂' δ₁' δ₂' f' fQ' hf'
        (additiveDifferentialCokernelEquiv Q₁ P₁ Q₁' P₁' δ₁ δ₁' eP₁ eQ₁ he₁ z) := by
  intro z
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    exact congrArg (QuotientAddGroup.mk' δ₂'.range) (hP x)
end VasiuICM
