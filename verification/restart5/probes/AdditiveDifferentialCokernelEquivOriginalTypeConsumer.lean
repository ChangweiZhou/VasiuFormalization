import RequestProject.Reuse.AdditiveDifferentialCokernelEquiv
noncomputable section
namespace VasiuICM
universe uQ uP uQ' uP'
variable (Q : Type uQ) (P : Type uP) (Q' : Type uQ') (P' : Type uP')
  [AddCommGroup Q] [AddCommGroup P] [AddCommGroup Q'] [AddCommGroup P']
  (δ : Q →+ P) (δ' : Q' →+ P') (eP : P ≃+ P') (eQ : Q ≃+ Q')
  (hc : ∀ q, eP (δ q) = δ' (eQ q))
include hc in
theorem additiveDifferentialRange_equiv_original_type : δ.range.map eP.toAddMonoidHom = δ'.range := by
  exact additiveDifferentialRange_equiv Q P Q' P' δ δ' eP eQ hc

def additiveDifferentialCokernelEquiv_original_type : (P ⧸ δ.range) ≃+ (P' ⧸ δ'.range) := by
  exact additiveDifferentialCokernelEquiv Q P Q' P' δ δ' eP eQ hc

theorem additiveDifferentialCokernelEquiv_mk_original_type (x : P) :
    additiveDifferentialCokernelEquiv Q P Q' P' δ δ' eP eQ hc
      (QuotientAddGroup.mk' δ.range x) = QuotientAddGroup.mk' δ'.range (eP x) := by
  exact additiveDifferentialCokernelEquiv_mk Q P Q' P' δ δ' eP eQ hc x

theorem additiveDifferentialCokernelEquiv_toAddMonoidHom_original_type :
    (additiveDifferentialCokernelEquiv Q P Q' P' δ δ' eP eQ hc).toAddMonoidHom =
      additiveDifferentialCokernelMap Q P Q' P' δ δ' eP.toAddMonoidHom eQ.toAddMonoidHom hc := by
  exact additiveDifferentialCokernelEquiv_toAddMonoidHom Q P Q' P' δ δ' eP eQ hc

end VasiuICM
