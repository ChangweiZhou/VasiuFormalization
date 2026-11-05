import RequestProject.Reuse.AdditiveCokernelDiagramExactness
noncomputable section
namespace VasiuICM
universe uQ uP uQ' uP'
variable (Q : Type uQ) (P : Type uP) (Q' : Type uQ') (P' : Type uP')
  [AddCommGroup Q] [AddCommGroup P] [AddCommGroup Q'] [AddCommGroup P']
  (δ : Q →+ P) (δ' : Q' →+ P') (eP : P ≃+ P') (eQ : Q ≃+ Q')
  (hc : ∀ q, eP (δ q) = δ' (eQ q))
include hc in
/-- An actual isomorphism of additive differential diagrams identifies their ranges. -/
theorem additiveDifferentialRange_equiv : δ.range.map eP.toAddMonoidHom = δ'.range := by
  apply le_antisymm
  · rintro y ⟨x, ⟨q, rfl⟩, rfl⟩
    exact ⟨eQ q, (hc q).symm⟩
  · rintro y ⟨q', rfl⟩
    refine ⟨δ (eQ.symm q'), ⟨eQ.symm q', rfl⟩, ?_⟩
    change eP (δ (eQ.symm q')) = δ' q'
    rw [hc, eQ.apply_symm_apply]
/-- The derived range equality induces an equivalence of actual additive cokernels. -/
def additiveDifferentialCokernelEquiv : (P ⧸ δ.range) ≃+ (P' ⧸ δ'.range) :=
  QuotientAddGroup.congr δ.range δ'.range eP
    (additiveDifferentialRange_equiv Q P Q' P' δ δ' eP eQ hc)
/-- The comparison retains the ambient quotient-generator readback. -/
theorem additiveDifferentialCokernelEquiv_mk (x : P) :
    additiveDifferentialCokernelEquiv Q P Q' P' δ δ' eP eQ hc
      (QuotientAddGroup.mk' δ.range x) = QuotientAddGroup.mk' δ'.range (eP x) := rfl
/-- Its forward map is the existing actual commuting-square cokernel map. -/
theorem additiveDifferentialCokernelEquiv_toAddMonoidHom :
    (additiveDifferentialCokernelEquiv Q P Q' P' δ δ' eP eQ hc).toAddMonoidHom =
      additiveDifferentialCokernelMap Q P Q' P' δ δ' eP.toAddMonoidHom eQ.toAddMonoidHom hc := by
  apply AddMonoidHom.ext
  intro z
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl
end VasiuICM
