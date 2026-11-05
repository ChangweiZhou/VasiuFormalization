import RequestProject.Reuse.AdditiveCokernelDiagramExactness

noncomputable section
open VasiuICM
namespace AdditiveCokernelDiagramExactnessOriginalConsumer
universe uQ uP uQ' uP' uQ'' uP''
variable (Q : Type uQ) (P : Type uP) (Q' : Type uQ') (P' : Type uP')
  [AddCommGroup Q] [AddCommGroup P] [AddCommGroup Q'] [AddCommGroup P']
  (δ : Q →+ P) (δ' : Q' →+ P') (f : P →+ P') (fQ : Q →+ Q')
  (hc : ∀ q, f (δ q) = δ' (fQ q))

variable (Q'' : Type uQ'') (P'' : Type uP'')
  [AddCommGroup Q''] [AddCommGroup P'']
  (δ'' : Q'' →+ P'') (g : P' →+ P'') (gQ : Q' →+ Q'')
  (hc' : ∀ q, g (δ' q) = δ'' (gQ q))

def additiveDifferentialCokernelMap_originalType : (P ⧸ δ.range) →+ (P' ⧸ δ'.range) := by
  exact VasiuICM.additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc

theorem additiveDifferentialCokernelMap_mk_originalType (x : P) :
    additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc
      (QuotientAddGroup.mk' δ.range x) = QuotientAddGroup.mk' δ'.range (f x) := by
  exact VasiuICM.additiveDifferentialCokernelMap_mk Q P Q' P' δ δ' f fQ hc x

theorem additiveDifferentialCokernelMap_surjective_originalType (hf : Function.Surjective f) :
    Function.Surjective (additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc) := by
  exact VasiuICM.additiveDifferentialCokernelMap_surjective Q P Q' P' δ δ' f fQ hc hf

include hc' in
theorem additiveDifferentialCokernelMap_injective_originalType
    (hf : Function.Injective f) (hP : f.range = g.ker) (hQ : fQ.range = gQ.ker)
    (hδ'' : Function.Injective δ'') :
    Function.Injective (additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc) := by
  exact VasiuICM.additiveDifferentialCokernelMap_injective Q P Q' P' δ δ' f fQ hc Q'' P'' δ'' g gQ hc' hf hP hQ hδ''

theorem additiveDifferentialCokernelMap_range_kernel_originalType
    (hP : f.range = g.ker) (hgQ : Function.Surjective gQ) :
    (additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc).range =
      (additiveDifferentialCokernelMap Q' P' Q'' P'' δ' δ'' g gQ hc').ker := by
  exact VasiuICM.additiveDifferentialCokernelMap_range_kernel Q P Q' P' δ δ' f fQ hc Q'' P'' δ'' g gQ hc' hP hgQ

end AdditiveCokernelDiagramExactnessOriginalConsumer
