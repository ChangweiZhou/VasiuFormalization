import RequestProject.Reuse.AdditiveCokernelDiagramExactness
noncomputable section
namespace VasiuICM
universe uQ uP uQ' uP' uQ'' uP''
variable (Q : Type uQ) (P : Type uP) [AddCommGroup Q] [AddCommGroup P]
  (δ : Q →+ P)
/-- The identity differential square induces the actual identity on the range quotient. -/
theorem additiveDifferentialCokernelMap_id :
    additiveDifferentialCokernelMap Q P Q P δ δ (AddMonoidHom.id P)
      (AddMonoidHom.id Q) (fun _ => rfl) = AddMonoidHom.id (P ⧸ δ.range) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective δ.range x
  rfl
variable (Q' : Type uQ') (P' : Type uP') (Q'' : Type uQ'') (P'' : Type uP'')
  [AddCommGroup Q'] [AddCommGroup P'] [AddCommGroup Q''] [AddCommGroup P'']
  (δ' : Q' →+ P') (δ'' : Q'' →+ P'')
  (f : P →+ P') (fQ : Q →+ Q') (hc : ∀ q, f (δ q) = δ' (fQ q))
  (g : P' →+ P'') (gQ : Q' →+ Q'') (hc' : ∀ q, g (δ' q) = δ'' (gQ q))
/-- Composition is the quotient of the composite ambient and Hodge maps. -/
theorem additiveDifferentialCokernelMap_comp :
    (additiveDifferentialCokernelMap Q' P' Q'' P'' δ' δ'' g gQ hc').comp
      (additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc) =
    additiveDifferentialCokernelMap Q P Q'' P'' δ δ'' (g.comp f) (gQ.comp fQ)
      (fun q => (congrArg g (hc q)).trans (hc' (fQ q))) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective δ.range x
  rfl
end VasiuICM
