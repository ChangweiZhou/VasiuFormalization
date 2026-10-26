import RequestProject.Vasiu.AffineModuleHomOfSections

/-! Global sections detect morphisms out of the actual affine source whenever
its canonical tilde counit is invertible. No target quasi-coherence is needed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

variable {R : CommRingCat.{u}} {M N : (Spec R).Modules} [IsIso M.fromTildeΓ]

theorem affineModuleHom_ext_of_global (f g : M ⟶ N)
    (h : moduleSpecΓFunctor.map f = moduleSpecΓFunctor.map g) : f = g := by
  apply (cancel_epi M.fromTildeΓ).mp
  have hf := Scheme.Modules.fromTildeΓNatTrans.naturality f
  have hg := Scheme.Modules.fromTildeΓNatTrans.naturality g
  change (tilde.functor R).map (moduleSpecΓFunctor.map f) ≫ N.fromTildeΓ =
    M.fromTildeΓ ≫ f at hf
  change (tilde.functor R).map (moduleSpecΓFunctor.map g) ≫ N.fromTildeΓ =
    M.fromTildeΓ ≫ g at hg
  exact hf.symm.trans ((congrArg (fun L => (tilde.functor R).map L ≫ N.fromTildeΓ) h).trans hg)

theorem affineModuleHomOfSections_map (f : M ⟶ N) :
    affineModuleHomOfSections M N (moduleSpecΓFunctor.map f) = f := by
  apply affineModuleHom_ext_of_global
  exact affineModuleHomOfSections_global M N (moduleSpecΓFunctor.map f)

end VasiuICM
#print axioms VasiuICM.affineModuleHom_ext_of_global
#print axioms VasiuICM.affineModuleHomOfSections_map
