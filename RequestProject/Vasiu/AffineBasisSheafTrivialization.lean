import RequestProject.Vasiu.DonorAffineQuasicoherent

/-! Native affine QC comparison upgrades a basis to
an actual free module-sheaf isomorphism, not a finiteness predicate. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- On Spec, the canonical QC counit and tildeFinsupp turn the actual global
coefficient basis into a sheaf isomorphism to a coproduct of unit modules. -/
def specQuasicoherentBasisIsoFree {R : CommRingCat.{u}}
    (M : (Spec R).Modules) [M.IsQuasicoherent] {ι : Type u}
    (b : Module.Basis ι R ((moduleSpecΓFunctor (R := R)).obj M)) :
    M ≅ SheafOfModules.free (R := (Spec R).ringCatSheaf) ι :=
  (asIso M.fromTildeΓ).symm ≪≫
    (tilde.functor R).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp ι

/-- The free sheaf stays literally free under actual open restriction. -/
def restrictIsoFree {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (M : Y.Modules) {ι : Type u}
    (e : M ≅ SheafOfModules.free (R := Y.ringCatSheaf) ι) :
    M.restrict j ≅ SheafOfModules.free (R := X.ringCatSheaf) ι :=
  have : CategoryTheory.Limits.PreservesColimitsOfSize.{u,u} (Scheme.Modules.restrictFunctor j) := inferInstance
  (Scheme.Modules.restrictFunctor j).mapIso e ≪≫
    (SheafOfModules.mapFreeIso (Scheme.Modules.restrictFunctor j)
      (Scheme.Modules.restrictUnitIso j).symm (I := ι)).symm

end VasiuICM
#print axioms VasiuICM.specQuasicoherentBasisIsoFree
#print axioms VasiuICM.restrictIsoFree
