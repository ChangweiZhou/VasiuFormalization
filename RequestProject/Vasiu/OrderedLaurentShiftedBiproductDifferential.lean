import RequestProject.Vasiu.OrderedLaurentShiftedBiproductHomology

/-! Literal coordinate readback for the canonical biproduct comparison,
including its differential. No independently chosen comparison is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {J : Type} [Fintype J] (d : J → ℤ) (n : ℤ)

theorem moduleCat_biproductIsoPi_hom_proj (B : J → ModuleCat.{u} R) (j : J) :
    (ModuleCat.biproductIsoPi B).hom ≫ ModuleCat.ofHom (LinearMap.proj j) =
      biproduct.π B j := by
  apply (cancel_epi (ModuleCat.biproductIsoPi B).inv).mp
  simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp,
    ModuleCat.biproductIsoPi_inv_comp_π]

theorem orderedLaurentShiftedBiproductTermIso_hom_proj (q : ℕ) (j : J) :
    (orderedLaurentShiftedBiproductTermIso R N d n q).hom ≫
      ModuleCat.ofHom (LinearMap.proj j) =
    (biproduct.π (fun j : J => orderedLaurentWeightCochainComplex R N (n-d j)) j).f q := by
  change (((HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) q).mapBiproduct _).hom ≫
    (ModuleCat.biproductIsoPi _).hom) ≫ _ = _
  rw [Category.assoc,moduleCat_biproductIsoPi_hom_proj]
  rw [Functor.mapBiproduct_hom]
  exact biproduct.lift_π
    (f := (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) q).obj ∘
      (fun j : J => orderedLaurentWeightCochainComplex R N (n-d j)))
    (fun j => (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) q).map
      (biproduct.π (fun j : J => orderedLaurentWeightCochainComplex R N (n-d j)) j)) j

theorem orderedLaurentShiftedBiproductTermIso_apply (q : ℕ) (j : J)
    (s : (orderedLaurentShiftedBiproduct R N d n).X q) :
    ((orderedLaurentShiftedBiproductTermIso R N d n q).hom s) j =
    (biproduct.π (fun j : J => orderedLaurentWeightCochainComplex R N (n-d j)) j).f q s := by
  exact congrArg (fun f => f s)
    (orderedLaurentShiftedBiproductTermIso_hom_proj R N d n q j)

theorem orderedLaurentShiftedBiproductTermIso_differential (q : ℕ) (j : J)
    (s : (orderedLaurentShiftedBiproduct R N d n).X q) :
    ((orderedLaurentShiftedBiproductTermIso R N d n (q+1)).hom
      ((orderedLaurentShiftedBiproduct R N d n).d q (q+1) s)) j =
    orderedLaurentWeightDifferential R N (q+1) (n-d j)
      (((orderedLaurentShiftedBiproductTermIso R N d n q).hom s) j) := by
  rw [orderedLaurentShiftedBiproductTermIso_apply,
    orderedLaurentShiftedBiproductTermIso_apply]
  have h := (biproduct.π
    (fun j : J => orderedLaurentWeightCochainComplex R N (n-d j)) j).comm q (q+1)
  rw [orderedLaurentWeightCochainComplex_d] at h
  exact (congrArg (fun f => f s) h).symm

end VasiuICM
#print axioms VasiuICM.orderedLaurentShiftedBiproductTermIso_hom_proj
#print axioms VasiuICM.orderedLaurentShiftedBiproductTermIso_differential
