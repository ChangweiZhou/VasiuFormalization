import RequestProject.Reuse.NativeSourceAffinizationIso
import RequestProject.Reuse.AtPrimeNativeProductSections
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
def pairSourceAffinizationIso (A : CommRingCat) (x y : A)
    (hx : IsSMulRegular A x) (hy : IsSMulRegular (QuotSMulTop x A) y) :
    Spec A ≅ Spec Γ(pairOpen A x y,⊤) :=
  nativeSourceAffinizationIso A (pairGlobalSectionEquiv A x y hx hy)
theorem pairSourceAffinizationIso_restriction (A : CommRingCat) (x y : A)
    (hx : IsSMulRegular A x) (hy : IsSMulRegular (QuotSMulTop x A) y) :
    (pairOpen A x y).ι ≫ (pairSourceAffinizationIso A x y hx hy).hom =
      (pairOpen A x y).toScheme.toSpecΓ :=
  nativeSourceAffinizationIso_restriction A _ _ rfl
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]
def atPrimeNativeProductToGlobal :
    pullback g g ⟶ pullback
      (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))
      (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)) :=
  pullback.map g g _ _ D.toSpecΓ D.toSpecΓ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι
    (nativeGlobalToSpec_over _ _).symm (nativeGlobalToSpec_over _ _).symm

theorem atPrimeNativeProductToGlobal_scalar :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    atPrimeNativeProductToGlobal R q x y g ≫ (pullbackSpecIso (Localization.AtPrime q) Γ(D,⊤) Γ(D,⊤)).hom =
      (pullback g g).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (atPrimeNativeProductSectionMap R q x y g)) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  apply (cancel_mono (pullbackSpecIso (Localization.AtPrime q) Γ(D,⊤) Γ(D,⊤)).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hc1 : (pullbackSpecIso (Localization.AtPrime q) Γ(D,⊤) Γ(D,⊤)).inv ≫
      pullback.fst (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))
        (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(D,⊤) →+* Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤))) :=
    pullbackSpecIso_inv_fst _ _ _
  have hc2 : (pullbackSpecIso (Localization.AtPrime q) Γ(D,⊤) Γ(D,⊤)).inv ≫
      pullback.snd (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))
        (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : Γ(D,⊤) →ₐ[Localization.AtPrime q] Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)).toRingHom) :=
    pullbackSpecIso_inv_snd _ _ _
  apply pullback.hom_ext
  · simp only [Category.assoc, hc1, atPrimeNativeProductToGlobal, pullback.map, pullback.lift_fst]
    rw [← Spec.map_comp, atPrimeNativeProductSectionMap_left]
    exact Scheme.toSpecΓ_naturality (pullback.fst g g)
  · simp only [Category.assoc, hc2, atPrimeNativeProductToGlobal, pullback.map, pullback.lift_snd]
    rw [← Spec.map_comp, atPrimeNativeProductSectionMap_right]
    exact Scheme.toSpecΓ_naturality (pullback.snd g g)
variable [Flat g] [LocallyOfFinitePresentation g] [IsNoetherianRing (Localization.AtPrime q)]
variable (hx : IsSMulRegular (Localization.AtPrime q) x)
variable (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
variable (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span {x,y})
def atPrimeNativeProductSectionEquiv :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ≃+* Γ(pullback g g,⊤) :=
  RingEquiv.ofBijective (atPrimeNativeProductSectionMap R q x y g)
    (atPrimeNativeProductSectionMap_bijective R q x y g hx hy hm)
def atPrimeNativeProductAffinization :
    pullback
      (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))
      (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)) ≅
      Spec Γ(pullback g g,⊤) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  exact pullbackSpecIso (Localization.AtPrime q) Γ(D,⊤) Γ(D,⊤) ≪≫
    (Scheme.Spec.mapIso (atPrimeNativeProductSectionEquiv R q x y g hx hy hm).toCommRingCatIso.op).symm

theorem atPrimeNativeProductAffinization_restriction :
    atPrimeNativeProductToGlobal R q x y g ≫ (atPrimeNativeProductAffinization R q x y g hx hy hm).hom =
      (pullback g g).toSpecΓ := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  have hk : (Scheme.Spec.mapIso (atPrimeNativeProductSectionEquiv R q x y g hx hy hm).toCommRingCatIso.op).hom =
      Spec.map (CommRingCat.ofHom (atPrimeNativeProductSectionMap R q x y g)) := rfl
  dsimp only [atPrimeNativeProductAffinization, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, atPrimeNativeProductToGlobal_scalar, ← hk,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
end VasiuICM
#print axioms VasiuICM.pairSourceAffinizationIso
#print axioms VasiuICM.pairSourceAffinizationIso_restriction
#print axioms VasiuICM.atPrimeNativeProductToGlobal_scalar
#print axioms VasiuICM.atPrimeNativeProductSectionEquiv
#print axioms VasiuICM.atPrimeNativeProductAffinization
#print axioms VasiuICM.atPrimeNativeProductAffinization_restriction
