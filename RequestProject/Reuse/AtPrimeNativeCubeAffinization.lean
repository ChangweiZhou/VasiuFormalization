import RequestProject.Reuse.AtPrimeNativeCubeSections
import RequestProject.Reuse.NativeSourceAffinizationIso
import RequestProject.Vasiu.OperationTripleMapNaturality
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]
def atPrimeNativeCubeToGlobal : cubeOver g ⟶ cubeOver (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)) :=
  operationTripleMap g (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)) (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι D.toSpecΓ (nativeGlobalToSpec_over (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))

theorem atPrimeNativeTensorCubeComparison_toGlobal :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (atPrimeNativeTensorCubeComparison R q x y g).hom ≫ atPrimeNativeCubeToGlobal R q x y g = (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι ≫ (tensorCubeSpecIso (Localization.AtPrime q) Γ(D,⊤)).inv := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  let sb := Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime q) Γ(D,⊤)))
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · change _ = (((pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι ≫ (tensorCubeSpecIso (Localization.AtPrime q) Γ(D,⊤)).inv) ≫ pullback.fst (pullback.fst sb sb ≫ sb) sb) ≫ pullback.fst sb sb
      simp only [Category.assoc]
      rw [tensorCubeSpecIso_inv_fst_assoc (Localization.AtPrime q) Γ(D,⊤)]
      simpa only [sb, atPrimeNativeCubeToGlobal, operationTripleMap, pullback.map,
        Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc,
        pullbackSpecIso_inv_fst (Localization.AtPrime q) Γ(D,⊤) Γ(D,⊤)] using
        (atPrimeNativeTensorCubeComparison_first R q x y g)
    · change _ = (((pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι ≫ (tensorCubeSpecIso (Localization.AtPrime q) Γ(D,⊤)).inv) ≫ pullback.fst (pullback.fst sb sb ≫ sb) sb) ≫ pullback.snd sb sb
      simp only [Category.assoc]
      rw [tensorCubeSpecIso_inv_fst_assoc (Localization.AtPrime q) Γ(D,⊤)]
      have hSimpa := 
      simp only [sb, atPrimeNativeCubeToGlobal, operationTripleMap, pullback.map,
        Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc,
        pullbackSpecIso_inv_snd (Localization.AtPrime q) Γ(D,⊤) Γ(D,⊤)] at hSimpa ⊢
      exact hSimpa
        (atPrimeNativeTensorCubeComparison_second R q x y g)
  · change _ = ((pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι ≫ (tensorCubeSpecIso (Localization.AtPrime q) Γ(D,⊤)).inv) ≫ pullback.snd (pullback.fst sb sb ≫ sb) sb
    simp only [Category.assoc]
    rw [tensorCubeSpecIso_inv_snd (Localization.AtPrime q) Γ(D,⊤)]
    simpa only [sb, atPrimeNativeCubeToGlobal, operationTripleMap, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc] using
      (atPrimeNativeTensorCubeComparison_third R q x y g)

theorem atPrimeNativeCubeToGlobal_scalar :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    atPrimeNativeCubeToGlobal R q x y g ≫ (tensorCubeSpecIso (Localization.AtPrime q) Γ(D,⊤)).hom = (atPrimeNativeTensorCubeComparison R q x y g).inv ≫ (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  apply (cancel_epi (atPrimeNativeTensorCubeComparison R q x y g).hom).1
  rw [← Category.assoc, atPrimeNativeTensorCubeComparison_toGlobal, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]

theorem atPrimeNativeCubeSectionMap_native :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    atPrimeNativeCubeSectionMap R q x y g =
      nativeSpecSectionMap (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) ((atPrimeNativeTensorCubeComparison R q x y g).inv ≫ (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι) ⊤ := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  unfold atPrimeNativeCubeSectionMap nativeSpecSectionMap
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
variable [Flat g] [LocallyOfFinitePresentation g] [IsNoetherianRing (Localization.AtPrime q)]
variable (hx : IsSMulRegular (Localization.AtPrime q) x) (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
variable (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span {x,y})
def atPrimeNativeCubeSectionEquiv :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤)) ≃+* Γ(cubeOver g,⊤) :=
  RingEquiv.ofBijective (atPrimeNativeCubeSectionMap R q x y g)
    (atPrimeNativeCubeSectionMap_bijective R q x y g hx hy hm)
def atPrimeNativeCubeAffinization : cubeOver (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)) ≅ Spec Γ(cubeOver g,⊤) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  exact tensorCubeSpecIso (Localization.AtPrime q) Γ(D,⊤) ≪≫ nativeSourceAffinizationIso (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤)))
    (atPrimeNativeCubeSectionEquiv R q x y g hx hy hm)
@[reassoc] theorem atPrimeNativeCubeAffinization_restriction :
    atPrimeNativeCubeToGlobal R q x y g ≫ (atPrimeNativeCubeAffinization R q x y g hx hy hm).hom =
      (cubeOver g).toSpecΓ := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  rw [atPrimeNativeCubeAffinization, Iso.trans_hom, ← Category.assoc, atPrimeNativeCubeToGlobal_scalar]
  exact nativeSourceAffinizationIso_restriction (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤)))
    (atPrimeNativeCubeSectionEquiv R q x y g hx hy hm) ((atPrimeNativeTensorCubeComparison R q x y g).inv ≫ (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι)
    (atPrimeNativeCubeSectionMap_native R q x y g)
end VasiuICM
#print axioms VasiuICM.atPrimeNativeCubeToGlobal
#print axioms VasiuICM.atPrimeNativeTensorCubeComparison_toGlobal
#print axioms VasiuICM.atPrimeNativeCubeToGlobal_scalar
#print axioms VasiuICM.atPrimeNativeCubeSectionMap_native
#print axioms VasiuICM.atPrimeNativeCubeSectionEquiv
#print axioms VasiuICM.atPrimeNativeCubeAffinization
#print axioms VasiuICM.atPrimeNativeCubeAffinization_restriction
