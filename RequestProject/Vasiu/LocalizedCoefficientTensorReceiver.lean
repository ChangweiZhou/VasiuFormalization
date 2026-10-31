import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Abstract receiver: no reducible coordinate/localization types participate
in scalar-instance search. The concrete caller supplies the checked localization
instance for its actual coordinate algebra. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM
section
variable (R A K L B : Type) [CommRing R] [CommRing A] [CommRing K]
  [CommRing L] [CommRing B]
  [Algebra R A] [Algebra R K] [Algebra R L]
  [Algebra R B] [Algebra A B] [Algebra L B]
  [IsScalarTower R A B] [IsScalarTower R L B]
  (M : Submonoid R) [IsLocalization M L]
  [IsLocalization (Algebra.algebraMapSubmonoid A M) B]
  (e : K ≃ₐ[R] L)

def localizedCoefficientPushout : Algebra.IsPushout R A L B :=
  Algebra.isPushout_of_isLocalization M L A B

def localizedCoefficientTensorEquiv : A ⊗[R] K ≃+* B := by
  letI := localizedCoefficientPushout R A L B M
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[R] A) e).toRingEquiv.trans
    (Algebra.IsPushout.equiv R A L B).toRingEquiv

@[simp] theorem localizedCoefficientTensorEquiv_tmul (a : A) (k : K) :
    localizedCoefficientTensorEquiv R A K L B M e (a ⊗ₜ[R] k) =
      algebraMap A B a * algebraMap L B (e k) := by
  letI := localizedCoefficientPushout R A L B M
  simp [localizedCoefficientTensorEquiv, Algebra.IsPushout.equiv_tmul]

/-- The scheme receiver retains the original base maps and chosen field comparison. -/
def localizedCoefficientGenericFiberIso :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅ Spec (.of B) :=
  pullbackSpecIso R A K ≪≫
    (Scheme.Spec.mapIso
      (localizedCoefficientTensorEquiv R A K L B M e).toCommRingCatIso.op).symm

theorem localizedCoefficientGenericFiberIso_inv_over :
    (localizedCoefficientGenericFiberIso R A K L B M e).inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      Spec.map (CommRingCat.ofHom (algebraMap L B)) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) := by
  rw [localizedCoefficientGenericFiberIso, Iso.trans_inv, Category.assoc,
    pullbackSpecIso_inv_snd]
  change Spec.map (CommRingCat.ofHom
      (localizedCoefficientTensorEquiv R A K L B M e).toRingHom) ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext k
  simp [localizedCoefficientTensorEquiv_tmul]
end
end VasiuICM
#print axioms VasiuICM.localizedCoefficientTensorEquiv
#print axioms VasiuICM.localizedCoefficientGenericFiberIso
#print axioms VasiuICM.localizedCoefficientGenericFiberIso_inv_over
