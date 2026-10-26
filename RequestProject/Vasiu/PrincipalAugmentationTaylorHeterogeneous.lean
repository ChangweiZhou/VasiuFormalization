import RequestProject.Vasiu.PrincipalAugmentationTaylorBaseEquiv

/-! Heterogeneous Taylor naturality through the SAME retained target augmentation.
The source-to-target and coefficient scalar squares are explicit here; geometric
applications derive them from their original structural maps. -/
noncomputable section
namespace VasiuICM

variable {B K C S : Type*} [CommRing B] [CommRing K] [CommRing C] [CommRing S]
  [Algebra B K] [Algebra B C] [Algebra K S] [Algebra C S] [Algebra B S]
  [IsScalarTower B K S] [IsScalarTower B C S]

def retainedAugmentationOverBase (β : B ≃+* K)
    (hβ : ∀ b : B, algebraMap B K b = β b) (τ : S →ₐ[K] K) : S →ₐ[B] B :=
  { toRingHom := β.symm.toRingHom.comp τ.toRingHom
    commutes' := by
      intro b
      change β.symm (τ (algebraMap B S b)) = algebraMap B B b
      rw [IsScalarTower.algebraMap_apply B K S, τ.commutes, hβ]
      simp }

@[simp] theorem retainedAugmentationOverBase_apply (β : B ≃+* K)
    (hβ : ∀ b : B, algebraMap B K b = β b) (τ : S →ₐ[K] K) (x : S) :
    retainedAugmentationOverBase β hβ τ x = β.symm (τ x) := rfl

theorem retainedAugmentationOverBase_ker (β : B ≃+* K)
    (hβ : ∀ b : B, algebraMap B K b = β b) (τ : S →ₐ[K] K) :
    RingHom.ker (retainedAugmentationOverBase β hβ τ).toRingHom =
      RingHom.ker τ.toRingHom := by
  ext x
  change β.symm (τ x) = 0 ↔ τ x = 0
  exact β.symm.map_eq_zero_iff

theorem principalAugmentationTaylor_heterogeneous
    (β : B ≃+* K) (hβ : ∀ b : B, algebraMap B K b = β b)
    (σ : C →ₐ[B] B) (τ : S →ₐ[K] K)
    (haug : ∀ c : C, β (σ c) = τ (algebraMap C S c))
    {t : C} (ht : t ∈ nonZeroDivisors C)
    (htS : algebraMap C S t ∈ nonZeroDivisors S)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {algebraMap C S t}) (c : C) :
    PowerSeries.map β.toRingHom (principalAugmentationTaylor σ ht hI c) =
      principalAugmentationTaylor τ htS hJ (algebraMap C S c) := by
  let τB := retainedAugmentationOverBase β hβ τ
  have hJB : RingHom.ker τB.toRingHom = Ideal.span {algebraMap C S t} :=
    (retainedAugmentationOverBase_ker β hβ τ).trans hJ
  let φ : C →ₐ[B] S :=
    { toRingHom := algebraMap C S
      commutes' := fun b => (IsScalarTower.algebraMap_apply B C S b).symm }
  have hφ : ∀ x : C, τB (φ x) = σ x := by
    intro x
    change β.symm (τ (algebraMap C S x)) = σ x
    rw [← haug x, β.symm_apply_apply]
  have hbase : ∀ b : B, algebraMap K S (β b) = algebraMap B S b := by
    intro b
    rw [← hβ, ← IsScalarTower.algebraMap_apply B K S]
  have hτ : ∀ x : S, β (τB x) = τ x := fun x => β.apply_symm_apply (τ x)
  calc
    PowerSeries.map β.toRingHom (principalAugmentationTaylor σ ht hI c) =
        PowerSeries.map β.toRingHom
          (principalAugmentationTaylor τB htS hJB (φ c)) := by
      rw [principalAugmentationTaylor_naturality σ τB φ hφ ht htS hI hJB]
    _ = principalAugmentationTaylor τ htS hJ (algebraMap C S c) :=
      principalAugmentationTaylor_baseEquiv β hbase τB τ hτ htS hJB hJ (φ c)

end VasiuICM
#print axioms VasiuICM.principalAugmentationTaylor_heterogeneous

