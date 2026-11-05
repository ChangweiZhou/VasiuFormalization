import RequestProject.Reuse.NormalTensorEnlargedAdditiveTargetMap
noncomputable section
namespace VasiuICM
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
  (f : A →+* B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (I : Ideal A) (J : Ideal B) (Q : Submodule A P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J)
  (τB : B →+* B) (δB : J →ₛₗ[τB] B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))

theorem normalTensorEnlargedAdditiveTargetMap_id :
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  normalTensorEnlargedAdditiveTargetMap A B B f (RingHom.id B) f l t P e I J J Q hQ hIJ hIJ (by intro a ha; exact ha) τB τB δB δB U (fun _ => rfl) (fun _ => rfl) id (fun _ => rfl) (fun _ => rfl) = AddMonoidHom.id (windowAdditiveCokernel (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τB δB U)) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x ?_
  intro v
  change normalTensorEnlargedAdditiveTargetMap A B B f (RingHom.id B) f l t P e I J J Q hQ hIJ hIJ (by intro a ha; exact ha) τB τB δB δB U (fun _ => rfl) (fun _ => rfl) id (fun _ => rfl) (fun _ => rfl) (QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τB δB U)).range v) = QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τB δB U)).range v
  rw [normalTensorEnlargedAdditiveTargetMap_mk, normalTensorTargetChange_id]
  rfl

universe uC uD
variable (C : Type uC) (D : Type uD) [CommRing C] [CommRing D]
  (g : B →+* C) (h : A →+* C) (k : C →+* D) (j : A →+* D)
  (K : Ideal C) (L : Ideal D)
  (hIK : I ≤ Ideal.comap h K) (hIL : I ≤ Ideal.comap j L)
  (hJK : J ≤ Ideal.comap g K) (hKL : K ≤ Ideal.comap k L)
  (τC : C →+* C) (τD : D →+* D)
  (δC : K →ₛₗ[τC] C) (δD : L →ₛₗ[τD] D)
  (hgf : ∀ a, g (f a) = h a) (hkh : ∀ a, k (h a) = j a)
  (hτBC : ∀ b, g (τB b) = τC (g b)) (hτCD : ∀ c, k (τC c) = τD (k c))
  (iBC : J → K) (iCD : K → L)
  (hiBC : ∀ a : J, (iBC a : C) = g (a : B))
  (hiCD : ∀ a : K, (iCD a : D) = k (a : C))
  (hδBC : ∀ a : J, g (δB a) = δC (iBC a))
  (hδCD : ∀ a : K, k (δC a) = δD (iCD a))

theorem normalTensorEnlargedAdditiveTargetMap_comp :
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorAddCommGroup A D j Q
  letI := ringHomTensorAddCommGroup A D j P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  letI := ringHomTensorTargetModule A D j Q
  letI := ringHomTensorTargetModule A D j P
  (normalTensorEnlargedAdditiveTargetMap A C D h k j l t P e I K L Q hQ hIK hIL hKL τC τD δC δD U hkh hτCD iCD hiCD hδCD).comp (normalTensorEnlargedAdditiveTargetMap A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτBC iBC hiBC hδBC) = normalTensorEnlargedAdditiveTargetMap A B D f (k.comp g) j l t P e I J L Q hQ hIJ hIL
    (by intro a ha; exact hKL (hJK ha)) τB τD δB δD U
    (fun a => (congrArg k (hgf a)).trans (hkh a))
    (fun b => (congrArg k (hτBC b)).trans (hτCD (g b)))
    (iCD ∘ iBC) (fun a => (hiCD (iBC a)).trans (congrArg k (hiBC a)))
    (fun a => (congrArg k (hδBC a)).trans (hδCD (iBC a))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorAddCommGroup A D j Q
  letI := ringHomTensorAddCommGroup A D j P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  letI := ringHomTensorTargetModule A D j Q
  letI := ringHomTensorTargetModule A D j P
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x ?_
  intro v
  change (normalTensorEnlargedAdditiveTargetMap A C D h k j l t P e I K L Q hQ hIK hIL hKL τC τD δC δD U hkh hτCD iCD hiCD hδCD) ((normalTensorEnlargedAdditiveTargetMap A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτBC iBC hiBC hδBC) (QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τB δB U)).range v)) = (normalTensorEnlargedAdditiveTargetMap A B D f (k.comp g) j l t P e I J L Q hQ hIJ hIL
    (by intro a ha; exact hKL (hJK ha)) τB τD δB δD U
    (fun a => (congrArg k (hgf a)).trans (hkh a))
    (fun b => (congrArg k (hτBC b)).trans (hτCD (g b)))
    (iCD ∘ iBC) (fun a => (hiCD (iBC a)).trans (congrArg k (hiBC a)))
    (fun a => (congrArg k (hδBC a)).trans (hδCD (iBC a)))) (QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τB δB U)).range v)
  rw [normalTensorEnlargedAdditiveTargetMap_mk, normalTensorEnlargedAdditiveTargetMap_mk, normalTensorEnlargedAdditiveTargetMap_mk]
  apply congrArg
  apply (normalOriginalSourceBaseChange A D j l t P e).injective
  simp only [normalTensorTargetChange, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

end VasiuICM
