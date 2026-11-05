import RequestProject.Reuse.NormalTensorEnlargedAdditiveTargetMap
noncomputable section
namespace NormalTensorEnlargedAdditiveTargetMapConsumer
open VasiuICM
universe uA uB uC uL uT uP
variable (A : Type uA) (B : Type uB) (C : Type uC)
  [CommRing A] [CommRing B] [CommRing C]
  (f : A →+* B) (g : B →+* C) (h : A →+* C)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)

variable (I : Ideal A) (J : Ideal B) (K : Ideal C) (Q : Submodule A P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J) (hIK : I ≤ Ideal.comap h K)
  (hJK : J ≤ Ideal.comap g K)

variable (τB : B →+* B) (τC : C →+* C)
  (δB : J →ₛₗ[τB] B) (δC : K →ₛₗ[τC] C) (θB : B) (θC : C)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (hgf : ∀ a, g (f a) = h a)
  (hτ : ∀ b, g (τB b) = τC (g b))
  (iMap : J → K) (hi : ∀ a : J, (iMap a : C) = g (a:B))
  (hδ : ∀ a : J, g (δB a) = δC (iMap a)) (hθ : g θB = θC)


variable (σA : A →+* A) (δA : I →ₛₗ[σA] A)
  (iAB : I → J) (hiAB : ∀ a : I, (iAB a : B) = f (a:A))
  (iAC : I → K) (hiAC : ∀ a : I, (iAC a : C) = h (a:A))
  (hσAB : ∀ a, f (σA a) = τB (f a))
  (hσAC : ∀ a, h (σA a) = τC (h a))
  (hδAB : ∀ a : I, f (δA a) = δB (iAB a))
  (hδAC : ∀ a : I, h (δA a) = δC (iAC a))
  (DA : Q →ₛₗ[σA] P)
  (heDA : ∀ q : LinearMap.range (idealNormalInclusion A I l t),
    e (idealNormalSubmoduleDivided A I σA δA l t U q) =
      DA (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q))


include hJK hgf hτ hi hδ in
theorem consume_normalTensorEnlargedAdditiveTarget_range_le :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h Q
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h Q
    letI := ringHomTensorTargetModule A C h P
    (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τB δB U)).range ≤
      (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) (normalTensorEnlargedDivided A C h I K l t P Q e hQ hIK τC δC U)).range.comap (normalTensorTargetChange A B C f g h l t P e).toAddMonoidHom := by
  exact VasiuICM.normalTensorEnlargedAdditiveTarget_range_le A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτ iMap hi hδ

def consume_normalTensorEnlargedAdditiveTargetMap :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h Q
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h Q
    letI := ringHomTensorTargetModule A C h P
    windowAdditiveCokernel (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τB δB U) →+
      windowAdditiveCokernel (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) (normalTensorEnlargedDivided A C h I K l t P Q e hQ hIK τC δC U) := by
  exact VasiuICM.normalTensorEnlargedAdditiveTargetMap A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτ iMap hi hδ

theorem consume_normalTensorEnlargedAdditiveTargetMap_mk :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h Q
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h Q
    letI := ringHomTensorTargetModule A C h P
    ∀ v : ringHomTensorCarrier A B f P,
      normalTensorEnlargedAdditiveTargetMap A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτ iMap hi hδ
        (QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τB δB U)).range v) =
      QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) (normalTensorEnlargedDivided A C h I K l t P Q e hQ hIK τC δC U)).range (normalTensorTargetChange A B C f g h l t P e v) := by
  exact VasiuICM.normalTensorEnlargedAdditiveTargetMap_mk A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτ iMap hi hδ

theorem consume_normalTensorEnlargedAdditiveTargetMap_tmul (b : B) (v : P) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h Q
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h Q
    letI := ringHomTensorTargetModule A C h P
    normalTensorEnlargedAdditiveTargetMap A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτ iMap hi hδ
      (QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τB δB U)).range (ringHomTensorTmul A B f P b v)) =
    QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) (normalTensorEnlargedDivided A C h I K l t P Q e hQ hIK τC δC U)).range (ringHomTensorTmul A C h P (g b) v) := by
  exact VasiuICM.normalTensorEnlargedAdditiveTargetMap_tmul A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτ iMap hi hδ b v

theorem consume_normalTensorEnlargedAdditiveBaseChange_natural :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h Q
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h Q
    letI := ringHomTensorTargetModule A C h P
    (normalTensorEnlargedAdditiveTargetMap A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτ iMap hi hδ).comp
      (normalTensorEnlargedAdditiveBaseChange A B f I J l t P Q e hQ hIJ σA τB δA δB U iAB hiAB hσAB hδAB DA heDA) =
      normalTensorEnlargedAdditiveBaseChange A C h I K l t P Q e hQ hIK σA τC δA δC U iAC hiAC hσAC hδAC DA heDA := by
  exact VasiuICM.normalTensorEnlargedAdditiveBaseChange_natural A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτ iMap hi hδ σA δA iAB hiAB iAC hiAC hσAB hσAC hδAB hδAC DA heDA

end NormalTensorEnlargedAdditiveTargetMapConsumer
