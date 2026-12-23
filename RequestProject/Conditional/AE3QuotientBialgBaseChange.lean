import RequestProject.Conditional.AE3RepresentedQuotientTensorDescent

/-!
# Bialgebra base change for quotient-indexed represented charts

Generic infrastructure extracted from the corrected-AE.3 comultiplication
range file: the dependent cast on coordinate rings of equal closed subgroups,
the backward base-change bialgebra comparison, and the cross-base tensor-square
map together with the comultiplication and counit identities it satisfies.

Splitting this material off keeps each elaboration unit small enough to build
on its own; see `docs/PROJECT_LAYOUT.md`.
-/

namespace VasiuICM

universe u v w u₂ w₂

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 200000

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

namespace AffineGroupHopf.ClosedSubgroup

variable {R : Type u} [CommRing R]
variable {G : AffineGroupHopf.{u, v} R} (H : G.ClosedSubgroup)
variable (S : Type u₂) [CommRing S] [Algebra R S]

/- Equality of actual closed subgroups induces the dependent cast on their
coordinate rings as a bialgebra equivalence. -/
noncomputable def castBialgEquiv {K L : G.ClosedSubgroup} (h : K = L) :
    K.toAffineGroup.Coord ≃ₐc[R] L.toAffineGroup.Coord :=
  BialgEquiv.ofAlgEquiv
    (AlgEquiv.cast
      (A := fun J : G.ClosedSubgroup => J.toAffineGroup.Coord) h)
    (by
      cases h
      apply AlgHom.ext
      intro x
      rfl)
    (by
      cases h
      apply AlgHom.ext
      intro x
      change TensorProduct.map
        (AlgEquiv.cast (A := fun J : G.ClosedSubgroup => J.toAffineGroup.Coord)
          rfl).toLinearMap
        (AlgEquiv.cast (A := fun J : G.ClosedSubgroup => J.toAffineGroup.Coord)
          rfl).toLinearMap
          (Coalgebra.comul (R := R) x) = Coalgebra.comul (R := R) x
      induction Coalgebra.comul (R := R) x using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul a b => rfl
      | add a b ha hb => simpa only [map_add] using! congrArg₂ (.+.) ha hb)

/- The inverse algebra comparison is a bialgebra homomorphism: on the ambient
base change it is the tensor product of the identity with the quotient
bialgebra map. -/
noncomputable def baseChangeQuotBackwardBialgHom :
    (H.baseChange S).toAffineGroup.Coord →ₐc[S]
      (H.toAffineGroup.baseChange S).Coord :=
  BialgHom.ofAlgHom (baseChangeQuotBackward H S)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      let F : (G.baseChange S).Coord →ₐc[S]
          (H.toAffineGroup.baseChange S).Coord :=
        Bialgebra.TensorProduct.map (BialgHom.id S S) H.ideal.mkBialgHom
      let Q : (G.baseChange S).Coord →ₐc[S]
          (H.baseChange S).toAffineGroup.Coord :=
        (H.baseChange S).ideal.mkBialgHom
      change Coalgebra.counit (R := S) (F y) =
        Coalgebra.counit (R := S) (Q y)
      exact (CoalgHomClass.counit_comp_apply F y).trans
        (CoalgHomClass.counit_comp_apply Q y).symm)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      let F : (G.baseChange S).Coord →ₐc[S]
          (H.toAffineGroup.baseChange S).Coord :=
        Bialgebra.TensorProduct.map (BialgHom.id S S) H.ideal.mkBialgHom
      let Q : (G.baseChange S).Coord →ₐc[S]
          (H.baseChange S).toAffineGroup.Coord :=
        (H.baseChange S).ideal.mkBialgHom
      let back : (H.baseChange S).toAffineGroup.Coord →ₗ[S]
          (H.toAffineGroup.baseChange S).Coord :=
        (baseChangeQuotBackward H S).toLinearMap
      let qlin : (G.baseChange S).Coord →ₗ[S]
          (H.baseChange S).toAffineGroup.Coord :=
        Q.toCoalgHom.toLinearMap
      let flin : (G.baseChange S).Coord →ₗ[S]
          (H.toAffineGroup.baseChange S).Coord :=
        F.toCoalgHom.toLinearMap
      have hF := CoalgHomClass.map_comp_comul_apply F y
      have hQ := CoalgHomClass.map_comp_comul_apply Q y
      simp only [AlgHom.comp_apply]
      change TensorProduct.map back back (Coalgebra.comul (R := S) (Q y)) =
        Coalgebra.comul (R := S) (F y)
      rw [← hQ, ← hF]
      induction Coalgebra.comul (R := S) y using TensorProduct.induction_on with
      | zero =>
          change TensorProduct.map back back (TensorProduct.map qlin qlin 0) =
            TensorProduct.map flin flin 0
          rw [(TensorProduct.map qlin qlin).map_zero,
            (TensorProduct.map back back).map_zero,
            (TensorProduct.map flin flin).map_zero]
      | tmul a b => rfl
      | add x y hx hy => simp only [map_add]; rw [hx, hy])

/- The algebra comparison between base change and quotient is compatible with
the quotient Hopf structures. -/
noncomputable def baseChangeQuotBialgEquiv :
    (H.toAffineGroup.baseChange S).Coord ≃ₐc[S]
      (H.baseChange S).toAffineGroup.Coord :=
  (BialgEquiv.ofAlgEquiv (baseChangeQuotAlgEquiv H S).symm
    (by
      apply AlgHom.ext
      intro x
      exact CoalgHomClass.counit_comp_apply
        (baseChangeQuotBackwardBialgHom H S) x)
    (by
      apply AlgHom.ext
      intro x
      exact CoalgHomClass.map_comp_comul_apply
        (baseChangeQuotBackwardBialgHom H S) x)).symm

/- A transported quotient restriction, after scalar extension, is a genuine
bialgebra homomorphism. -/
noncomputable def quotientScalarExtensionBialgHom
    {G' : AffineGroupHopf.{u₂, w₂} S}
    (e : (H.baseChange S).toAffineGroup.Coord ≃ₐc[S] G'.Coord) :
    (H.toAffineGroup.baseChange S).Coord →ₐc[S] G'.Coord :=
  e.toBialgHom.comp (baseChangeQuotBialgEquiv H S).toBialgHom

@[simp]
theorem quotientScalarExtensionBialgHom_one_tmul
    {G' : AffineGroupHopf.{u₂, w₂} S}
    (e : (H.baseChange S).toAffineGroup.Coord ≃ₐc[S] G'.Coord)
    (a : H.toAffineGroup.Coord) :
    quotientScalarExtensionBialgHom H S e ((1 : S) ⊗ₜ[R] a) =
      e ((quotToBaseChangeQuot H S) a) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  change e (baseChangeQuotForward H S
      ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk H.ideal.toIdeal b)) = _
  rw [baseChangeQuotForward_tmul]
  rfl

/- The bialgebra scalar extension agrees with the plain algebra version of the
same comparison: this is the kernel-friendly bridge between
`quotientScalarExtensionBialgHom` and `quotientScalarExtensionHom`, and it
avoids unfolding either construction at a concrete diagram. -/
theorem quotientScalarExtensionBialgHom_one_tmul_eq_hom
    {G' : AffineGroupHopf.{u₂, w₂} S}
    (e : (H.baseChange S).toAffineGroup.Coord ≃ₐc[S] G'.Coord)
    (e' : (H.baseChange S).toAffineGroup.Coord ≃ₐ[S] G'.Coord)
    (he : ∀ x, e' x = e x) (a : H.toAffineGroup.Coord) :
    quotientScalarExtensionBialgHom H S e ((1 : S) ⊗ₜ[R] a) =
      quotientScalarExtensionHom H S e' a :=
  (quotientScalarExtensionBialgHom_one_tmul H S e a).trans (he _).symm

/- Transport of a closed subgroup along an ambient bialgebra equivalence
identifies its quotient coordinate Hopf algebra, not only its affine scheme. -/
noncomputable def transportQuotientBialgEquiv
    {G' : AffineGroupHopf.{u, w} R} (e : G.Coord ≃ₐc[R] G'.Coord) :
    H.toAffineGroup.Coord ≃ₐc[R] (H.transport e).toAffineGroup.Coord :=
  BialgEquiv.ofAlgEquiv (transportQuotientEquiv e H)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact CoalgHomClass.counit_comp_apply e.toBialgHom a)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      let F : G.Coord →ₐc[R] G'.Coord := e.toBialgHom
      let Q : G.Coord →ₐc[R] H.toAffineGroup.Coord := H.ideal.mkBialgHom
      let Q' : G'.Coord →ₐc[R] (H.transport e).toAffineGroup.Coord :=
        (H.transport e).ideal.mkBialgHom
      let t : H.toAffineGroup.Coord →ₗ[R]
          (H.transport e).toAffineGroup.Coord :=
        (transportQuotientEquiv e H).toLinearMap
      let qlin : G.Coord →ₗ[R] H.toAffineGroup.Coord :=
        Q.toCoalgHom.toLinearMap
      let qlin' : G'.Coord →ₗ[R] (H.transport e).toAffineGroup.Coord :=
        Q'.toCoalgHom.toLinearMap
      let flin : G.Coord →ₗ[R] G'.Coord := F.toCoalgHom.toLinearMap
      have hQ := CoalgHomClass.map_comp_comul_apply Q a
      have hF := CoalgHomClass.map_comp_comul_apply F a
      have hQ' := CoalgHomClass.map_comp_comul_apply Q' (F a)
      change TensorProduct.map t t (Coalgebra.comul (R := R) (Q a)) =
        Coalgebra.comul (R := R) (Q' (F a))
      rw [← hQ, ← hQ', ← hF]
      induction Coalgebra.comul (R := R) a using TensorProduct.induction_on with
      | zero =>
          change TensorProduct.map t t (TensorProduct.map qlin qlin 0) =
            TensorProduct.map qlin' qlin' (TensorProduct.map flin flin 0)
          rw [(TensorProduct.map qlin qlin).map_zero,
            (TensorProduct.map t t).map_zero,
            (TensorProduct.map flin flin).map_zero,
            (TensorProduct.map qlin' qlin').map_zero]
      | tmul a b => rfl
      | add x y hx hy => simp only [map_add]; rw [hx, hy])

end AffineGroupHopf.ClosedSubgroup

namespace ScalarExtensionAlgHom

variable {R : Type u} {S : Type u₂} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra S B] (baseMap : R →+* S)

/- The canonical map on tensor squares associated to a cross-base algebra
homomorphism. -/
noncomputable def tensorMap
    (f : ScalarExtensionAlgHom R S A B baseMap) :
    ScalarExtensionAlgHom R S (A ⊗[R] A) (B ⊗[S] B) baseMap :=
  CrossBaseTensorDescent.tensorEvaluation
    (J := Unit) (fun _ : Unit ↦ S) (fun _ : Unit ↦ B) A
      (fun _ : Unit ↦ baseMap) (fun _ : Unit ↦ f) ()

@[simp]
theorem tensorMap_tmul
    (f : ScalarExtensionAlgHom R S A B baseMap) (a b : A) :
    f.tensorMap baseMap (a ⊗ₜ[R] b) = f a ⊗ₜ[S] f b :=
  CrossBaseTensorDescent.tensorEvaluation_tmul
    (J := Unit) (fun _ : Unit ↦ S) (fun _ : Unit ↦ B) A
      (fun _ : Unit ↦ baseMap) (fun _ : Unit ↦ f) () a b

end ScalarExtensionAlgHom

namespace ScalarExtensionAlgHom

variable {R : Type u} {S : Type u₂} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R S] [Bialgebra R A] [Bialgebra S B]
variable (baseMap : R →+* S)

/- If the scalar extension of a cross-base map is a bialgebra homomorphism,
the original map intertwines comultiplication with the canonical native
tensor-square map. -/
theorem tensorMap_comul_of_baseChange_bialgHom
    (f : ScalarExtensionAlgHom R S A B baseMap)
    (F : (S ⊗[R] A) →ₐc[S] B)
    (hF : ∀ a : A, F ((1 : S) ⊗ₜ[R] a) = f a) (a : A) :
    f.tensorMap baseMap (Coalgebra.comul (R := R) a) =
      Coalgebra.comul (R := S) (f a) := by
  have hcomul := CoalgHomClass.map_comp_comul_apply F ((1 : S) ⊗ₜ[R] a)
  rw [hF] at hcomul
  rw [← hcomul]
  rw [TensorProduct.comul_tmul]
  have hone : Coalgebra.comul (R := S) (1 : S) =
      (1 : S) ⊗ₜ[S] (1 : S) := by simp
  rw [hone]
  induction Coalgebra.comul (R := R) a using TensorProduct.induction_on with
  | zero =>
      rw [(f.tensorMap baseMap).toRingHom.map_zero,
        TensorProduct.tmul_zero]
      let C := TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
        R S R S S S A A
      change 0 = TensorProduct.map F.toCoalgHom.toLinearMap
        F.toCoalgHom.toLinearMap (C 0)
      rw [C.map_zero,
        (TensorProduct.map F.toCoalgHom.toLinearMap
          F.toCoalgHom.toLinearMap).map_zero]
  | tmul x y =>
      simp [tensorMap_tmul, hF]
  | add x y hx hy =>
      rw [map_add, TensorProduct.tmul_add, map_add, map_add, hx, hy]

/- Counit compatibility is likewise forced by the bialgebra map on scalar
extension. -/
theorem counit_of_baseChange_bialgHom
    (f : ScalarExtensionAlgHom R S A B baseMap)
    (F : (S ⊗[R] A) →ₐc[S] B)
    (hF : ∀ a : A, F ((1 : S) ⊗ₜ[R] a) = f a) (a : A) :
    Coalgebra.counit (R := S) (f a) =
      algebraMap R S (Coalgebra.counit (R := R) a) := by
  rw [← hF]
  exact (CoalgHomClass.counit_comp_apply F ((1 : S) ⊗ₜ[R] a)).trans
    (by rw [TensorProduct.counit_tmul]; simp [Algebra.smul_def])

end ScalarExtensionAlgHom

namespace ScalarExtensionAlgHom

variable {R : Type u} {S : Type u₂} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R S] [HopfAlgebra R A] [HopfAlgebra S B]
variable (baseMap : R →+* S)

/- Antipode compatibility is also forced by the bialgebra map on scalar
extension: a bialgebra homomorphism of Hopf algebras commutes with the
antipodes, and the base-change antipode is the antipode on the second factor. -/
theorem antipode_of_baseChange_bialgHom
    (f : ScalarExtensionAlgHom R S A B baseMap)
    (F : (S ⊗[R] A) →ₐc[S] B)
    (hF : ∀ a : A, F ((1 : S) ⊗ₜ[R] a) = f a) (a : A) :
    f (HopfAlgebra.antipode R a) = HopfAlgebra.antipode S (f a) := by
  have h := LinearMap.congr_fun (bialgHom_comp_antipode F) ((1 : S) ⊗ₜ[R] a)
  simp only [LinearMap.comp_apply] at h
  have hten : HopfAlgebra.antipode S ((1 : S) ⊗ₜ[R] a)
      = (1 : S) ⊗ₜ[R] HopfAlgebra.antipode R a := by
    rw [TensorProduct.antipode_def]
    simp
  rw [hten] at h
  have h2 : F ((1 : S) ⊗ₜ[R] HopfAlgebra.antipode R a)
      = HopfAlgebra.antipode S (F ((1 : S) ⊗ₜ[R] a)) := h
  rw [hF, hF] at h2
  exact h2

end ScalarExtensionAlgHom

end VasiuICM

#print axioms VasiuICM.AffineGroupHopf.ClosedSubgroup.baseChangeQuotBialgEquiv

#print axioms VasiuICM.AffineGroupHopf.ClosedSubgroup.transportQuotientBialgEquiv

#print axioms VasiuICM.ScalarExtensionAlgHom.tensorMap_comul_of_baseChange_bialgHom

#print axioms VasiuICM.ScalarExtensionAlgHom.counit_of_baseChange_bialgHom

#print axioms VasiuICM.ScalarExtensionAlgHom.antipode_of_baseChange_bialgHom
