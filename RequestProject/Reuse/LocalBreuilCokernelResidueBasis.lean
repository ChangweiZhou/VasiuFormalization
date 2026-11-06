import RequestProject.Reuse.BreuilCokernelReversePair
import RequestProject.Reuse.LocalMatrixFactorizationCokernelBasis

/-! UNCOMPILED arbitrary finite-basis native Breuil-map cokernel adapter. -/
noncomputable section
namespace VasiuICM
universe uA uQ uI

theorem localBreuilCokernel_exists_nativeResidueBasis :
    ∀ (A : Type uA) [CommRing A] [IsDomain A] [IsLocalRing A]
      (Q : Type uQ) [AddCommGroup Q] [Module A Q]
      (ι : Type uI) (b : Module.Basis ι A Q) [Finite ι]
      (E : A) (hE : E ∉ (IsLocalRing.maximalIdeal A) ^ 2) (σ : A →+* A),
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (ht : Module.IsTorsionBy A
        (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ) E),
    letI := ht.module
    ∃ r : ℕ,
      Nonempty (Module.Basis (Fin r) (A ⧸ Ideal.span {E})
        (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ)) ∧
      Module.Finite (A ⧸ Ideal.span {E})
        (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ) ∧
      Module.Free (A ⧸ Ideal.span {E})
        (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ) := by
  intro A _ _ _ Q _ _ ι b _ E hE σ
  letI := ringHomTensorAddCommGroup A A σ Q
  letI := ringHomTensorTargetModule A A σ Q
  intro φ ht
  classical
  have hE0 : E ≠ 0 := by
    intro h
    apply hE
    rw [h]
    exact (IsLocalRing.maximalIdeal A ^ 2).zero_mem
  obtain ⟨hinj, ψ, hpair, huniq⟩ := breuilCokernel_existsUnique_reversePair
    A Q ι b E hE0 σ φ (fun z => ht (x := z))
  letI : Fintype ι := Fintype.ofFinite ι
  let n := Fintype.card ι
  let bfin : Module.Basis (Fin n) A Q := b.reindex (Fintype.equivFin ι)
  let eQ : Q ≃ₗ[A] (Fin n → A) := bfin.equivFun
  let eT : ringHomTensorCarrier A A σ Q ≃ₗ[A] (Fin n → A) :=
    (ringHomTensorBasisEquiv A σ Q b).trans eQ
  let f : (Fin n → A) →ₗ[A] (Fin n → A) :=
    (eT.toLinearMap.comp φ).comp eQ.symm.toLinearMap
  let g : (Fin n → A) →ₗ[A] (Fin n → A) :=
    (eQ.toLinearMap.comp ψ).comp eT.symm.toLinearMap
  have hφψ : ∀ z, φ (ψ z) = E • z := fun z => LinearMap.congr_fun hpair.1 z
  have hψφ : ∀ z, ψ (φ z) = E • z := fun z => LinearMap.congr_fun hpair.2 z
  have hfg : f.comp g = E • (LinearMap.id : (Fin n → A) →ₗ[A] (Fin n → A)) := by
    apply LinearMap.ext
    intro v
    change eT (φ (eQ.symm (eQ (ψ (eT.symm v))))) = E • v
    rw [LinearEquiv.symm_apply_apply, hφψ, map_smul, LinearEquiv.apply_symm_apply]
  have hgf : g.comp f = E • (LinearMap.id : (Fin n → A) →ₗ[A] (Fin n → A)) := by
    apply LinearMap.ext
    intro v
    simp only [g, f, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [LinearEquiv.symm_apply_apply, hψφ, map_smul, LinearEquiv.apply_symm_apply]
  let M : Matrix (Fin n) (Fin n) A := LinearMap.toMatrix' f
  let N : Matrix (Fin n) (Fin n) A := LinearMap.toMatrix' g
  have hMN : M * N = E • 1 := by
    change LinearMap.toMatrix' f * LinearMap.toMatrix' g = _
    rw [← LinearMap.toMatrix'_comp, hfg, map_smul, LinearMap.toMatrix'_id]
  have hNM : N * M = E • 1 := by
    change LinearMap.toMatrix' g * LinearMap.toMatrix' f = _
    rw [← LinearMap.toMatrix'_comp, hgf, map_smul, LinearMap.toMatrix'_id]
  have hM : M.mulVecLin = (eT.toLinearMap.comp φ).comp eQ.symm.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact LinearMap.toMatrix'_mulVec f v
  have hmap : (LinearMap.range φ).map eT.toLinearMap = LinearMap.range M.mulVecLin := by
    calc
      (LinearMap.range φ).map eT.toLinearMap = LinearMap.range (eT.toLinearMap.comp φ) :=
        (LinearMap.range_comp φ eT.toLinearMap).symm
      _ = LinearMap.range M.mulVecLin := by
        rw [hM]
        exact (LinearMap.range_comp_of_range_eq_top
          (eT.toLinearMap.comp φ) eQ.symm.range).symm
  let C := Submodule.Quotient.equiv (LinearMap.range φ)
    (LinearMap.range M.mulVecLin) eT hmap
  obtain ⟨r, hrank, ⟨ec⟩⟩ :=
    localMatrixFactorization_exists_cokernelCoordinates A E hE n M N hMN hNM
  let e := C.trans ec
  letI := ht.module
  let ebar : (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ)
      ≃ₗ[A ⧸ Ideal.span {E}] (Fin r → A ⧸ Ideal.span {E}) :=
    { e.toAddEquiv with
      map_smul' := by
        intro a z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change e (a • z) = a • e z
        exact e.map_smul a z }
  let β := (Pi.basisFun (A ⧸ Ideal.span {E}) (Fin r)).map ebar.symm
  exact ⟨r, ⟨β⟩, Module.Finite.of_basis β, Module.Free.of_basis β⟩

end VasiuICM
#print axioms VasiuICM.localBreuilCokernel_exists_nativeResidueBasis
