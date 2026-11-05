import RequestProject.Reuse.NormalOriginalSourceBaseChange
import RequestProject.Reuse.IdealNormalIdealEnlargement

/-! Enlarged Hodge scalar extension along arbitrary ideal-preserving ring maps. -/
noncomputable section
universe uA uB uL uT uP
namespace VasiuICM
open TensorProduct
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J)

include hQ hIJ in
/-- The mapped tensor image must be enlarged by the target ideal; no surjectivity is required. -/
theorem normalTensorEnlargedHodge_image :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)).map
        (normalOriginalSourceBaseChange A B f l t P e).toLinearMap ⊔
      J • (⊤ : Submodule B ((l → B) × (t → B))) =
        LinearMap.range (idealNormalInclusion B J l t) := by
  classical
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  let R := (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)).map
    (normalOriginalSourceBaseChange A B f l t P e).toLinearMap
  have hupper : R ≤ LinearMap.range (idealNormalInclusion B J l t) := by
    intro v hv
    rcases Submodule.mem_map.mp hv with ⟨x, hx, hxe⟩
    rcases hx with ⟨z, rfl⟩
    subst v
    clear hv
    letI := f.toAlgebra
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul b q =>
      change normalOriginalSourceBaseChange A B f l t P e
        (ringHomTensorMap A B f Q P Q.subtype (ringHomTensorTmul A B f Q b q)) ∈ _
      rw [ringHomTensorMap_tmul, normalOriginalSourceBaseChange_tmul]
      apply Submodule.smul_mem _ b
      apply (idealNormalInclusion_mem_iff B J l t _).mpr
      have hq : e.symm (q : P) ∈ LinearMap.range (idealNormalInclusion A I l t) := by
        rw [← hQ]
        change e (e.symm (q : P)) ∈ Q
        rw [e.apply_symm_apply]
        exact q.property
      intro j
      exact hIJ ((idealNormalInclusion_mem_iff A I l t _).mp hq j)
    | add z w hz hw =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hz hw
  have hleft : ∀ u : l → B, (u, (0 : t → B)) ∈ R := by
    intro u
    have hb : ∀ i : l, ((Pi.single i (1 : B) : l → B), (0 : t → B)) ∈ R := by
      intro i
      let v : (l → A) × (t → A) := (Pi.single i 1, 0)
      have hv : e v ∈ Q := by
        change v ∈ Q.comap e.toLinearMap
        rw [hQ]
        apply (idealNormalInclusion_mem_iff A I l t v).mpr
        intro j
        exact I.zero_mem
      let q : Q := ⟨e v, hv⟩
      apply Submodule.mem_map.mpr
      refine ⟨ringHomTensorTmul A B f P 1 (q : P), ?_, ?_⟩
      · exact ⟨ringHomTensorTmul A B f Q 1 q, rfl⟩
      · change normalOriginalSourceBaseChange A B f l t P e
          (ringHomTensorTmul A B f P 1 (q : P)) =
            ((Pi.single i (1 : B) : l → B), (0 : t → B))
        rw [normalOriginalSourceBaseChange_tmul, one_smul]
        change finiteCoordinateReduction A B f l t (e.symm (e v)) = _
        rw [e.symm_apply_apply]
        apply Prod.ext <;> funext j
        · by_cases h : j = i
          · subst j; simp [v, finiteCoordinateReduction]
          · simp [v, finiteCoordinateReduction, Pi.single_apply, h, Ne.symm h]
        · simp [v, finiteCoordinateReduction]
    have he : (u, (0 : t → B)) =
        ∑ i : l, u i • ((Pi.single i (1 : B) : l → B), (0 : t → B)) := by
      apply Prod.ext
      · change u = (∑ i : l, u i • ((Pi.single i (1 : B) : l → B), (0 : t → B))).1
        have hh := map_sum (LinearMap.fst B (l → B) (t → B))
          (fun i : l => u i • ((Pi.single i (1 : B) : l → B), (0 : t → B))) Finset.univ
        change (∑ i : l, u i • ((Pi.single i (1 : B) : l → B), (0 : t → B))).1 =
          ∑ i : l, (u i • ((Pi.single i (1 : B) : l → B), (0 : t → B))).1 at hh
        rw [hh]
        funext j
        simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      · change 0 = (∑ i : l, u i • ((Pi.single i (1 : B) : l → B), (0 : t → B))).2
        have hh := map_sum (LinearMap.snd B (l → B) (t → B))
          (fun i : l => u i • ((Pi.single i (1 : B) : l → B), (0 : t → B))) Finset.univ
        change (∑ i : l, u i • ((Pi.single i (1 : B) : l → B), (0 : t → B))).2 =
          ∑ i : l, (u i • ((Pi.single i (1 : B) : l → B), (0 : t → B))).2 at hh
        rw [hh]
        simp
    rw [he]
    exact Submodule.sum_mem R (fun i _ => R.smul_mem (u i) (hb i))
  have hlower : LinearMap.range (idealNormalInclusion B (⊥ : Ideal B) l t) ≤ R := by
    intro v hv
    have hv0 : v.2 = 0 := by
      funext j
      exact (idealNormalInclusion_mem_iff B (⊥ : Ideal B) l t v).mp hv j
    change (v.1, v.2) ∈ R
    rw [hv0]
    exact hleft v.1
  change R ⊔ J • ⊤ = _
  apply le_antisymm
  · exact sup_le hupper (idealNormal_ideal_smul_top_le B J l t)
  · rw [← idealNormalIdealEnlargement_sup B (⊥ : Ideal B) J bot_le l t]
    exact sup_le_sup hlower le_rfl

include hQ hIJ in
/-- Literal enlargement in the native tensor carrier, transported by its existing equivalence. -/
theorem normalTensorEnlargedHodge_native :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔
      J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))).map
        (normalOriginalSourceBaseChange A B f l t P e).toLinearMap =
      LinearMap.range (idealNormalInclusion B J l t) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top]
  rw [LinearMap.range_eq_top.mpr (normalOriginalSourceBaseChange A B f l t P e).surjective]
  exact normalTensorEnlargedHodge_image A B f I J l t P Q e hQ hIJ
end VasiuICM
