import RequestProject.Reuse.IdealCoefficientHodgeCoordinates

noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uL uT uP
variable (R : Type uR) [CommRing R]
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (t → R)) ≃ₗ[R] P)
  (S : Type uS) [CommRing S] (f : R →+* S) (K : Ideal S)
  (I : Ideal R) (J : Ideal S) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l t))
  (hIJ : I ≤ Ideal.comap f J)

include hQ hIJ in
/-- Relative Hodge additive induction for arbitrary coefficient ideals, with no split map or Q-flatness. -/
theorem idealCoefficientHodge_induction :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    letI := ringHomTensorAddCommGroup R S f Q;
    letI := ringHomTensorTargetModule R S f Q;
    letI := ringHomTensorAddCommGroup R S f P;
    letI := ringHomTensorTargetModule R S f P;
    ∀ (H : K ⊗[R] P → Prop), H 0 →
      (∀ x y, H x → H y → H (x + y)) →
      (∀ (k : K) (q : Q), H (k ⊗ₜ[R] (q : P))) →
      (∀ (k : K) (x : P), (k : S) ∈ J → H (k ⊗ₜ[R] x)) →
      ∀ y : K ⊗[R] P,
        idealCoefficientTensorInclusion R P S f K y ∈
          (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔
            J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) → H y := by
  classical
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  intro H hzero hadd hq hj y hy
  let c := normalCoefficientTensorEquiv R K l t P e y
  have hc : ∀ b : t, (c.2 b : S) ∈ J :=
    (idealCoefficientTensor_hodge_mem R l t P e S f K I J Q hQ hIJ y).mp hy
  have hdecomp : y =
      (∑ a : l, c.1 a ⊗ₜ[R] e (Pi.single a 1, 0)) +
      (∑ b : t, c.2 b ⊗ₜ[R] e (0, Pi.single b 1)) := by
    apply (normalCoefficientTensorEquiv R K l t P e).injective
    rw [map_add, map_sum, map_sum]
    let vl : l → ((l → K) × (t → K)) := fun a =>
      normalCoefficientTensorEquiv R K l t P e (c.1 a ⊗ₜ[R] e (Pi.single a 1, 0))
    let vt : t → ((l → K) × (t → K)) := fun b =>
      normalCoefficientTensorEquiv R K l t P e (c.2 b ⊗ₜ[R] e (0, Pi.single b 1))
    change c = (∑ a, vl a) + (∑ b, vt b)
    apply Prod.ext
    · funext a
      have hl : (∑ a, vl a).1 = ∑ a, (vl a).1 :=
        map_sum (LinearMap.fst R (l → K) (t → K)) vl Finset.univ
      have hr : (∑ b, vt b).1 = ∑ b, (vt b).1 :=
        map_sum (LinearMap.fst R (l → K) (t → K)) vt Finset.univ
      change c.1 a = (∑ a, vl a).1 a + (∑ b, vt b).1 a
      rw [hl, hr]
      simp [vl, vt, normalCoefficientTensorEquiv_tmul, Pi.single_apply, Finset.sum_apply]
    · funext b
      have hl : (∑ a, vl a).2 = ∑ a, (vl a).2 :=
        map_sum (LinearMap.snd R (l → K) (t → K)) vl Finset.univ
      have hr : (∑ b, vt b).2 = ∑ b, (vt b).2 :=
        map_sum (LinearMap.snd R (l → K) (t → K)) vt Finset.univ
      change c.2 b = (∑ a, vl a).2 b + (∑ b, vt b).2 b
      rw [hl, hr]
      simp [vl, vt, normalCoefficientTensorEquiv_tmul, Pi.single_apply, Finset.sum_apply]
  have hleft (a : l) : e (Pi.single a 1, 0) ∈ Q := by
    change (Pi.single a 1, 0) ∈ Q.comap e.toLinearMap
    rw [hQ]
    apply (idealNormalInclusion_mem_iff R I l t _).mpr
    intro b
    exact I.zero_mem
  have hl : ∀ u : Finset l, H (∑ a ∈ u, c.1 a ⊗ₜ[R] e (Pi.single a 1, 0)) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using! hzero
    | @insert a u ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd _ _ (hq (c.1 a) ⟨e (Pi.single a 1, 0), hleft a⟩) ih
  have hr : ∀ u : Finset t, H (∑ b ∈ u, c.2 b ⊗ₜ[R] e (0, Pi.single b 1)) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using! hzero
    | @insert b u hb ih =>
      rw [Finset.sum_insert hb]
      exact hadd _ _ (hj (c.2 b) (e (0, Pi.single b 1)) (hc b)) ih
  rw [hdecomp]
  exact hadd _ _ (hl Finset.univ) (hr Finset.univ)
end VasiuICM
