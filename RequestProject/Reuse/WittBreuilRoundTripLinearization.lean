import RequestProject.Reuse.WittFinTwoBreuilRangeNormalOperators
import RequestProject.Reuse.PrincipalIdealNormalOperatorAdapter
import RequestProject.Reuse.PrincipalNormalRepresentationInverse
import RequestProject.Reuse.WittPrincipalNormalFrobenius
import RequestProject.Reuse.RingHomTensorSemilinearExt
import Mathlib.LinearAlgebra.Basis.Prod

/-! UNCOMPILED actual recovered-operator linearization square, not raw carrier equality. -/
noncomputable section
namespace VasiuICM
universe uK uQ uI

theorem wittBreuil_exists_roundTripLinearization :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q : Type uQ) [AddCommGroup Q] [Module S Q]
      (ι : Type uI) (b : Module.Basis ι S Q) [Finite ι],
    letI := ringHomTensorAddCommGroup S S σ Q
    letI := ringHomTensorTargetModule S S σ Q
    ∀ (φ : Q →ₗ[S] ringHomTensorCarrier S S σ Q)
      (ht : Module.IsTorsionBy S (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) E),
    ∃ r s : ℕ,
    ∃ e : ((Fin r → S) × (Fin s → S)) ≃ₗ[S] ringHomTensorCarrier S S σ Q,
    ∃ U : ((Fin r → S) × (Fin s → S)) ≃ₗ[S] ((Fin r → S) × (Fin s → S)),
    ∃ O : PrincipalNormalOperators S (Fin r → S) (Fin s → S) E σ,
    ∃ a : ((Fin r → S) × (Fin s → S)) ≃ₗ[S] Q,
      O.frobenius = idealNormalFrobenius S σ (σ E) (Fin r) (Fin s) U ∧
      (∀ q, O.divided q = idealNormalSubmoduleDivided S (Ideal.span {E}) σ
        (wittFinTwoDividedFrobenius p k) (Fin r) (Fin s) U
        (principalIdealNormalHodgeEquiv S (Fin r) (Fin s) E q)) ∧
      (∀ v, φ (a v) = e (principalNormalMap S (Fin r → S) (Fin s → S) E v)) ∧
      (letI := ringHomTensorAddCommGroup S S σ ((Fin r → S) × (Fin s → S));
       letI := ringHomTensorTargetModule S S σ ((Fin r → S) × (Fin s → S));
       let bV := (Pi.basisFun S (Fin r)).prod (Pi.basisFun S (Fin s));
       let Ulin := principalNormalRepresentationLinearEquiv S (Fin r → S) (Fin s → S) E σ
         (wittPrincipalNormal_regular p k (Fin s → S)) O bV;
       e.toLinearMap.comp Ulin.toLinearMap =
         ringHomTensorMap S S σ ((Fin r → S) × (Fin s → S)) Q a.toLinearMap) := by
  intro p _ k _ _ _ S E σ Q _ _ ι b _
  letI := ringHomTensorAddCommGroup S S σ Q
  letI := ringHomTensorTargetModule S S σ Q
  intro φ ht
  let P := ringHomTensorCarrier S S σ Q
  letI : IsDomain S := wittFinTwo_isDomain p k
  obtain ⟨ψ,D,F,hDread,hFread,hact,hspan,hIP,hmod,r,s,e,hc,U,hDU,hFU⟩ :=
    wittFinTwoBreuil_exists_rangeNormalOperators p k Q ι b φ ht
  obtain ⟨hinj, rest⟩ := breuilCokernel_existsUnique_reversePair S Q ι b E
    (wittFinTwoRelation_ne_zero p k) σ φ (fun z => ht (x := z))
  let V := ((Fin r → S) × (Fin s → S))
  let δ := wittFinTwoDividedFrobenius p k
  let D0 := idealNormalSubmoduleDivided S (Ideal.span {E}) σ δ (Fin r) (Fin s) U
  let F0 := idealNormalFrobenius S σ (σ E) (Fin r) (Fin s) U
  have ha := idealNormalSubmoduleDivided_ideal_action S (Ideal.span {E}) σ δ (σ E)
    (Fin r) (Fin s) (wittFinTwoDividedFrobenius_relation p k) U
  have hd := idealNormalSubmoduleDivided_span S (Ideal.span {E}) σ δ (Fin r) (Fin s)
    (principalIdealGenerator S E) (wittFinTwoDividedFrobenius_generator p k) U
  let O := principalOperatorsOfIdealNormal S (Fin r) (Fin s) E σ δ D0 F0
    (wittFinTwoDividedFrobenius_generator p k) ha hd
  let hreg := wittPrincipalNormal_regular p k (Fin s → S)
  let coord := principalNormalCoordinateEquiv S (Fin r → S) (Fin s → S) E hreg
  let hodge := principalIdealNormalHodgeEquiv S (Fin r) (Fin s) E
  let native := normalCoordinateSubmoduleEquiv S P (Ideal.span {E}) (Fin r) (Fin s)
    (LinearMap.range φ) e hc
  let c : V ≃ₗ[S] LinearMap.range φ := (coord.trans hodge).trans native
  let rφ : Q ≃ₗ[S] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  let a : V ≃ₗ[S] Q := c.trans rφ.symm
  have hca (v : V) : φ.rangeRestrict (a v) = c v := by
    change rφ (rφ.symm (c v)) = c v
    exact rφ.apply_symm_apply (c v)
  have hread (v : V) : φ (a v) = e (principalNormalMap S (Fin r → S) (Fin s → S) E v) := by
    exact congrArg Subtype.val (hca v)
  refine ⟨r,s,e,U,O,a,rfl,?_,hread,?_⟩
  · intro q
    rfl
  · letI := ringHomTensorAddCommGroup S S σ V
    letI := ringHomTensorTargetModule S S σ V
    let bV := (Pi.basisFun S (Fin r)).prod (Pi.basisFun S (Fin s))
    let Ulin := principalNormalRepresentationLinearEquiv S (Fin r → S) (Fin s → S) E σ hreg O bV
    change e.toLinearMap.comp Ulin.toLinearMap = ringHomTensorMap S S σ V Q a.toLinearMap
    apply ringHomTensorSemilinear_ext_tmul_one S S σ V P (RingHom.id S)
    intro v
    change e (Ulin (ringHomTensorTmul S S σ V 1 v)) =
      ringHomTensorMap S S σ V Q a.toLinearMap (ringHomTensorTmul S S σ V 1 v)
    rw [principalNormalRepresentationLinearEquiv_tmul, one_smul, ringHomTensorMap_tmul]
    change e (D0 (hodge (coord v))) = ringHomTensorTmul S S σ Q 1 (a v)
    rw [hDU]
    change D (c v) = ringHomTensorTmul S S σ Q 1 (a v)
    rw [← hca v, hDread]

end VasiuICM
#print axioms VasiuICM.wittBreuil_exists_roundTripLinearization
