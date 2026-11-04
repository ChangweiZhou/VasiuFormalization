import RequestProject.Reuse.WittFiniteTargetWindowNormalOperators
import RequestProject.Reuse.WittFiniteTargetNormalObjectLift
import RequestProject.Reuse.NormalOriginalReductionSquares

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetOriginalWindow_exists_lift"

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P L T : Type*)
  [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P]
  [AddCommGroup L] [Module (wittFiniteTargetRestrictedSubring p k n hn) L]
  [AddCommGroup T] [Module (wittFiniteTargetRestrictedSubring p k n hn) T]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) P]
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "J" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "τ" => wittFiniteTargetFrobenius p k n hn
local notation "F1" => wittFiniteTargetDividedFrobenius p k n hn hp

/-- Original operator/reduction lift from legitimate ordinary normal-decomposition data.
The upstairs automorphism and original ambient/Q reduction maps are produced.
Full normal-window certificates and ambient tensor comparison are separate statements. -/
theorem wittFiniteTargetOriginalWindow_exists_lift
    (Q : Submodule B P) (d : (L × T) ≃ₗ[B] P)
    (hQ : Q = ((⊤ : Submodule B L).prod (J • (⊤ : Submodule B T))).map d.toLinearMap)
    (D : Q →ₛₗ[τ] P) (F : P →ₛₗ[τ] P)
    (hact : ∀ (a : ↥J) (v : P) (q : Q), (q:P) = (a:B) • v → D q = F1 a • F v)
    (hD : Submodule.span B (Set.range D) = ⊤) :
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    ∃ r s : ℕ, ∃ e : ((Fin r → B) × (Fin s → B)) ≃ₗ[B] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J (Fin r) (Fin s)),
      ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      let R := normalCoordinateOriginalReduction A B f (Fin r) (Fin s) P e
      let RQ := normalCoordinateOriginalQReduction A B f I J (Fin r) (Fin s) P Q e hc hIJ
      (∀ q, R (idealNormalSubmoduleDivided A I σ DA (Fin r) (Fin s) U q) = D (RQ q)) ∧
      (∀ v, R (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (R v)) ∧
      Q.comap R = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)) ∧
      Function.Surjective R ∧ Function.Surjective RQ := by
  intro f I hIJ σ DA
  have hnrm := wittFiniteTargetWindow_exists_normalOperators p k n hn hp P L T Q d hQ D F hact hD
  obtain ⟨r,s,e,hc,V,heD,heF⟩ := hnrm
  have hlift := wittFiniteTargetNormal_exists_object_lift p k n hn hp (Fin r) (Fin s) V
  obtain ⟨U,hUV,hU,hUD,hUF⟩ := hlift
  refine ⟨r,s,e,hc,U,?_,?_,?_,?_,?_⟩
  · exact normalOriginalReduction_divided_square A B f I J (Fin r) (Fin s) P Q e hc hIJ σ τ
      (idealNormalSubmoduleDivided A I σ DA (Fin r) (Fin s) U)
      (idealNormalSubmoduleDivided B J τ F1 (Fin r) (Fin s) V) D hUD heD
  · exact normalOriginalReduction_frobenius_square A B f (Fin r) (Fin s) P e σ τ
      (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U)
      (idealNormalFrobenius B τ (p:B) (Fin r) (Fin s) V) F hUF heF
  · exact normalCoordinateOriginalReduction_preimage A B f I J (Fin r) (Fin s) P Q e hc hIJ
  · exact normalCoordinateOriginalReduction_surjective A B f (Fin r) (Fin s) P e
      (wittFiniteTargetStepMap_surjective p k n hn)
  · exact normalCoordinateOriginalQReduction_surjective A B f I J (Fin r) (Fin s) P Q e hc hIJ
      (wittFiniteTargetStepMap_surjective p k n hn)
end VasiuICM
