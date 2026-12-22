import RequestProject.Reuse.NormalOriginalSourceTensorHodge
import RequestProject.Reuse.NormalOriginalSourceSquares
import RequestProject.Reuse.IdealNormalCanonicalReductionSquares

noncomputable section
namespace VasiuICM
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)
  (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))

def normalOriginalSourceTensorHodgeGenerator (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  exact ⟨ringHomTensorTmul A B f P 1 (q:P),
    ⟨ringHomTensorTmul A B f Q 1 q, rfl⟩⟩


def normalOriginalSourceTensorFrobenius :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    ringHomTensorCarrier A B f P →ₛₗ[τ] ringHomTensorCarrier A B f P := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f P
  exact (normalOriginalSourceBaseChange A B f l t P e).symm.toLinearMap.comp
    ((idealNormalFrobenius B τ θB l t (finiteCoordinateAutomorphismReduction A B f l t U)).comp
      (normalOriginalSourceBaseChange A B f l t P e).toLinearMap)


def normalOriginalSourceTensorDivided :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₛₗ[τ] ringHomTensorCarrier A B f P := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  exact (normalOriginalSourceBaseChange A B f l t P e).symm.toLinearMap.comp
    ((idealNormalSubmoduleDivided B J τ δB l t (finiteCoordinateAutomorphismReduction A B f l t U)).comp
      (normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf).toLinearMap)

variable (σ : A →+* A) (δA : I →ₛₗ[σ] A) (θA : A)
  (iMap : I → J) (hi : ∀ a : I, (iMap a : B) = f (a:A))
  (hσ : ∀ a, f (σ a) = τ (f a))
  (hδ : ∀ a : I, f (δA a) = δB (iMap a)) (hθ : f θA = θB)
  (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
  (heD : ∀ q : LinearMap.range (idealNormalInclusion A I l t),
    e (idealNormalSubmoduleDivided A I σ δA l t U q) =
      D (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q))
  (heF : ∀ v : (l → A) × (t → A),
    e (idealNormalFrobenius A σ θA l t U v) = F (e v))

include hQ hIJ hf hi hσ hδ hθ heD heF

theorem normalOriginalSourceTensorFrobenius_tmul_one (v : P) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorFrobenius A B f l t P e τ θB U (ringHomTensorTmul A B f P 1 v) =
      ringHomTensorTmul A B f P 1 (F v) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  apply (normalOriginalSourceBaseChange A B f l t P e).injective
  simp only [normalOriginalSourceTensorFrobenius, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [normalOriginalSourceBaseChange_tmul,
    normalOriginalSourceBaseChange_tmul, one_smul, one_smul]
  exact (normalOriginalSource_frobenius_square A B f l t P e σ τ
    (idealNormalFrobenius A σ θA l t U)
    (idealNormalFrobenius B τ θB l t (finiteCoordinateAutomorphismReduction A B f l t U)) F heF
    (idealNormalCanonicalReduction_frobenius A B f σ τ l t θA θB hσ hθ U) v).symm


theorem normalOriginalSourceTensorDivided_generator (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
      ringHomTensorTmul A B f P 1 (D q) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  apply (normalOriginalSourceBaseChange A B f l t P e).injective
  simp only [normalOriginalSourceTensorDivided, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    normalOriginalSourceTensorHodgeGenerator]
  rw [normalOriginalSourceTensorHodgeEquiv_tmul_one,
    normalOriginalSourceBaseChange_tmul, one_smul]
  exact (normalOriginalSource_divided_square A B f I J l t P Q e hQ hIJ σ τ
    (idealNormalSubmoduleDivided A I σ δA l t U)
    (idealNormalSubmoduleDivided B J τ δB l t (finiteCoordinateAutomorphismReduction A B f l t U)) D heD
    (idealNormalCanonicalReduction_divided A B f I J σ τ δA δB l t
      hIJ iMap hi hσ hδ U) q).symm


theorem normalOriginalSourceTensorFrobenius_tmul (b : B) (v : P) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorFrobenius A B f l t P e τ θB U (ringHomTensorTmul A B f P b v) =
      τ b • ringHomTensorTmul A B f P 1 (F v) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  have ht : ringHomTensorTmul A B f P b v =
      b • ringHomTensorTmul A B f P 1 v := by
    simpa only [mul_one] using! (ringHomTensorTarget_smul A B f P b 1 v).symm
  rw [ht, LinearMap.map_smulₛₗ]
  rw [normalOriginalSourceTensorFrobenius_tmul_one (A := A) (B := B) (f := f) (I := I) (J := J) (l := l) (t := t) (P := P) (Q := Q) (e := e) (hQ := hQ) (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := θB) (U := U) (σ := σ) (δA := δA) (θA := θA) (iMap := iMap) (hi := hi) (hσ := hσ) (hδ := hδ) (hθ := hθ) (D := D) (F := F) (heD := heD) (heF := heF)]


theorem normalOriginalSourceTensorDivided_smul_generator (b : B) (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U (b • normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
      τ b • ringHomTensorTmul A B f P 1 (D q) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  rw [LinearMap.map_smulₛₗ]
  rw [normalOriginalSourceTensorDivided_generator (A := A) (B := B) (f := f) (I := I) (J := J) (l := l) (t := t) (P := P) (Q := Q) (e := e) (hQ := hQ) (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := θB) (U := U) (σ := σ) (δA := δA) (θA := θA) (iMap := iMap) (hi := hi) (hσ := hσ) (hδ := hδ) (hθ := hθ) (D := D) (F := F) (heD := heD) (heF := heF)]

end VasiuICM
