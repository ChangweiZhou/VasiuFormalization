import RequestProject.Reuse.NormalOriginalSourceTensorOperators

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type*) (t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)
  (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))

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

example (v : P) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorFrobenius A B f l t P e τ θB U (ringHomTensorTmul A B f P 1 v) =
      ringHomTensorTmul A B f P 1 (F v) :=
  normalOriginalSourceTensorFrobenius_tmul_one (A := A) (B := B) (f := f) (I := I) (J := J) (l := l) (t := t) (P := P) (Q := Q) (e := e) (hQ := hQ) (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := θB) (U := U) (σ := σ) (δA := δA) (θA := θA) (iMap := iMap) (hi := hi) (hσ := hσ) (hδ := hδ) (hθ := hθ) (D := D) (F := F) (heD := heD) (heF := heF) v

example (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
      ringHomTensorTmul A B f P 1 (D q) :=
  normalOriginalSourceTensorDivided_generator (A := A) (B := B) (f := f) (I := I) (J := J) (l := l) (t := t) (P := P) (Q := Q) (e := e) (hQ := hQ) (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := θB) (U := U) (σ := σ) (δA := δA) (θA := θA) (iMap := iMap) (hi := hi) (hσ := hσ) (hδ := hδ) (hθ := hθ) (D := D) (F := F) (heD := heD) (heF := heF) q

example (b : B) (v : P) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorFrobenius A B f l t P e τ θB U (ringHomTensorTmul A B f P b v) =
      τ b • ringHomTensorTmul A B f P 1 (F v) :=
  normalOriginalSourceTensorFrobenius_tmul (A := A) (B := B) (f := f) (I := I) (J := J) (l := l) (t := t) (P := P) (Q := Q) (e := e) (hQ := hQ) (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := θB) (U := U) (σ := σ) (δA := δA) (θA := θA) (iMap := iMap) (hi := hi) (hσ := hσ) (hδ := hδ) (hθ := hθ) (D := D) (F := F) (heD := heD) (heF := heF) b v

example (b : B) (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U (b • normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
      τ b • ringHomTensorTmul A B f P 1 (D q) :=
  normalOriginalSourceTensorDivided_smul_generator (A := A) (B := B) (f := f) (I := I) (J := J) (l := l) (t := t) (P := P) (Q := Q) (e := e) (hQ := hQ) (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := θB) (U := U) (σ := σ) (δA := δA) (θA := θA) (iMap := iMap) (hi := hi) (hσ := hσ) (hδ := hδ) (hθ := hθ) (D := D) (F := F) (heD := heD) (heF := heF) b q

end VasiuICM
