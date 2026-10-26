import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Tower

/- Coinduced action generalized from the Dinv section of
ChangweiZhou/arithmetic-cohomology@03b36f2e8cb87677f89b0db236195dbfa1380832,
RequestProject/Arith/Codifferent.lean, blob ca553674598f5cbebb2876d8bb6d4109ae02eae6.
Original donor has no separate copyright header. Generalization replaces
target P by an arbitrary P-module M; no action of B on M is required. -/
noncomputable section
namespace VasiuICM

def CoHom (P B M : Type*) [CommRing P] [CommRing B] [Algebra P B]
    [AddCommGroup M] [Module P M] := B →ₗ[P] M

namespace CoHom
variable {P B M : Type*} [CommRing P] [CommRing B] [Algebra P B]
  [AddCommGroup M] [Module P M]
instance : AddCommGroup (CoHom P B M) := inferInstanceAs (AddCommGroup (B →ₗ[P] M))
instance : Module P (CoHom P B M) := inferInstanceAs (Module P (B →ₗ[P] M))
def of (φ : B →ₗ[P] M) : CoHom P B M := φ
def toLin (φ : CoHom P B M) : B →ₗ[P] M := φ
instance : FunLike (CoHom P B M) B M := inferInstanceAs (FunLike (B →ₗ[P] M) B M)
@[simp] lemma of_apply (φ : B →ₗ[P] M) (b : B) : of φ b = φ b := rfl
@[simp] lemma toLin_apply (φ : CoHom P B M) (b : B) : toLin φ b = φ b := rfl
@[ext] lemma ext {φ ψ : CoHom P B M} (h : ∀ b, φ b = ψ b) : φ = ψ := LinearMap.ext h
@[simp] lemma add_apply (φ ψ : CoHom P B M) (b : B) : (φ + ψ) b = φ b + ψ b := rfl
@[simp] lemma zero_apply (b : B) : (0 : CoHom P B M) b = 0 := rfl
@[simp] lemma pSmul_apply (a : P) (φ : CoHom P B M) (b : B) : (a • φ) b = a • φ b := rfl
lemma map_pSmul (φ : CoHom P B M) (a : P) (b : B) : φ (a • b) = a • φ b :=
  (toLin φ).map_smul a b
@[simp] lemma map_add' (φ : CoHom P B M) (b c : B) : φ (b+c) = φ b + φ c :=
  (toLin φ).map_add b c
@[simp] lemma map_zero' (φ : CoHom P B M) : φ 0 = 0 := (toLin φ).map_zero

instance : SMul B (CoHom P B M) where
  smul a φ := of (toLin φ ∘ₗ LinearMap.mulLeft P a)
@[simp] lemma smul_apply (a : B) (φ : CoHom P B M) (b : B) :
    (a • φ) b = φ (a*b) := rfl
instance : Module B (CoHom P B M) where
  one_smul φ := by ext b; simp
  mul_smul a a' φ := by ext b; simp only [smul_apply]; rw [mul_left_comm, mul_assoc]
  smul_zero a := by ext b; simp
  smul_add a φ ψ := by ext b; simp
  add_smul a a' φ := by ext b; simp [add_mul]
  zero_smul φ := by ext b; simp
instance : IsScalarTower P B (CoHom P B M) where
  smul_assoc a b φ := by
    ext c
    simp only [smul_apply, pSmul_apply, smul_mul_assoc]
    exact map_pSmul φ a (b*c)

def evalOne : CoHom P B M →ₗ[P] M where
  toFun φ := φ 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CoHom
end VasiuICM


#print axioms VasiuICM.CoHom.evalOne
#print axioms VasiuICM.CoHom.smul_apply
