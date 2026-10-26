import RequestProject.Vasiu.KaehlerTensorConormalAction
import RequestProject.Vasiu.SurjectiveScalarLocalization
import Mathlib.RingTheory.Etale.Kaehler

/-! Actual localization of the native conormal target at a diagonal prime.
The C-action on the target is explicitly multiplication C → B followed by
the original B-action. All localization assertions are produced. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable (K B : Type*) [CommRing K] [CommRing B] [Algebra K B]

def diagonalKaehlerLocalization (q : Ideal B) [q.IsPrime] :
    letI : Module (B ⊗[K] B) Ω[Localization.AtPrime q⁄K] :=
      Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
    Ω[B⁄K] →ₗ[B ⊗[K] B] Ω[Localization.AtPrime q⁄K] := by
  letI : Module (B ⊗[K] B) Ω[Localization.AtPrime q⁄K] :=
    Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
  exact scalarCompatibleLinearMap (Algebra.TensorProduct.lmul' K).toRingHom
    (kaehler_tensor_smul_eq_mu_smul K B) (fun _ _ => rfl)
    (KaehlerDifferential.map K K B (Localization.AtPrime q))

theorem diagonalKaehlerLocalization_isLocalizedModule
    (q : Ideal B) [q.IsPrime] :
    letI : Module (B ⊗[K] B) Ω[Localization.AtPrime q⁄K] :=
      Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
    IsLocalizedModule
      (q.comap (Algebra.TensorProduct.lmul' K).toRingHom).primeCompl
      (diagonalKaehlerLocalization K B q) := by
  letI : Module (B ⊗[K] B) Ω[Localization.AtPrime q⁄K] :=
    Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
  have hμ : Function.Surjective (Algebra.TensorProduct.lmul' K :
      B ⊗[K] B →ₐ[K] B) := by
    intro b
    exact ⟨b ⊗ₜ[K] 1, by simp⟩
  exact isLocalizedModule_comap_surjective
    (Algebra.TensorProduct.lmul' K).toRingHom hμ
    (kaehler_tensor_smul_eq_mu_smul K B) (fun _ _ => rfl) q
    (KaehlerDifferential.map K K B (Localization.AtPrime q))

theorem diagonalKaehlerLocalization_D (q : Ideal B) [q.IsPrime] (b : B) :
    letI : Module (B ⊗[K] B) Ω[Localization.AtPrime q⁄K] :=
      Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
    diagonalKaehlerLocalization K B q (KaehlerDifferential.D K B b) =
      KaehlerDifferential.D K (Localization.AtPrime q)
        (algebraMap B (Localization.AtPrime q) b) := by
  letI : Module (B ⊗[K] B) Ω[Localization.AtPrime q⁄K] :=
    Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
  exact KaehlerDifferential.map_D K K B (Localization.AtPrime q) b

end VasiuICM
#print axioms VasiuICM.diagonalKaehlerLocalization_isLocalizedModule
#print axioms VasiuICM.diagonalKaehlerLocalization_D

