import RequestProject.Vasiu.KaehlerDiagonalLocalization
import Mathlib.RingTheory.Localization.Algebra

/-! The actual localized conormal surjection on the mapped diagonal ideal.
Its source is the ideal in the actual local ring, not an assumed presentation. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable (K B : Type*) [CommRing K] [CommRing B] [Algebra K B]

def localizedDiagonalConormal (q : Ideal B) [q.IsPrime] :
    let C := B ⊗[K] B
    let p := q.comap (Algebra.TensorProduct.lmul' K).toRingHom
    let L := Localization.AtPrime p
    letI : Module C Ω[Localization.AtPrime q⁄K] :=
      Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
    (KaehlerDifferential.ideal K B).map (algebraMap C L) →ₗ[C]
      Ω[Localization.AtPrime q⁄K] := by
  let C := B ⊗[K] B
  let p := q.comap (Algebra.TensorProduct.lmul' K).toRingHom
  let L := Localization.AtPrime p
  letI : Module C Ω[Localization.AtPrime q⁄K] :=
    Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
  letI := diagonalKaehlerLocalization_isLocalizedModule K B q
  exact IsLocalizedModule.map p.primeCompl
    (Algebra.idealMap L (KaehlerDifferential.ideal K B))
    (diagonalKaehlerLocalization K B q) (KaehlerDifferential.fromIdeal K B)

theorem localizedDiagonalConormal_surjective (q : Ideal B) [q.IsPrime] :
    let C := B ⊗[K] B
    letI : Module C Ω[Localization.AtPrime q⁄K] :=
      Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
    Function.Surjective (localizedDiagonalConormal K B q) := by
  let C := B ⊗[K] B
  let p := q.comap (Algebra.TensorProduct.lmul' K).toRingHom
  let L := Localization.AtPrime p
  letI : Module C Ω[Localization.AtPrime q⁄K] :=
    Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
  letI := diagonalKaehlerLocalization_isLocalizedModule K B q
  exact IsLocalizedModule.map_surjective p.primeCompl
    (Algebra.idealMap L (KaehlerDifferential.ideal K B))
    (diagonalKaehlerLocalization K B q) (KaehlerDifferential.fromIdeal K B)
    (kaehler_fromIdeal_surjective K B)

theorem localizedDiagonalConormal_numerator (q : Ideal B) [q.IsPrime]
    (z : KaehlerDifferential.ideal K B) :
    let C := B ⊗[K] B
    let p := q.comap (Algebra.TensorProduct.lmul' K).toRingHom
    let L := Localization.AtPrime p
    letI : Module C Ω[Localization.AtPrime q⁄K] :=
      Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
    localizedDiagonalConormal K B q
      (Algebra.idealMap L (KaehlerDifferential.ideal K B) z) =
      diagonalKaehlerLocalization K B q
        (KaehlerDifferential.fromIdeal K B z) := by
  let C := B ⊗[K] B
  let p := q.comap (Algebra.TensorProduct.lmul' K).toRingHom
  let L := Localization.AtPrime p
  letI : Module C Ω[Localization.AtPrime q⁄K] :=
    Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
  letI := diagonalKaehlerLocalization_isLocalizedModule K B q
  exact IsLocalizedModule.map_apply p.primeCompl
    (Algebra.idealMap L (KaehlerDifferential.ideal K B))
    (diagonalKaehlerLocalization K B q) (KaehlerDifferential.fromIdeal K B) z

theorem localizedDiagonalConormal_difference (q : Ideal B) [q.IsPrime] (b : B) :
    let C := B ⊗[K] B
    let p := q.comap (Algebra.TensorProduct.lmul' K).toRingHom
    let L := Localization.AtPrime p
    letI : Module C Ω[Localization.AtPrime q⁄K] :=
      Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
    localizedDiagonalConormal K B q
      (Algebra.idealMap L (KaehlerDifferential.ideal K B)
        ⟨1 ⊗ₜ[K] b - b ⊗ₜ[K] 1,
          KaehlerDifferential.one_smul_sub_smul_one_mem_ideal K b⟩) =
      KaehlerDifferential.D K (Localization.AtPrime q)
        (algebraMap B (Localization.AtPrime q) b) := by
  letI : Module (B ⊗[K] B) Ω[Localization.AtPrime q⁄K] :=
    Module.compHom _ (Algebra.TensorProduct.lmul' K).toRingHom
  dsimp only
  rw [localizedDiagonalConormal_numerator, kaehler_fromIdeal_difference,
    diagonalKaehlerLocalization_D]

end VasiuICM
#print axioms VasiuICM.localizedDiagonalConormal_surjective
#print axioms VasiuICM.localizedDiagonalConormal_difference

