import RequestProject.Vasiu.LocalizedDiagonalConormal

/-! The localized conormal map is linear for the ACTUAL localized multiplication
map C_p → B_q. Its scalar square is native localRingHom_to_map. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable (K B : Type*) [CommRing K] [CommRing B] [Algebra K B]

theorem diagonalConormalTargetTower (q : Ideal B) [q.IsPrime] :
    let C := B ⊗[K] B
    let μ := (Algebra.TensorProduct.lmul' K : C →ₐ[K] B).toRingHom
    let p := q.comap μ
    let L := Localization.AtPrime p
    letI : SMul C L := (inferInstance : Algebra C L).toSMul
    letI : Module C L := @Algebra.toModule C L _ _ inferInstance
    let T := Localization.AtPrime q
    letI : Module C Ω[T⁄K] := Module.compHom _ μ
    letI : Module L Ω[T⁄K] :=
      Module.compHom _ (Localization.localRingHom p q μ rfl)
    IsScalarTower C L Ω[T⁄K] := by
  let C := B ⊗[K] B
  let μ := (Algebra.TensorProduct.lmul' K : C →ₐ[K] B).toRingHom
  let p := q.comap μ
  let L := Localization.AtPrime p
  letI : SMul C L := (inferInstance : Algebra C L).toSMul
  letI : Module C L := @Algebra.toModule C L _ _ inferInstance
  let T := Localization.AtPrime q
  letI : Module C Ω[T⁄K] := Module.compHom _ μ
  letI : Module L Ω[T⁄K] :=
    Module.compHom _ (Localization.localRingHom p q μ rfl)
  dsimp only
  apply IsScalarTower.of_algebraMap_smul
  intro c w
  change Localization.localRingHom p q μ rfl (algebraMap C L c) • w = μ c • w
  rw [Localization.localRingHom_to_map]
  exact algebraMap_smul T (μ c) w

def localizedDiagonalConormalLinear (q : Ideal B) [q.IsPrime] :
    let C := B ⊗[K] B
    let μ := (Algebra.TensorProduct.lmul' K : C →ₐ[K] B).toRingHom
    let p := q.comap μ
    let L := Localization.AtPrime p
    letI : SMul C L := (inferInstance : Algebra C L).toSMul
    letI : Module C L := @Algebra.toModule C L _ _ inferInstance
    let T := Localization.AtPrime q
    letI : Module C Ω[T⁄K] := Module.compHom _ μ
    letI : Module L Ω[T⁄K] :=
      Module.compHom _ (Localization.localRingHom p q μ rfl)
    (KaehlerDifferential.ideal K B).map (algebraMap C L) →ₗ[L] Ω[T⁄K] := by
  let C := B ⊗[K] B
  let μ := (Algebra.TensorProduct.lmul' K : C →ₐ[K] B).toRingHom
  let p := q.comap μ
  let L := Localization.AtPrime p
  letI : SMul C L := (inferInstance : Algebra C L).toSMul
  letI : Module C L := @Algebra.toModule C L _ _ inferInstance
  let T := Localization.AtPrime q
  letI : Module C Ω[T⁄K] := Module.compHom _ μ
  letI : Module L Ω[T⁄K] :=
    Module.compHom _ (Localization.localRingHom p q μ rfl)
  letI := diagonalConormalTargetTower K B q
  exact (localizedDiagonalConormal K B q).extendScalarsOfIsLocalization p.primeCompl L

theorem localizedDiagonalConormalLinear_surjective (q : Ideal B) [q.IsPrime] :
    let C := B ⊗[K] B
    let μ := (Algebra.TensorProduct.lmul' K : C →ₐ[K] B).toRingHom
    let p := q.comap μ
    let L := Localization.AtPrime p
    letI : SMul C L := (inferInstance : Algebra C L).toSMul
    letI : Module C L := @Algebra.toModule C L _ _ inferInstance
    let T := Localization.AtPrime q
    letI : Module C Ω[T⁄K] := Module.compHom _ μ
    letI : Module L Ω[T⁄K] :=
      Module.compHom _ (Localization.localRingHom p q μ rfl)
    Function.Surjective (localizedDiagonalConormalLinear K B q) := by
  exact localizedDiagonalConormal_surjective K B q

theorem localizedDiagonalConormal_smul (q : Ideal B) [q.IsPrime] :
    let C := B ⊗[K] B
    let μ := (Algebra.TensorProduct.lmul' K : C →ₐ[K] B).toRingHom
    let p := q.comap μ
    let L := Localization.AtPrime p
    letI : SMul C L := (inferInstance : Algebra C L).toSMul
    letI : Module C L := @Algebra.toModule C L _ _ inferInstance
    let T := Localization.AtPrime q
    letI : Module C Ω[T⁄K] := Module.compHom _ μ
    ∀ (a : L) (z : (KaehlerDifferential.ideal K B).map (algebraMap C L)),
      localizedDiagonalConormal K B q (a • z) =
        Localization.localRingHom p q μ rfl a • localizedDiagonalConormal K B q z := by
  let C := B ⊗[K] B
  let μ := (Algebra.TensorProduct.lmul' K : C →ₐ[K] B).toRingHom
  let p := q.comap μ
  let L := Localization.AtPrime p
  letI : SMul C L := (inferInstance : Algebra C L).toSMul
  letI : Module C L := @Algebra.toModule C L _ _ inferInstance
  let T := Localization.AtPrime q
  letI : Module C Ω[T⁄K] := Module.compHom _ μ
  letI : Module L Ω[T⁄K] :=
    Module.compHom _ (Localization.localRingHom p q μ rfl)
  dsimp only
  intro a z
  exact (localizedDiagonalConormalLinear K B q).map_smul a z

end VasiuICM
#print axioms VasiuICM.diagonalConormalTargetTower
#print axioms VasiuICM.localizedDiagonalConormalLinear_surjective
#print axioms VasiuICM.localizedDiagonalConormal_smul

