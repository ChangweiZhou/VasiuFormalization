import RequestProject.Reuse.NormalCoordinateOperatorTransport

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  (I : Ideal A) (l t : Type*) (Q : Submodule A P)
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (σ : A →+* A)
local notation "C" => ((l → A) × (t → A))
local notation "Q0" => LinearMap.range (idealNormalInclusion A I l t)

def normalCoordinateDividedRealization (D0 : Q0 →ₛₗ[σ] C) : Q →ₛₗ[σ] P :=
  e.toLinearMap.comp (D0.comp (normalCoordinateSubmoduleEquiv A P I l t Q e hQ).symm.toLinearMap)

theorem normalCoordinateDividedRealization_readback (D0 : Q0 →ₛₗ[σ] C) (q : Q0) :
    normalCoordinateDividedRealization A P I l t Q e hQ σ D0
      (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q) = e (D0 q) := by
  change e (D0 ((normalCoordinateSubmoduleEquiv A P I l t Q e hQ).symm
    ((normalCoordinateSubmoduleEquiv A P I l t Q e hQ) q))) = e (D0 q)
  rw [LinearEquiv.symm_apply_apply]

theorem normalCoordinateDividedRealization_span (D0 : Q0 →ₛₗ[σ] C)
    (hD : Submodule.span A (Set.range D0) = ⊤) :
    Submodule.span A (Set.range (normalCoordinateDividedRealization A P I l t Q e hQ σ D0)) = ⊤ := by
  let D := normalCoordinateDividedRealization A P I l t Q e hQ σ D0
  have hle : Submodule.span A (Set.range D0) ≤
      (Submodule.span A (Set.range D)).comap e.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    apply Submodule.subset_span
    exact ⟨normalCoordinateSubmoduleEquiv A P I l t Q e hQ q,
      normalCoordinateDividedRealization_readback A P I l t Q e hQ σ D0 q⟩
  apply top_unique
  intro v hv
  have hh : e.symm v ∈ Submodule.span A (Set.range D0) := by rw [hD]; trivial
  have he := hle hh
  change e (e.symm v) ∈ Submodule.span A (Set.range D) at he
  simpa only [e.apply_symm_apply] using! he

theorem normalCoordinateDividedRealization_action (D0 : Q0 →ₛₗ[σ] C)
    (F0 : C →ₛₗ[σ] C) (F : P →ₛₗ[σ] P) (δ : I →ₛₗ[σ] A)
    (hF : ∀ v, e (F0 v) = F (e v))
    (hact : ∀ (a : I) (v : C),
      D0 (idealNormalSubmoduleScalarElement A I l t a v) = δ a • F0 v)
    (a : I) (v : P) (q : Q) (hq : (q:P) = (a:A) • v) :
    normalCoordinateDividedRealization A P I l t Q e hQ σ D0 q = δ a • F v := by
  have heq : q = normalCoordinateSubmoduleEquiv A P I l t Q e hQ
      (idealNormalSubmoduleScalarElement A I l t a (e.symm v)) := by
    apply Subtype.ext
    rw [normalCoordinateSubmoduleEquiv_scalar_coe, e.apply_symm_apply]
    exact hq
  rw [heq, normalCoordinateDividedRealization_readback, hact, e.map_smul, hF,
    e.apply_symm_apply]
end VasiuICM
