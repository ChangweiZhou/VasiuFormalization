import RequestProject.Reuse.NormalCoordinateSubmoduleEquiv

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  (I : Ideal A) (l t : Type*) (Q : Submodule A P)
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (σ : A →+* A)
local notation "C" => ((l → A) × (t → A))
local notation "Q0" => LinearMap.range (idealNormalInclusion A I l t)
local notation "eq" => normalCoordinateSubmoduleEquiv A P I l t Q e hQ

def normalCoordinateDivided (D : Q →ₛₗ[σ] P) : Q0 →ₛₗ[σ] C :=
  e.symm.toLinearMap.comp (D.comp (normalCoordinateSubmoduleEquiv A P I l t Q e hQ).toLinearMap)

def normalCoordinateFrobenius (F : P →ₛₗ[σ] P) : C →ₛₗ[σ] C :=
  e.symm.toLinearMap.comp (F.comp e.toLinearMap)

theorem normalCoordinateDivided_readback (D : Q →ₛₗ[σ] P) (q : Q0) :
    e (normalCoordinateDivided A P I l t Q e hQ σ D q) = D (eq q) :=
  e.apply_symm_apply _

theorem normalCoordinateFrobenius_readback (F : P →ₛₗ[σ] P) (v : C) :
    e (normalCoordinateFrobenius A P l t e σ F v) = F (e v) :=
  e.apply_symm_apply _

theorem normalCoordinateOperators_ideal_action
    (F1 : I →ₛₗ[σ] A) (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = F1 a • F v)
    (a : I) (v : C) :
    normalCoordinateDivided A P I l t Q e hQ σ D (idealNormalSubmoduleScalarElement A I l t a v) =
      F1 a • normalCoordinateFrobenius A P l t e σ F v := by
  change e.symm (D (eq (idealNormalSubmoduleScalarElement A I l t a v))) = F1 a • e.symm (F (e v))
  rw [hact a (e v) _ (normalCoordinateSubmoduleEquiv_scalar_coe A P I l t Q e hQ a v)]
  exact e.symm.map_smul _ _

theorem normalCoordinateDivided_span (D : Q →ₛₗ[σ] P)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    Submodule.span A (Set.range (normalCoordinateDivided A P I l t Q e hQ σ D)) = ⊤ := by
  let D0 := normalCoordinateDivided A P I l t Q e hQ σ D
  have hle : Submodule.span A (Set.range D) ≤
      (Submodule.span A (Set.range D0)).comap e.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    change e.symm (D q) ∈ Submodule.span A (Set.range D0)
    apply Submodule.subset_span
    refine ⟨(normalCoordinateSubmoduleEquiv A P I l t Q e hQ).symm q, ?_⟩
    change e.symm (D (eq ((normalCoordinateSubmoduleEquiv A P I l t Q e hQ).symm q))) = e.symm (D q)
    rw [(normalCoordinateSubmoduleEquiv A P I l t Q e hQ).apply_symm_apply]
  apply top_unique
  intro v hv
  have he : e v ∈ Submodule.span A (Set.range D) := by rw [hD]; trivial
  have hh := hle he
  change e.symm (e v) ∈ Submodule.span A (Set.range D0) at hh
  simpa only [e.symm_apply_apply] using! hh

end VasiuICM
