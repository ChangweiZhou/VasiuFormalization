import RequestProject.Reuse.BasisIdealMultipleCoordinates
import RequestProject.Reuse.IdealNormalCoordinatePreimage
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section
namespace VasiuICM
variable (A P L T : Type*) [CommRing A]
  [AddCommGroup P] [Module A P] [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
  (l t : Type*) [Fintype l] [Fintype t]
  (b : Module.Basis l A L) (c : Module.Basis t A T) (d : (L × T) ≃ₗ[A] P)

def normalDecompositionCoordinateEquiv : ((l → A) × (t → A)) ≃ₗ[A] P :=
  (b.equivFun.symm.prodCongr c.equivFun.symm).trans d

theorem normalDecompositionCoordinateEquiv_Q (I : Ideal A) (Q : Submodule A P)
    (hQ : Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap) :
    Q.comap (normalDecompositionCoordinateEquiv A P L T l t b c d).toLinearMap =
      LinearMap.range (idealNormalInclusion A I l t) := by
  ext v
  rw [Submodule.mem_comap, idealNormalInclusion_mem_iff]
  change d (b.equivFun.symm v.1, c.equivFun.symm v.2) ∈ Q ↔ ∀ i, v.2 i ∈ I
  have hd (z : L × T) : d z ∈ Q ↔ z.2 ∈ I • (⊤ : Submodule A T) := by
    rw [hQ]
    constructor
    · rintro ⟨w, hw, he⟩
      have hwz : w = z := d.injective he
      simpa only [hwz] using! hw.2
    · intro hz
      exact ⟨z, ⟨by trivial, hz⟩, rfl⟩
  rw [hd, basis_mem_ideal_smul_top_iff A T t c I]
  constructor <;> intro h i
  · have he : c.repr (c.equivFun.symm v.2) i = v.2 i := congrFun (c.equivFun.apply_symm_apply v.2) i
    exact he ▸ h i
  · have he : c.repr (c.equivFun.symm v.2) i = v.2 i := congrFun (c.equivFun.apply_symm_apply v.2) i
    exact he.symm ▸ h i

end VasiuICM
