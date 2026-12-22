/- Exact narrow donor adaptation from ChangweiZhou/arithmetic-cohomology
commit 03b36f2e8cb87677f89b0db236195dbfa1380832, RequestProject/ProjectiveFiniteness/AffineQuasicoherentLocalization.lean.
Git blob 888f2afe420c5a11133a13daf8547375f39062bd; original SHA256 ab9fc2fa2cccb9535e85249d6723e37b9ede8da3debfacca76c8dd4e8da57fe5.
Original comments and notices retained. Adaptations: module/public wrappers removed;
imports remapped within this bounded affine-localization closure; all source
heartbeat overrides removed. AffineDenominators additionally replaces Away.surj
with native IsLocalizedModule.surj and its powers witness. No all-degree
cohomology or base-change conclusion is imported. -/

import RequestProject.Vasiu.DonorAffineDenominators
import RequestProject.Vasiu.AffineH1Localizes

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Projective ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.TwistGeneration
namespace ArithCoh.ProjectiveFiniteness
variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]

/-- A genuine quasicoherent sheaf has the full localization property on the
basic subopens of every affine open. -/
theorem localizesOn_of_isQuasicoherent {U : X.Opens} (hU : IsAffineOpen U) :
    LocalizesOn F U := by
  intro V hVU ⟨g, hg⟩ h
  have hV : IsAffineOpen V := hg ▸ hU.basicOpen g
  let f : Γ(X, V) := resO hVU h
  have hf : X.basicOpen f = V ⊓ X.basicOpen h := by
    change X.basicOpen (X.presheaf.map (homOfLE hVU).op h) = _
    rw [Scheme.basicOpen_res]
  have hs : ∀ (W : X.Opens) (hWV : W ≤ V),
      resO hWV f = resO (hWV.trans hVU) h := fun _ _ => resO_resO _ _ _
  constructor
  · intro x
    obtain ⟨n, y, hy⟩ := affine_exists_pow_smul_lift F hV f (resL F hf.le x)
    change resL F (X.basicOpen_le f) y =
      resO (X.basicOpen_le f) (f ^ n) • resL F hf.le x at hy
    have hh := congrArg (resL F hf.ge) hy
    have hself : resL F (le_refl (V ⊓ X.basicOpen h)) x = x := by
      simp [resL]
    simp only [resL_resL, resL_smul, resO_resO, map_pow, hs, hself] at hh
    exact ⟨n, y, hh⟩
  · intro y hy
    have hz : resL F (X.basicOpen_le f) y = 0 := by
      have hh := congrArg (resL F hf.le) hy
      simpa only [resL_resL, map_zero] using! hh
    exact affine_exists_pow_smul_eq_zero F hV f y hz

end ArithCoh.ProjectiveFiniteness

#print axioms ArithCoh.ProjectiveFiniteness.localizesOn_of_isQuasicoherent
