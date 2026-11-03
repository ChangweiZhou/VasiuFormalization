import RequestProject.Reuse.LocalHodgeSummandBasisLift
import RequestProject.Reuse.HodgeCoordinatePreimage

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [Nontrivial B]
    (f : A →+* B) (hf : Function.Surjective f)
    (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "N" => ((l → B) × (t → B))
include hf

theorem localHodgeSummands_exists_normalPreimage
    (V W : Submodule B N) (hVW : IsCompl V W) :
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      (V.comap (finiteCoordinateReduction A B f l t)).comap e.toLinearMap =
        LinearMap.range (idealNormalInclusion A (RingHom.ker f) (Fin r) (Fin s)) := by
  classical
  obtain ⟨r,s,bV,bW,b,hL,hT⟩ := localHodgeSummands_exists_basis_lift A B f hf l t V W hVW
  let b0 := (Pi.basisFun A (Fin r)).prod (Pi.basisFun A (Fin s))
  let e := b0.equiv b (Equiv.refl _)
  let d := Submodule.prodEquivOfIsCompl V W hVW
  let eb := (bV.equivFun.symm.prodCongr bW.equivFun.symm).trans d
  have hred : ∀ v, finiteCoordinateReduction A B f l t (e v) =
      eb (finiteCoordinateReduction A B f (Fin r) (Fin s) v) := by
    have hh : (finiteCoordinateReduction A B f l t).comp e.toLinearMap =
        eb.toLinearMap.comp (finiteCoordinateReduction A B f (Fin r) (Fin s)) := by
      apply b0.ext
      intro i
      change finiteCoordinateReduction A B f l t (e (b0 i)) =
        eb (finiteCoordinateReduction A B f (Fin r) (Fin s) (b0 i))
      rw [Module.Basis.equiv_apply, Equiv.refl_apply]
      rw [finiteCoordinateReduction_basis]
      cases i with
      | inl i => rw [hL]; simp [eb,d]
      | inr i => rw [hT]; simp [eb,d]
    exact fun v => LinearMap.congr_fun hh v
  have hV : ∀ w, eb w ∈ V ↔ w.2 = 0 := by
    intro w
    rw [← Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero V W hVW]
    change (d.symm (d (bV.equivFun.symm w.1, bW.equivFun.symm w.2))).2 = 0 ↔ w.2 = 0
    rw [d.symm_apply_apply]
    exact bW.equivFun.symm.map_eq_zero_iff
  exact ⟨r,s,e,hodgeCoordinate_preimage A B f P N (Fin r) (Fin s)
    (finiteCoordinateReduction A B f l t) e eb V hred hV⟩
end VasiuICM
