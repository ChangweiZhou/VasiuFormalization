import RequestProject.Reuse.AnthropicSchemeFlatRank
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! The literal fold from finitely many copies of Spec R has rank equal to
its finite label cardinality. Proof uses the actual finite product algebra. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable (R : Type) [CommRing R] (I : Type) [Fintype I]

theorem finiteConstantScheme_fold_eq :
    Sigma.desc (fun _ : I => 𝟙 (Spec (.of R))) =
      sigmaSpec (fun _ : I => CommRingCat.of R) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (I → R))) := by
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_desc,ι_sigmaSpec_assoc,← Spec.map_comp]
  change 𝟙 (Spec (.of R)) = Spec.map (CommRingCat.ofHom (RingHom.id R))
  exact (Spec.map_id (.of R)).symm

theorem finiteConstantScheme_finrank (x : Spec (.of R)) :
    (Sigma.desc (fun _ : I => 𝟙 (Spec (.of R)))).finrank x = Fintype.card I := by
  letI : Nontrivial R := x.nontrivial
  letI : Module.Finite R (I → R) := inferInstance
  letI : Module.Flat R (I → R) := inferInstance
  letI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (I → R)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  letI : Flat (Spec.map (CommRingCat.ofHom (algebraMap R (I → R)))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  rw [finiteConstantScheme_fold_eq,Scheme.Hom.finrank_comp_left_of_isIso,
    Scheme.Hom.finrank_SpecMap_algebraMap,
    Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank R (I → R) = Fintype.card I
  exact Module.finrank_fintype_fun_eq_card R

end VasiuICM
#print axioms VasiuICM.finiteConstantScheme_fold_eq
#print axioms VasiuICM.finiteConstantScheme_finrank
