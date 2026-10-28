import RequestProject.Vasiu.CoefficientProperStageMonotonicity
import RequestProject.Vasiu.FiniteJointlySurjectiveUniversallyClosed
import RequestProject.Vasiu.AffineCoefficientBaseChangeCartesian

/-! A finite actual jointly-surjective family retains its cover under arbitrary
coefficient extension. Componentwise eventual properness gives one proper stage. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X : Scheme.{u}} {ι : Type v} [Fintype ι]

theorem finite_cover_eventually_proper
    (Z : ι → Scheme.{u}) (g : ∀ i, Z i ⟶ X) (p : X ⟶ Spec (.of D))
    (hcover : ∀ x : X, ∃ i, ∃ z : Z i, g i z = x)
    [IsSeparated p] [LocallyOfFiniteType p]
    (E0 : Subalgebra D R) (hE0 : E0.FG)
    (hp : ∀ i, ∃ E : Subalgebra D R, E.FG ∧
      IsProper (pullback.snd (g i ≫ p)
        (Spec.map (CommRingCat.ofHom (algebraMap D E))))) :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧
      IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E)))) := by
  obtain ⟨E,hE0E,hE,hproper⟩ :=
    finite_coefficient_proper_common_stage Z (fun i => g i ≫ p) E0 hE0 hp
  let β := Spec.map (CommRingCat.ofHom (algebraMap D E))
  let ZE (i : ι) : Scheme := pullback (g i ≫ p) β
  let gE (i : ι) : ZE i ⟶ pullback p β :=
    affineCoefficientBaseChangeMap (g i ≫ p) p (g i) rfl E
  have hcovE : ∀ x : (pullback p β : Scheme), ∃ i, ∃ z : ZE i, gE i z = x := by
    intro x
    obtain ⟨i,z,hz⟩ := hcover (pullback.fst p β x)
    obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback
      (affineCoefficientBaseChangeMap_isPullback (g i ≫ p) p (g i) rfl E)
      x z hz.symm
    exact ⟨i,w,hw⟩
  letI (i : ι) : IsProper (gE i ≫ pullback.snd p β) := by
    change IsProper (affineCoefficientBaseChangeMap (g i ≫ p) p (g i) rfl E ≫ _)
    rw [affineCoefficientBaseChangeMap_structure]
    exact hproper i
  exact ⟨E,hE0E,hE,isProper_of_finite_jointlySurjective ZE gE
    (pullback.snd p β) hcovE⟩

end VasiuICM
#print axioms VasiuICM.finite_cover_eventually_proper
