import RequestProject.Vasiu.FiniteProperLocalClopenDescent
import RequestProject.Vasiu.ProperSurjectiveClosedFibreClopenEffectivity

/-! Literal closed-fibre clopen effectivity descends through an actual finite
jointly-surjective proper family. No noetherianity of the local base is used. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM

theorem finiteProper_closedFibre_clopen_effectivity
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) [IsProper p]
    {ι : Type v} [Finite ι] (Y : ι → Scheme.{u}) (π : ∀ i, Y i ⟶ X)
    [∀ i, IsProper (π i)]
    (hcover : ∀ x : X, ∃ i, ∃ y : Y i, π i y = x)
    (hY : ∀ i, HasClosedFibreClopenEffectivity (π i ≫ p)) :
    HasClosedFibreClopenEffectivity p := by
  intro W hW
  let s := IsLocalRing.closedPoint R
  let jX := p.fiberι s
  let jY (i : ι) := (π i ≫ p).fiberι s
  let t (i : ι) := properCoverFibreMap p (π i) s
  have ht (i : ι) (z : (π i ≫ p).fiber s) :
      jX (t i z) = π i (jY i z) := by
    have h := congrArg (fun f : (π i ≫ p).fiber s ⟶ X => f z)
      (properCoverFibreMap_fiberι p (π i) s)
    exact h
  have hlift (i : ι) : ∃ U : Set (Y i), IsClopen U ∧
      (jY i) ⁻¹' U = (t i) ⁻¹' W :=
    hY i ((t i) ⁻¹' W) (hW.preimage (t i).continuous)
  choose U hU hres using hlift
  have htrace : ∀ i (y : Y i), p (π i y) = s →
      (y ∈ U i ↔ π i y ∈ jX '' W) := by
    intro i y hy
    have hy' : y ∈ Set.range (jY i) := by
      change y ∈ Set.range ((π i ≫ p).fiberι s)
      rw [Scheme.Hom.range_fiberι]
      exact hy
    obtain ⟨z,rfl⟩ := hy'
    have hmem : jY i z ∈ U i ↔ t i z ∈ W := by
      exact Set.ext_iff.mp (hres i) z
    rw [hmem,← ht]
    constructor
    · intro hz
      exact ⟨t i z,hz,rfl⟩
    · rintro ⟨w,hw,he⟩
      exact jX.isEmbedding.injective he ▸ hw
  obtain ⟨V,hV,hVtrace⟩ :=
    finiteProper_local_closedFibre_clopen_descends p Y π hcover (jX '' W) U hU htrace
  refine ⟨V,hV,?_⟩
  ext z
  have hz : p (jX z) = s := by
    have hm : jX z ∈ Set.range jX := ⟨z,rfl⟩
    change jX z ∈ Set.range (p.fiberι s) at hm
    rw [Scheme.Hom.range_fiberι] at hm
    exact hm
  change jX z ∈ V ↔ z ∈ W
  rw [hVtrace (jX z) hz]
  constructor
  · rintro ⟨w,hw,he⟩
    exact jX.isEmbedding.injective he ▸ hw
  · intro hz
    exact ⟨z,hz,rfl⟩
end VasiuICM
#print axioms VasiuICM.finiteProper_closedFibre_clopen_effectivity
