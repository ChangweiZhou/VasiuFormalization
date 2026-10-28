import RequestProject.Vasiu.ProperSurjectiveLocalClopenDescent
import Mathlib.AlgebraicGeometry.Fiber

/-! Descent of clopen effectivity for the literal scheme-theoretic closed
fibre through an actual proper surjection. Effectivity of the cover is an
explicit premise, not a claimed projective/henselian theorem. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM

def properCoverFibreMap {X Y S : Scheme.{u}} (p : X ⟶ S) (π : Y ⟶ X) (s : S) :
    (π ≫ p).fiber s ⟶ p.fiber s :=
  pullback.lift ((π ≫ p).fiberι s ≫ π) ((π ≫ p).fiberToSpecResidueField s) (by
    dsimp only [Scheme.Hom.fiberι,Scheme.Hom.fiberToSpecResidueField]
    rw [Category.assoc]
    exact pullback.condition)

@[reassoc] theorem properCoverFibreMap_fiberι {X Y S : Scheme.{u}}
    (p : X ⟶ S) (π : Y ⟶ X) (s : S) :
    properCoverFibreMap p π s ≫ p.fiberι s = (π ≫ p).fiberι s ≫ π :=
  pullback.lift_fst _ _ _

/-- Actual closed-fibre clopen effectivity, expressed with the literal
scheme-theoretic fibre embedding. -/
def HasClosedFibreClopenEffectivity {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) : Prop :=
  ∀ W : Set (p.fiber (IsLocalRing.closedPoint R)), IsClopen W →
    ∃ V : Set X, IsClopen V ∧
      (p.fiberι (IsLocalRing.closedPoint R)) ⁻¹' V = W

theorem properSurjective_closedFibre_clopen_effectivity
    {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (π : Y ⟶ X)
    [IsProper p] [IsProper π] [Surjective π]
    (hY : HasClosedFibreClopenEffectivity (π ≫ p)) :
    HasClosedFibreClopenEffectivity p := by
  intro W hW
  let s := IsLocalRing.closedPoint R
  let jX := p.fiberι s
  let jY := (π ≫ p).fiberι s
  let t := properCoverFibreMap p π s
  have ht (z : (π ≫ p).fiber s) : jX (t z) = π (jY z) := by
    have h := congrArg (fun f : (π ≫ p).fiber s ⟶ X => f z)
      (properCoverFibreMap_fiberι p π s)
    exact h
  obtain ⟨U,hU,hres⟩ := hY (t ⁻¹' W) (hW.preimage t.continuous)
  have htrace : ∀ y : Y, p (π y) = s → (y ∈ U ↔ π y ∈ jX '' W) := by
    intro y hy
    have hy' : y ∈ Set.range jY := by
      change y ∈ Set.range ((π ≫ p).fiberι s)
      rw [Scheme.Hom.range_fiberι]
      exact hy
    obtain ⟨z,rfl⟩ := hy'
    have hmem : jY z ∈ U ↔ t z ∈ W := by
      have h := Set.ext_iff.mp hres z
      exact h
    rw [hmem,← ht]
    constructor
    · intro hz
      exact ⟨t z,hz,rfl⟩
    · rintro ⟨w,hw,he⟩
      exact jX.isEmbedding.injective he ▸ hw
  obtain ⟨V,hV,hVtrace⟩ :=
    properSurjective_local_closedFibre_clopen_descends p π (jX '' W) U hU htrace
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
#print axioms VasiuICM.properCoverFibreMap
#print axioms VasiuICM.properSurjective_closedFibre_clopen_effectivity
