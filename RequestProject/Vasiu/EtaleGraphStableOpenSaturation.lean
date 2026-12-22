import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! Universe-0 helper for the original arithmetic quotient.
Actual graph coverage of a quotient fibre product makes stable opens
saturated. The graph cover is explicit and will be supplied by the proved
canonical tensor isomorphism, not inferred from geometric points alone. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM
variable {X Y : Scheme} (q : X ⟶ Y) {ι : Type}
variable (a : ι → (X ⟶ X)) (l : ι → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable (hs : ∀ i, l i ≫ pullback.snd q q = a i)

 theorem graphCover_points [Surjective (Sigma.desc l)]
    (t : (pullback q q : Scheme)) : ∃ i x, l i x = t := by
  obtain ⟨z,hz⟩ := (Sigma.desc l).surjective t
  obtain ⟨⟨i,x⟩,rfl⟩ := (AlgebraicGeometry.sigmaMk (fun _ : ι => X)).surjective z
  refine ⟨i,x,?_⟩
  rw [AlgebraicGeometry.sigmaMk_mk] at hz
  change (Sigma.ι (fun _ : ι => X) i ≫ Sigma.desc l) x = t at hz
  rwa [Sigma.ι_desc] at hz

include hf hs in
theorem graphStableOpen_preimage_image [Surjective (Sigma.desc l)]
    (U : X.Opens) (hU : ∀ i, a i ⁻¹ᵁ U = U) :
    q ⁻¹' (q '' (U : Set X)) = (U : Set X) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨t,htf,hts⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := q) (g := q) y x he
    obtain ⟨i,z,hz⟩ := graphCover_points q l t
    have hzy : z = y := by
      have h := congrArg (pullback.fst q q) hz
      change (l i ≫ pullback.fst q q) z = _ at h
      rw [hf] at h
      exact h.trans htf
    have haz : a i z = x := by
      have h := congrArg (pullback.snd q q) hz
      change (l i ≫ pullback.snd q q) z = _ at h
      rw [hs] at h
      exact h.trans hts
    have hm : a i y ∈ U := by
      change y ∈ a i ⁻¹ᵁ U
      rw [hU]
      exact hy
    rw [← hzy, haz] at hm
    exact hm
  · intro hx
    exact ⟨x,hx,rfl⟩

def etaleOpenImage [Etale q] (U : X.Opens) : Y.Opens :=
  ⟨q '' (U : Set X), q.isOpenMap _ U.isOpen⟩

include hf hs in
theorem graphStableOpen_preimage_openImage [Etale q] [Surjective (Sigma.desc l)]
    (U : X.Opens) (hU : ∀ i, a i ⁻¹ᵁ U = U) :
    q ⁻¹ᵁ etaleOpenImage q U = U := by
  apply TopologicalSpace.Opens.ext
  exact graphStableOpen_preimage_image q a l hf hs U hU

#print axioms graphStableOpen_preimage_image
#print axioms graphStableOpen_preimage_openImage
end VasiuICM
