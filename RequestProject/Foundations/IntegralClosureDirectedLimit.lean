import Mathlib.Algebra.Colimit.Ring
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Relative integral closedness in directed limits

This is the affine algebra step for the generic-fibre normalization of an
all-level component. Elements and their monic integral equations are moved
to one finite stage. No domain assumption is imposed on the stage rings.
-/

open Polynomial

namespace VasiuICM
section RelativeClosureColimit

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (R S : ι → Type*) [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
  (f : ∀ i j, i ≤ j → R i →+* R j)
  (g : ∀ i j, i ≤ j → S i →+* S j)
  [DirectedSystem R (fun i j h => f i j h)]
  [DirectedSystem S (fun i j h => g i j h)]
  (a : ∀ i, R i →+* S i)
  (ha : ∀ i j h, (a j).comp (f i j h) = (g i j h).comp (a i))
  (hf : ∀ i j h, Function.Injective (f i j h))
  (hg : ∀ i j h, Function.Injective (g i j h))
  (hclosed : ∀ i (x : S i), (a i).IsIntegralElem x →
    ∃ y : R i, a i y = x)

include hf hg hclosed in
/-- Relative integral closedness for a directed system of embedded ring pairs. -/
theorem integralElem_directLimit_mem_range
    (x : Ring.DirectLimit S (fun i j h => g i j h))
    (hx : (Ring.DirectLimit.map a ha).IsIntegralElem x) :
    ∃ y : Ring.DirectLimit R (fun i j h => f i j h),
      Ring.DirectLimit.map a ha y = x := by
  obtain ⟨P, hP, hzero⟩ := hx
  obtain ⟨i, Pi, hPi⟩ :=
    Ring.DirectLimit.Polynomial.exists_of (f' := f) P
  obtain ⟨j, xj, hxj⟩ := Ring.DirectLimit.exists_of x
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  let Pk : (R k)[X] := Pi.map (f i k hik)
  let xk : S k := g j k hjk xj
  have hcoef :
      (Ring.DirectLimit.of R (fun i j h => f i j h) k).comp (f i k hik) =
        Ring.DirectLimit.of R (fun i j h => f i j h) i := by
    ext z
    simp only [RingHom.comp_apply, Ring.DirectLimit.of_f]
  have hpoly :
      Pk.map (Ring.DirectLimit.of R (fun i j h => f i j h) k) = P := by
    dsimp only [Pk]
    rw [Polynomial.map_map, hcoef, hPi]
  have hPk : Pk.Monic := by
    apply Polynomial.monic_of_injective (Ring.DirectLimit.of_injective f hf k)
    rwa [hpoly]
  have hxk : Ring.DirectLimit.of S (fun i j h => g i j h) k xk = x := by
    dsimp only [xk]
    rw [Ring.DirectLimit.of_f]
    exact hxj
  have hcomm :
      (Ring.DirectLimit.of S (fun i j h => g i j h) k).comp (a k) =
        (Ring.DirectLimit.map a ha).comp
          (Ring.DirectLimit.of R (fun i j h => f i j h) k) := by
    ext z
    simp only [RingHom.comp_apply, Ring.DirectLimit.map_apply_of]
  have hint : (a k).IsIntegralElem xk := by
    apply RingHom.IsIntegralElem.of_map (Ring.DirectLimit.of_injective g hg k)
    refine ⟨Pk, hPk, ?_⟩
    rw [hcomm, hxk, ← Polynomial.eval₂_map, hpoly]
    exact hzero
  obtain ⟨y, hy⟩ := hclosed k xk hint
  refine ⟨Ring.DirectLimit.of R (fun i j h => f i j h) k y, ?_⟩
  rw [Ring.DirectLimit.map_apply_of, hy]
  exact hxk

include hf hg hclosed in
/-- The standard relative integral-closure property, with injectivity proved. -/
theorem isIntegrallyClosedIn_directLimit
    (hinj : ∀ i, Function.Injective (a i)) :
    let φ := Ring.DirectLimit.map a ha
    letI := φ.toAlgebra
    IsIntegrallyClosedIn
      (Ring.DirectLimit R (fun i j h => f i j h))
      (Ring.DirectLimit S (fun i j h => g i j h)) := by
  let φ := Ring.DirectLimit.map a ha
  letI := φ.toAlgebra
  apply isIntegrallyClosedIn_iff.mpr
  constructor
  · change Function.Injective (Ring.DirectLimit.map a ha)
    dsimp only [Ring.DirectLimit.map]
    apply Ring.DirectLimit.lift_injective
    intro i
    exact (Ring.DirectLimit.of_injective g hg i).comp (hinj i)
  · intro x hx
    exact integralElem_directLimit_mem_range R S f g a ha hf hg hclosed x hx

end RelativeClosureColimit
end VasiuICM

#print axioms VasiuICM.integralElem_directLimit_mem_range
#print axioms VasiuICM.isIntegrallyClosedIn_directLimit
