import RequestProject.Vasiu.FiniteTypeTranscendentalKernel
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! A genuine transcendental coordinate detects a nonclosed image in an
actual affine open of a finite-type scheme. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {K A L : Type u} [Field K] [CommRing A] [Field L]
  [Algebra K A] [Algebra K L] [Algebra.FiniteType K A]

theorem not_isClosed_affinePoint_of_transcendental
    {Y : Scheme.{u}} (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
    (f : A →ₐ[K] L) (a : A) (ha : Transcendental K (f a))
    (x : Spec (CommRingCat.of L)) :
    ¬ IsClosed ({(Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j) x} : Set Y) := by
  let q : Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom f.toRingHom) x
  have hq : q.asIdeal = RingHom.ker f.toRingHom := by
    change Ideal.comap f.toRingHom x.asIdeal = RingHom.ker f.toRingHom
    have hx : x = (⊥ : PrimeSpectrum L) := Subsingleton.elim _ _
    rw [hx]
    rfl
  intro hc
  have hp : j ⁻¹' ({j q} : Set Y) = {q} := by
    ext z
    change j z = j q ↔ z = q
    exact j.isOpenEmbedding.injective.eq_iff
  have hclosedq : IsClosed ({q} : Set (Spec (CommRingCat.of A))) := by
    rw [← hp]
    exact hc.preimage j.continuous
  have hm := q.isClosed_singleton_iff_isMaximal.mp hclosedq
  rw [hq] at hm
  exact not_isMaximal_ker_of_transcendental f a ha hm

#print axioms not_isClosed_affinePoint_of_transcendental
end VasiuICM
