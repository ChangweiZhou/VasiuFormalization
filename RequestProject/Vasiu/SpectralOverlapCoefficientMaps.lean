import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Produce the literal ring restrictions on an actual spectral overlap.
These are obtained from native Spec full faithfulness, not assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem exists_spectralOverlap_coefficientMaps
    {S : Scheme.{u}} {R1 R2 B : Type u} [CommRing R1] [CommRing R2] [CommRing B]
    (a : Spec (CommRingCat.of R1) ⟶ S) (b : Spec (CommRingCat.of R2) ⟶ S)
    (w : Spec (CommRingCat.of B) ⟶ pullback a b) :
    ∃ (f : R1 →+* B) (g : R2 →+* B),
      Spec.map (CommRingCat.ofHom f) = w ≫ pullback.fst a b ∧
      Spec.map (CommRingCat.ofHom g) = w ≫ pullback.snd a b ∧
      Spec.map (CommRingCat.ofHom f) ≫ a = Spec.map (CommRingCat.ofHom g) ≫ b := by
  obtain ⟨f,hf⟩ := Spec.map_surjective (w ≫ pullback.fst a b)
  obtain ⟨g,hg⟩ := Spec.map_surjective (w ≫ pullback.snd a b)
  refine ⟨f.hom,g.hom,hf,hg,?_⟩
  change Spec.map f ≫ a = Spec.map g ≫ b
  rw [hf,hg,Category.assoc,Category.assoc,pullback.condition]

end VasiuICM
#print axioms VasiuICM.exists_spectralOverlap_coefficientMaps
