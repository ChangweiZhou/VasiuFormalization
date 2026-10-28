import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.RingTheory.Localization.Ideal
import Lean.Elab.Tactic.Omega

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
variable {A : Type u} [CommRing A] {σ : Type*}
  [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

def projectiveIdealChart (I : (Proj 𝒜).IdealSheafData)
    (f : A) {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) : Ideal (Away 𝒜 f) :=
  (I.ideal ⟨Proj.basicOpen 𝒜 f,Proj.isAffineOpen_basicOpen 𝒜 f hf hd⟩).comap
    (Proj.awayToSection 𝒜 f).hom

/-- Compatibility of the actual chart ideals is derived from the given
ideal sheaf and the literal away-to-section restriction square. -/
theorem projectiveIdealChart_map_awayMap
    (I : (Proj 𝒜).IdealSheafData) {f g x : A} {d e : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hd : 0 < d) (he : 0 < e)
    (hx : x = f * g) :
    (projectiveIdealChart 𝒜 I f hf hd).map (awayMap 𝒜 hg hx) =
      projectiveIdealChart 𝒜 I x (hx ▸ SetLike.mul_mem_graded hf hg) (by omega) := by
  let Uf : (Proj 𝒜).affineOpens :=
    ⟨Proj.basicOpen 𝒜 f,Proj.isAffineOpen_basicOpen 𝒜 f hf hd⟩
  let Ux : (Proj 𝒜).affineOpens := ⟨Proj.basicOpen 𝒜 x,
    Proj.isAffineOpen_basicOpen 𝒜 x (hx ▸ SetLike.mul_mem_graded hf hg) (by omega)⟩
  let ef := (Proj.awayToSection 𝒜 f).hom
  let ex := (Proj.awayToSection 𝒜 x).hom
  have hef : Function.Bijective ef :=
    ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway 𝒜 f hf hd).hom
  have hex : Function.Bijective ex :=
    ConcreteCategory.bijective_of_isIso
      (Proj.basicOpenIsoAway 𝒜 x (hx ▸ SetLike.mul_mem_graded hf hg) (by omega)).hom
  let res := ((Proj 𝒜).presheaf.map
    (homOfLE (Proj.basicOpen_mono 𝒜 f x ⟨g,hx⟩)).op).hom
  have hc : ex.comp (awayMap 𝒜 hg hx) = res.comp ef := by
    exact congrArg CommRingCat.Hom.hom (Proj.awayMap_awayToSection 𝒜 hg hx)
  have hm : (((I.ideal Uf).comap ef).map (awayMap 𝒜 hg hx)).map ex = I.ideal Ux := by
    rw [Ideal.map_map,hc,← Ideal.map_map,Ideal.map_comap_of_surjective _ hef.2]
    exact I.map_ideal (show Ux ≤ Uf from Proj.basicOpen_mono 𝒜 f x ⟨g,hx⟩)
  change ((I.ideal Uf).comap ef).map (awayMap 𝒜 hg hx) = (I.ideal Ux).comap ex
  rw [← hm,Ideal.comap_map_of_bijective _ hex]

end VasiuICM
#print axioms VasiuICM.projectiveIdealChart_map_awayMap
