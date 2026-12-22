import RequestProject.Crystalline.InvertibleMultiplicationQuasiFinite
import RequestProject.Reuse.AnthropicEtaleCriterion
import RequestProject.Reuse.AnthropicEtaleAffineUnitNeighborhood

/-!
# Étale intrinsic multiplication from an affine identity neighborhood

For a commutative group scheme smooth of a fixed relative dimension,
multiplication by a unit integer is étale when one affine open contains the
identity section. The infinitesimal and differential proofs are imported
from the attributed donor extraction. Both the carrier and multiplication
are those of the original group scheme.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
open NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable (B : CommRingCat.{u}) [Algebra R B]
variable (ι : Spec B ⟶ G.carrier) [IsOpenImmersion ι]
variable (hιf : ι ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
variable (hιe : Set.range G.one.base ⊆ Set.range ι.base)

include hιf hιe

/-- An affine chart containing the actual identity section proves formal
unramifiedness of the actual multiplication map. -/
theorem formallyUnramified_mulByN_of_isUnit_of_affineUnitNeighborhood
    (n : ℕ) (hn : IsUnit (n : R)) : FormallyUnramified (G.mulByN n) := by
  rw [← G.toAnthropicRelativeGroupLaw_schemeNsmul n]
  apply G.toAnthropicRelativeGroupLaw.formallyUnramified_schemeNsmul_of_isUnit_of_affineUnitNeighborhood
    G.toAnthropicRelativeGroupLaw_commutative B ι hιf _ n hn
  simpa only [RelativeGroupLaw.kwUnitSection, G.toAnthropicRelativeGroupLaw_one] using! hιe

/-- Equal relative dimensions and infinitesimal rigidity imply étaleness of
intrinsic multiplication, without a Noetherian or local-ring hypothesis. -/
theorem etale_mulByN_of_isUnit_of_affineUnitNeighborhood
    (d : ℕ) [SmoothOfRelativeDimension d G.hom]
    (n : ℕ) (hn : IsUnit (n : R)) : Etale (G.mulByN n) := by
  have hu : FormallyUnramified (G.mulByN n) :=
    G.formallyUnramified_mulByN_of_isUnit_of_affineUnitNeighborhood B ι hιf hιe n hn
  have h1 : SmoothOfRelativeDimension d (G.mulByN n ≫ G.hom) := by
    rw [G.mulByN_comp_hom n]
    infer_instance
  exact AnthropicEtale.scheme_etale_of_formallyUnramified_of_smoothOfRelativeDimension
    d h1 inferInstance hu

/-- In particular, intrinsic multiplication is flat. -/
theorem flat_mulByN_of_isUnit_of_affineUnitNeighborhood
    (d : ℕ) [SmoothOfRelativeDimension d G.hom]
    (n : ℕ) (hn : IsUnit (n : R)) : Flat (G.mulByN n) := by
  haveI : Etale (G.mulByN n) :=
    G.etale_mulByN_of_isUnit_of_affineUnitNeighborhood B ι hιf hιe d n hn
  infer_instance

/-- The intrinsic torsion kernel is étale over the base, by actual base change. -/
theorem etale_torsion_of_isUnit_of_affineUnitNeighborhood
    (d : ℕ) [SmoothOfRelativeDimension d G.hom]
    (n : ℕ) (hn : IsUnit (n : R)) : Etale (G.torsion n).hom := by
  haveI : Etale (G.mulByN n) :=
    G.etale_mulByN_of_isUnit_of_affineUnitNeighborhood B ι hιf hιe d n hn
  change Etale (pullback.snd (G.mulByN n) G.one)
  infer_instance

/-- The intrinsic torsion kernel is flat over the base. -/
theorem flat_torsion_of_isUnit_of_affineUnitNeighborhood
    (d : ℕ) [SmoothOfRelativeDimension d G.hom]
    (n : ℕ) (hn : IsUnit (n : R)) : Flat (G.torsion n).hom := by
  haveI : Etale (G.torsion n).hom :=
    G.etale_torsion_of_isUnit_of_affineUnitNeighborhood B ι hιf hιe d n hn
  infer_instance

end VasiuICM.CommGroupSchemeOver
