/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
The fibrewise quasi-finiteness and properness arguments are adapted from
P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul_of_isUnit.lean,
anthropics/fermats-last-theorem commit
6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: transported through the proved intrinsic multiplication
comparison and retained precisely the hypotheses used in these two blocks.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md,EXTRACTION.md}.
-/
import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge
import RequestProject.Crystalline.TorsionScheme
import RequestProject.Reuse.AnthropicMultiplicationQuasiFiniteField
import RequestProject.Reuse.AnthropicRelativeGroupLawFibre
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Quasi-finiteness of intrinsic multiplication by an invertible integer

The substantive input is the imported donor square-zero proof. It proves
local quasi-finiteness over every residue field, and the donor fibre-pullback
argument transfers that result to the original intrinsic multiplication map.
No quasi-finiteness, torsion cardinality, or isogeny statement is assumed.

The local quasi-finiteness argument needs only finite type of the structure
map, not a Noetherian base. Properness then gives finiteness. Flatness is
deliberately not asserted here: it requires the separate flatness proof.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
open NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

/-- On a finite-type commutative group scheme, multiplication by an invertible
integer is locally quasi-finite. -/
theorem locallyQuasiFinite_mulByN_of_isUnit [LocallyOfFiniteType G.hom]
    (n : ℕ) (hn : IsUnit (n : R)) : LocallyQuasiFinite (G.mulByN n) := by
  let L := G.toAnthropicRelativeGroupLaw
  rw [← G.toAnthropicRelativeGroupLaw_schemeNsmul n]
  refine AlgebraicGeometry.locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo
    G.hom (L.schemeNsmul n) (L.schemeNsmul_over n) ?_
  intro s
  rw [← RelativeGroupLaw.fibre_schemeNsmul_eq_schemeFibreEndo L s n]
  haveI : LocallyOfFiniteType (RelativeGroupLaw.fibreStr G.hom s) := by
    dsimp [RelativeGroupLaw.fibreStr]
    infer_instance
  have hu : IsUnit ((n : ℕ) : RelativeGroupLaw.baseResidueField s) := by
    have h := hn.map (((Spec (CommRingCat.of R)).Γevaluation s).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
    simpa only [map_natCast] using! h
  exact RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_isUnit (L.fibre s)
    (fun t x y => RelativeGroupLaw.fibre_mul_comm L
      G.toAnthropicRelativeGroupLaw_commutative s t x y) n hu

/-- On a proper commutative group scheme, the same multiplication map is finite.
This concerns the intrinsic map, not an explicit division-polynomial model. -/
theorem isFinite_mulByN_of_isUnit [LocallyOfFiniteType G.hom] [IsProper G.hom]
    (n : ℕ) (hn : IsUnit (n : R)) : IsFinite (G.mulByN n) := by
  haveI : LocallyQuasiFinite (G.mulByN n) :=
    G.locallyQuasiFinite_mulByN_of_isUnit n hn
  haveI : IsProper (G.mulByN n ≫ G.hom) := by
    rw [G.mulByN_comp_hom n]
    infer_instance
  haveI : IsProper (G.mulByN n) := IsProper.of_comp _ G.hom
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- The actual intrinsic kernel is finite over the base: its structure map is
the literal base change of the proved finite multiplication map. -/
theorem isFinite_torsion_of_isUnit [LocallyOfFiniteType G.hom] [IsProper G.hom]
    (n : ℕ) (hn : IsUnit (n : R)) : IsFinite (G.torsion n).hom := by
  haveI : IsFinite (G.mulByN n) := G.isFinite_mulByN_of_isUnit n hn
  change IsFinite (pullback.snd (G.mulByN n) G.one)
  infer_instance

end VasiuICM.CommGroupSchemeOver

