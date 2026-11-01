import RequestProject.Reuse.FlatGenericDensitySchemeCore
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Narrow extraction of the actual generic-fibre density argument from
RequestProject/Conditional/Va3FlatGenericFibreDensity.lean, M1156 commit
2b51888f6e779eda387fedead8a0914b063ce5ed, blob
27a63f4a503aa0b1269bf9e94672657552f4a35b.
The original genericFibreProj is unfolded to its literal pullback.fst and the
original genericInclusion to Spec.map(algebraMap O (FractionRing O)).
The original DVR/flatness assumptions and actual schemes are unchanged.
The auxiliary generic-inclusion open immersion is proved here directly from
the original proof's FractionRing-as-uniformizer-localization argument, avoiding
unrelated normal-clopen and regular-local imports. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.Limits
namespace VasiuICM

theorem denseRange_literalGenericFibreProj_of_flat
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of O)) [Flat f] :
    DenseRange (pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))).base := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖ0 : ϖ ∈ nonZeroDivisors O := mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero
  have hle : Submonoid.powers ϖ ≤ nonZeroDivisors O :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hϖ.ne_zero
  have hdvd : ∀ n ∈ nonZeroDivisors O, ∃ m ∈ Submonoid.powers ϖ, n ∣ m := by
    intro n hn
    have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn0 hϖ
    refine ⟨ϖ ^ k, ⟨k, rfl⟩, ⟨((u⁻¹ : Oˣ) : O), ?_⟩⟩
    rw [mul_comm ((u : O)) (ϖ ^ k), mul_assoc]
    simp
  haveI : IsLocalization.Away ϖ (FractionRing O) :=
    (IsLocalization.iff_of_le_of_exists_dvd (M := Submonoid.powers ϖ)
      (S := FractionRing O) (nonZeroDivisors O) hle hdvd).2 inferInstance
  let g : Spec (CommRingCat.of (FractionRing O)) ⟶ Spec (CommRingCat.of O) :=
    Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))
  haveI : IsOpenImmersion g := IsOpenImmersion.of_isLocalization ϖ
  change DenseRange (pullback.fst f g).base
  have hrange : Set.range (pullback.fst f g).base =
      ((f ⁻¹ᵁ g.opensRange : Y.Opens) : Set Y) :=
    IsOpenImmersion.range_pullbackFst g f
  have hgen : g.opensRange =
      (Spec (CommRingCat.of O)).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ) := by
    have hb : (Spec (CommRingCat.of O)).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ) = PrimeSpectrum.basicOpen ϖ :=
      basicOpen_eq_of_affine (R := CommRingCat.of O) ϖ
    refine TopologicalSpace.Opens.ext ?_
    rw [hb]
    show Set.range g.base = _
    exact PrimeSpectrum.localization_away_comap_range (FractionRing O) ϖ
  rw [DenseRange, hrange, hgen, Scheme.preimage_basicOpen]
  exact RecoveredFlatGenericDensity.dense_basicOpen_appTop_of_flat f hϖ0

end VasiuICM
#print axioms VasiuICM.denseRange_literalGenericFibreProj_of_flat
