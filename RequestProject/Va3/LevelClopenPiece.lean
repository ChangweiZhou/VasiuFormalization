import RequestProject.Va3.PiNormalLocal
import RequestProject.Conditional.Va3FlatGenericFibreDensity

/-!
# Clopen pieces of the generic fibre of a `π`-normal scheme over a DVR

`fY : Y ⟶ Spec O` over a discrete valuation ring with uniformizer `ϖ`, `π` the image of `ϖ`. When `fY` is
`π`-normal (Va3 uses smoothness, or OPEN-7 at every level of a full model with finite transitions), the
closure in `Y` of the image of an open and closed piece `Z` of the generic fibre is open and closed and
meets the generic fibre in the image of `Z` (`isClopen_closure_image`).
-/

noncomputable section

namespace VasiuICM.Va3.LevelPiece

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.ICMGeometry VasiuICM.FlatTorsion

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

/-- The generic point of `Spec O` is the basic open of a uniformizer. -/
theorem opensRange_genericInclusion (hϖ : Irreducible ϖ) :
    haveI := genericInclusion_isOpenImmersion O
    (genericInclusion O).opensRange =
      (baseScheme O).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ) := by
  haveI := genericInclusion_isOpenImmersion O
  have hb : (baseScheme O).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ) =
      PrimeSpectrum.basicOpen ϖ := basicOpen_eq_of_affine (R := CommRingCat.of O) ϖ
  refine TopologicalSpace.Opens.ext ?_
  rw [hb]
  show Set.range (genericInclusion O).base = _
  letI : Algebra O (FractionRing O) := OreLocalization.instAlgebra
  haveI : IsFractionRing O (FractionRing O) :=
    Localization.isLocalization (R := O) (M := nonZeroDivisors O)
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
  exact PrimeSpectrum.localization_away_comap_range (FractionRing O) ϖ

/-- The generic fibre of `Y` is the basic open of the pulled-back uniformizer. -/
theorem range_genericFibreProj (hϖ : Irreducible ϖ) {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O) :
    Set.range (genericFibreProj fY).base =
      (Y.basicOpen (fY.appTop ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ)) : Set Y) := by
  haveI := genericInclusion_isOpenImmersion O
  have hrange : Set.range (genericFibreProj fY).base =
      ((fY ⁻¹ᵁ (genericInclusion O).opensRange : Y.Opens) : Set Y) :=
    IsOpenImmersion.range_pullbackFst (genericInclusion O) fY
  rw [hrange, opensRange_genericInclusion hϖ]
  exact congrArg (fun U : Y.Opens => (U : Set Y))
    (Scheme.preimage_basicOpen (Y := baseScheme O) fY
      (U := ⊤) ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ))

/-- **The closure of a clopen generic piece is clopen** (`π`-normal case). -/
theorem isClopen_closure_image (hϖ : Irreducible ϖ) {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O)
    (hpn : PiNormal fY ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ))
    (Z : Set (genericFibre fY)) (hZ : IsClopen Z) :
    IsClopen (closure ((genericFibreProj fY).base '' Z)) ∧
      closure ((genericFibreProj fY).base '' Z) ∩ Set.range (genericFibreProj fY).base =
        (genericFibreProj fY).base '' Z := by
  haveI := genericInclusion_isOpenImmersion O
  have : IsOpenImmersion (genericFibreProj fY) := by
    show IsOpenImmersion (pullback.fst fY (genericInclusion O)); infer_instance
  set π := (Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ
  set e := (genericFibreProj fY).base
  have hemb := (genericFibreProj fY).isOpenEmbedding
  have hD := range_genericFibreProj hϖ fY
  have htors := htors_of_piNormal fY π hpn
  have hcl := hclosed_of_piNormal fY π hpn
  have hdense := dense_basicOpen_of_torsion (fY.appTop π) htors
  have hZo : IsOpen (e '' Z) := hemb.isOpenMap _ hZ.isOpen
  have hZD : e '' Z ⊆ Y.basicOpen (fY.appTop π) := by
    rw [← hD]; exact Set.image_subset_range _ _
  have hZF : e '' Z = closure (e '' Z) ∩ Y.basicOpen (fY.appTop π) := by
    refine Set.Subset.antisymm (fun x hx => ⟨subset_closure hx, hZD hx⟩) ?_
    rintro x ⟨hxc, hxD⟩
    rw [← hD] at hxD
    obtain ⟨z, rfl⟩ := hxD
    have : z ∈ closure Z := by
      rw [hemb.isInducing.closure_eq_preimage_closure_image]; exact hxc
    rw [hZ.isClosed.closure_eq] at this
    exact ⟨z, this, rfl⟩
  have key := VasiuICM.IntegralBirational.isClopen_closure_of_piNormal (fY.appTop π) htors hcl
    (fun V _ x hx => mem_closure_iff.2 fun o ho hxo => by
      obtain ⟨y, hy, hyD⟩ := dense_iff_inter_open.1 hdense (o ∩ V) (ho.inter V.isOpen) ⟨x, hxo, hx⟩
      exact ⟨y, hy.1, hy.2, hyD⟩)
    (e '' Z) hZo hZD _ isClosed_closure hZF
  rw [hD]
  exact key

end VasiuICM.Va3.LevelPiece
