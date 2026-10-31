import RequestProject.Vasiu.FiniteInvariantQuotientPrincipalAffineDescent
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! actual principal-open/localization comparison and action
squares. The comparison is constructed from equal open-immersion ranges;
no supplied geometric comparison and no quotient universality is assumed.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.FiniteGroupQuotient
open FiniteInvariantLocalization
variable (O A : Type) [CommRing O] [CommRing A] [Algebra O A]
variable (G : Type) [Group G] [Finite G] [MulSemiringAction G A] [SMulCommClass G O A]
variable (s : invariantSubalgebra O A G)
local notation "B" => invariantSubalgebra O A G
local notation "AS" => invariantPrincipalSource O A G s
local notation "BS" => invariantPrincipalTarget O A G s
local notation "q" => quotientProj O A G
local notation "U" => (PrimeSpectrum.basicOpen s : Scheme.Opens (quotientScheme O A G))
local notation "V" => q ⁻¹ᵁ U

def invariantPrincipalSourceInclusion : Spec (CommRingCat.of AS) ⟶ affineModel A :=
  Spec.map (CommRingCat.ofHom (algebraMap A AS))
def invariantPrincipalTargetInclusion : Spec (CommRingCat.of BS) ⟶ quotientScheme O A G :=
  Spec.map (CommRingCat.ofHom (algebraMap B BS))

local instance sourceInclusion_open : IsOpenImmersion (invariantPrincipalSourceInclusion O A G s) := by
  unfold invariantPrincipalSourceInclusion
  infer_instance
local instance targetInclusion_open : IsOpenImmersion (invariantPrincipalTargetInclusion O A G s) := by
  unfold invariantPrincipalTargetInclusion
  infer_instance

theorem invariantPrincipalSourceInclusion_range :
    Set.range (invariantPrincipalSourceInclusion O A G s) = Set.range (Scheme.Opens.ι (X:=affineModel A) V) := by
  rw [Scheme.Opens.range_ι]
  change Set.range (PrimeSpectrum.comap (algebraMap A AS)) =
    (PrimeSpectrum.comap (algebraMap B A)) ⁻¹' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum B))
  rw [PrimeSpectrum.localization_away_comap_range AS (s : A)]
  rfl

theorem invariantPrincipalTargetInclusion_range :
    Set.range (invariantPrincipalTargetInclusion O A G s) = Set.range (Scheme.Opens.ι (X:=quotientScheme O A G) U) := by
  rw [Scheme.Opens.range_ι]
  exact PrimeSpectrum.localization_away_comap_range BS s

/-- Canonical comparison with exact readback to the ORIGINAL source. -/
def invariantPrincipalSourceOpenIso : Spec (CommRingCat.of AS) ≅ (Scheme.Opens.toScheme (X:=affineModel A) V) :=
  IsOpenImmersion.isoOfRangeEq (invariantPrincipalSourceInclusion O A G s) (Scheme.Opens.ι (X:=affineModel A) V)
    (invariantPrincipalSourceInclusion_range O A G s)
def invariantPrincipalTargetOpenIso : Spec (CommRingCat.of BS) ≅ (Scheme.Opens.toScheme (X:=quotientScheme O A G) U) :=
  IsOpenImmersion.isoOfRangeEq (invariantPrincipalTargetInclusion O A G s) (Scheme.Opens.ι (X:=quotientScheme O A G) U)
    (invariantPrincipalTargetInclusion_range O A G s)

@[reassoc] theorem invariantPrincipalSourceOpenIso_hom_inclusion :
    (invariantPrincipalSourceOpenIso O A G s).hom ≫ (Scheme.Opens.ι (X:=affineModel A) V) =
      invariantPrincipalSourceInclusion O A G s :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
@[reassoc] theorem invariantPrincipalSourceOpenIso_inv_inclusion :
    (invariantPrincipalSourceOpenIso O A G s).inv ≫ invariantPrincipalSourceInclusion O A G s = (Scheme.Opens.ι (X:=affineModel A) V) :=
  IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
@[reassoc] theorem invariantPrincipalTargetOpenIso_hom_inclusion :
    (invariantPrincipalTargetOpenIso O A G s).hom ≫ (Scheme.Opens.ι (X:=quotientScheme O A G) U) =
      invariantPrincipalTargetInclusion O A G s :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem invariantPrincipalInclusion_original_square :
    invariantPrincipalSourceInclusion O A G s ≫ q =
      Spec.map (CommRingCat.ofHom (invariantPrincipalInclusion O A G s)) ≫
        invariantPrincipalTargetInclusion O A G s := by
  rw [invariantPrincipalSourceInclusion,quotientProj,invariantPrincipalTargetInclusion,
    ← Spec.map_comp,← Spec.map_comp]
  congr 1
  ext a
  change algebraMap A AS (a : A) =
    invariantPrincipalInclusion O A G s (algebraMap B BS a)
  exact (IsLocalization.map_eq (M:=Submonoid.powers s)
    (T:=Submonoid.powers ((algebraMap B A) s)) (S:=BS)
    (Q:=Localization.Away ((algebraMap B A) s))
    (g:=algebraMap B A) (by
      intro x hx
      obtain ⟨n,rfl⟩ := hx
      change (algebraMap B A) (s^n) ∈ Submonoid.powers ((algebraMap B A) s)
      rw [map_pow]
      exact ⟨n,rfl⟩) a).symm

theorem invariantPrincipalOpen_square :
    (invariantPrincipalSourceOpenIso O A G s).hom ≫ (q ∣_ U) =
      Spec.map (CommRingCat.ofHom (invariantPrincipalInclusion O A G s)) ≫
        (invariantPrincipalTargetOpenIso O A G s).hom := by
  apply (cancel_mono (Scheme.Opens.ι (X:=quotientScheme O A G) U)).mp
  rw [Category.assoc,morphismRestrict_ι,←Category.assoc,
    invariantPrincipalSourceOpenIso_hom_inclusion,Category.assoc,
    invariantPrincipalTargetOpenIso_hom_inclusion]
  exact invariantPrincipalInclusion_original_square O A G s

/-- Over-aware version of the principal-open arrow iso, with both inclusion
readbacks exposed above. It is constructed, never supplied. -/
def invariantPrincipalExactArrowIso :
    Arrow.mk (Spec.map (CommRingCat.ofHom (invariantPrincipalInclusion O A G s))) ≅
      Arrow.mk (q ∣_ U) :=
  Arrow.isoMk (invariantPrincipalSourceOpenIso O A G s)
    (invariantPrincipalTargetOpenIso O A G s)
    (invariantPrincipalOpen_square O A G s)

/-- The localized ring map for g corresponds to the ORIGINAL scheme action
of g inverse, exactly as in the project's contravariant `specAction`. -/
theorem invariantPrincipalAction_original_square (g : G) :
    Spec.map (CommRingCat.ofHom (awayActionMap (S:=AS) (s : A) s.property g)) ≫
        invariantPrincipalSourceInclusion O A G s =
      invariantPrincipalSourceInclusion O A G s ≫ (specAction O A G g⁻¹).toHom := by
  rw [invariantPrincipalSourceInclusion,specAction_toHom,inv_inv,
    ← Spec.map_comp,← Spec.map_comp]
  congr 1
  ext a
  exact awayActionMap_algebraMap (S:=AS) (s : A) s.property g a

/-- Restricting an ORIGINAL invariant morphism, then passing through the
produced source-open iso, is literally pullback along the localization map. -/
theorem invariantPrincipalSourceOpenIso_restricted_map {Z : Scheme} (f : affineModel A ⟶ Z) :
    (invariantPrincipalSourceOpenIso O A G s).hom ≫ ((Scheme.Opens.ι (X:=affineModel A) V) ≫ f) =
      invariantPrincipalSourceInclusion O A G s ≫ f := by
  rw [←Category.assoc,invariantPrincipalSourceOpenIso_hom_inclusion]

theorem invariantPrincipal_original_invariant {Z : Scheme} (f : affineModel A ⟶ Z)
    (hf : ∀ g : G, (specAction O A G g).toHom ≫ f = f) (g : G) :
    Spec.map (CommRingCat.ofHom (awayActionMap (S:=AS) (s : A) s.property g)) ≫
        (invariantPrincipalSourceInclusion O A G s ≫ f) =
      invariantPrincipalSourceInclusion O A G s ≫ f := by
  rw [←Category.assoc,invariantPrincipalAction_original_square,Category.assoc,hf]

/-- The actual factor into a chosen target open inherits localized
invariance. The range premise is the ordinary condition to restrict f. -/
def invariantPrincipalTargetOpenLift {Z : Scheme} (f : affineModel A ⟶ Z)
    (W : Z.Opens)
    (hW : Set.range (invariantPrincipalSourceInclusion O A G s ≫ f) ⊆ Set.range W.ι) :
    Spec (CommRingCat.of AS) ⟶ W.toScheme :=
  IsOpenImmersion.lift W.ι (invariantPrincipalSourceInclusion O A G s ≫ f) hW

@[reassoc] theorem invariantPrincipalTargetOpenLift_fac {Z : Scheme} (f : affineModel A ⟶ Z)
    (W : Z.Opens)
    (hW : Set.range (invariantPrincipalSourceInclusion O A G s ≫ f) ⊆ Set.range W.ι) :
    invariantPrincipalTargetOpenLift O A G s f W hW ≫ W.ι =
      invariantPrincipalSourceInclusion O A G s ≫ f :=
  IsOpenImmersion.lift_fac _ _ _

theorem invariantPrincipalTargetOpenLift_invariant {Z : Scheme} (f : affineModel A ⟶ Z)
    (hf : ∀ g : G, (specAction O A G g).toHom ≫ f = f)
    (W : Z.Opens)
    (hW : Set.range (invariantPrincipalSourceInclusion O A G s ≫ f) ⊆ Set.range W.ι)
    (g : G) :
    Spec.map (CommRingCat.ofHom (awayActionMap (S:=AS) (s : A) s.property g)) ≫
      invariantPrincipalTargetOpenLift O A G s f W hW =
        invariantPrincipalTargetOpenLift O A G s f W hW := by
  apply (cancel_mono W.ι).mp
  simp only [Category.assoc,invariantPrincipalTargetOpenLift_fac]
  exact invariantPrincipal_original_invariant O A G s f hf g

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.invariantPrincipalExactArrowIso
#print axioms VasiuICM.FiniteGroupQuotient.invariantPrincipalAction_original_square
#print axioms VasiuICM.FiniteGroupQuotient.invariantPrincipalTargetOpenLift_invariant
