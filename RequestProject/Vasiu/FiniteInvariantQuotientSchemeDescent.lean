import RequestProject.Vasiu.FiniteInvariantQuotientLocalSchemeDescent
import RequestProject.Vasiu.FiniteInvariantQuotientOrbitFibers
import RequestProject.Vasiu.InvariantClosedQuotientOpen
import RequestProject.Vasiu.OpenLocalSchemeMapDescent

/-! arbitrary-scheme universality of the actual finite invariant
quotient. Every local map is produced. No freeness, flatness, separatedness,
regularity, group-order inversion, or categorical quotient premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace VasiuICM.FiniteGroupQuotient
variable (O A : Type) [CommRing O] [CommRing A] [Algebra O A]
variable (G : Type) [Group G] [Finite G] [MulSemiringAction G A] [SMulCommClass G O A]
local notation "B" => invariantSubalgebra O A G
local notation "q" => quotientProj O A G
variable {Z : Scheme} (f : affineModel A ⟶ Z)
variable (hf : ∀ g : G, (specAction O A G g).toHom ≫ f = f)
include hf

 theorem invariantMap_eq_on_quotient_fibers (x y : affineModel A) (hxy : q x = q y) :
    f x = f y := by
  obtain ⟨g,hg⟩ := (quotientProj_fiber_iff_orbit O A G x y).mp hxy
  rw [hg]
  simpa only [Scheme.Hom.comp_apply] using!
    (congrArg (fun k : affineModel A ⟶ Z => k x) (hf g)).symm

/-- Direct point-action version avoids installing a second global action
instance on the original spectrum. -/
 theorem invariantMap_saturated_preimage (W : Z.Opens) :
    q ⁻¹' invariantClosedQuotientOpenSet q f (W : Set Z) = f ⁻¹' (W : Set Z) := by
  ext x
  change (q x ∉ q '' (f ⁻¹' (W : Set Z))ᶜ) ↔ f x ∈ W
  constructor
  · intro hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩
  · intro hx
    rintro ⟨y,hy,heq⟩
    apply hy
    change f y ∈ W
    rw [←invariantMap_eq_on_quotient_fibers O A G f hf x y heq.symm]
    exact hx

 theorem invariantMap_exists_principal_affine_target (y : quotientScheme O A G) :
    ∃ (s : B) (W : Z.Opens), IsAffineOpen W ∧ y ∈ PrimeSpectrum.basicOpen s ∧
      Set.range (invariantPrincipalSourceInclusion O A G s ≫ f) ⊆ Set.range W.ι := by
  classical
  obtain ⟨x,rfl⟩ := quotientProj_points_surjective O A G y
  obtain ⟨W,hW,hxW,_⟩ := exists_isAffineOpen_mem_and_subset
    (X:=Z) (x:=f x) (U:=⊤) (by trivial)
  let S : Set (quotientScheme O A G) := invariantClosedQuotientOpenSet q f (W : Set Z)
  have hS : IsOpen S := invariantClosedQuotientOpenSet_isOpen q
    (quotientProj_isClosedMap O A G) f f.continuous (W : Set Z) W.isOpen
  have hpre := invariantMap_saturated_preimage O A G f hf W
  have hxS : q x ∈ S := by
    change x ∈ q ⁻¹' S
    rw [hpre]
    exact hxW
  obtain ⟨_,⟨s,rfl⟩,hxs,hsS⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hS (q x) hxS
  refine ⟨s,W,hW,hxs,?_⟩
  rintro _ ⟨z,rfl⟩
  rw [Scheme.Opens.range_ι]
  change f (invariantPrincipalSourceInclusion O A G s z) ∈ W
  have hzV : invariantPrincipalSourceInclusion O A G s z ∈
      q ⁻¹ᵁ PrimeSpectrum.basicOpen s := by
    have hzR : invariantPrincipalSourceInclusion O A G s z ∈
        Set.range (invariantPrincipalSourceInclusion O A G s) := ⟨z,rfl⟩
    rw [invariantPrincipalSourceInclusion_range, Scheme.Opens.range_ι] at hzR
    exact hzR
  have hzS : q (invariantPrincipalSourceInclusion O A G s z) ∈ S := hsS hzV
  have hzpre : invariantPrincipalSourceInclusion O A G s z ∈ q ⁻¹' S := hzS
  rw [hpre] at hzpre
  exact hzpre

/-- Final nonfree finite invariant quotient endpoint for ALL scheme targets. -/
theorem quotientProj_descent_arbitrary_scheme :
    ∃! h : quotientScheme O A G ⟶ Z, q ≫ h = f := by
  classical
  letI : Surjective q := invariantQuotientProjection_surjective O A G
  letI : IsSchemeTheoreticallyDominant q :=
    schemeTheoreticallyDominant_Spec_map (quotientRingHom O A G)
      (algebraMap_invariantSubalgebra_injective O A G)
  letI : QuasiCompact q := inferInstance
  choose s W hW hmem hr using invariantMap_exists_principal_affine_target O A G f hf
  let U : (quotientScheme O A G) → (quotientScheme O A G).Opens :=
    fun y => PrimeSpectrum.basicOpen (s y)
  have hcover : IsOpenCover U := by
    apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y,hmem y⟩
  apply unique_descent_of_openLocal_descents q f U hcover
  intro y
  exact invariantPrincipal_localScheme_descent O A G (s y) f hf (W y) (hW y) (hr y)

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.invariantMap_exists_principal_affine_target
#print axioms VasiuICM.FiniteGroupQuotient.quotientProj_descent_arbitrary_scheme
