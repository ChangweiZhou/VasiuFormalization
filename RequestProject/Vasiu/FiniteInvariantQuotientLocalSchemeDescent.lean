import RequestProject.Vasiu.FiniteInvariantQuotientPrincipalAction

/-! produced local scheme descent on one invariant basic open,
using a genuine affine target chart. No supplied local descent. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.FiniteGroupQuotient
open FiniteInvariantLocalization
variable (O A : Type) [CommRing O] [CommRing A] [Algebra O A]
variable (G : Type) [Group G] [Finite G] [MulSemiringAction G A] [SMulCommClass G O A]
variable (s : invariantSubalgebra O A G)
local notation "AS" => invariantPrincipalSource O A G s
local notation "q" => quotientProj O A G
local notation "U" => (PrimeSpectrum.basicOpen s : Scheme.Opens (quotientScheme O A G))
local notation "V" => q ⁻¹ᵁ U

 theorem invariantPrincipal_localScheme_descent {Z : Scheme} (f : affineModel A ⟶ Z)
    (hf : ∀ g : G, (specAction O A G g).toHom ≫ f = f)
    (W : Z.Opens) (hW : IsAffineOpen W)
    (hr : Set.range (invariantPrincipalSourceInclusion O A G s ≫ f) ⊆ Set.range W.ι) :
    ∃ h : (Scheme.Opens.toScheme (X:=quotientScheme O A G) U) ⟶ Z, (q ∣_ U) ≫ h = (Scheme.Opens.ι (X:=affineModel A) V) ≫ f := by
  let F := invariantPrincipalTargetOpenLift O A G s f W hr
  have hF (g : G) :
      Spec.map (CommRingCat.ofHom (awayActionMap (S:=AS) (s : A) s.property g)) ≫
        (F ≫ hW.isoSpec.hom) = F ≫ hW.isoSpec.hom := by
    rw [←Category.assoc]
    exact congrArg (fun k => k ≫ hW.isoSpec.hom)
      (invariantPrincipalTargetOpenLift_invariant O A G s f hf W hr g)
  obtain ⟨h,hfac,_⟩ := invariantPrincipal_affine_descent O A G s Γ(Z,W)
    (F ≫ hW.isoSpec.hom) hF
  let H := h ≫ hW.isoSpec.inv ≫ W.ι
  have hH : Spec.map (CommRingCat.ofHom (invariantPrincipalInclusion O A G s)) ≫ H =
      invariantPrincipalSourceInclusion O A G s ≫ f := by
    calc
      _ = F ≫ W.ι := by
        simpa only [H, Category.assoc, Iso.hom_inv_id_assoc] using!
          congrArg (fun k => k ≫ hW.isoSpec.inv ≫ W.ι) hfac
      _ = _ := invariantPrincipalTargetOpenLift_fac O A G s f W hr
  let eX := invariantPrincipalSourceOpenIso O A G s
  let eY := invariantPrincipalTargetOpenIso O A G s
  refine ⟨eY.inv ≫ H, ?_⟩
  apply (cancel_epi eX.hom).mp
  rw [←Category.assoc,invariantPrincipalOpen_square]
  dsimp only [eX,eY]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [hH,←Category.assoc,invariantPrincipalSourceOpenIso_hom_inclusion]

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.invariantPrincipal_localScheme_descent
