import RequestProject.Reuse.AtPrimeNativeGroupExtension
import RequestProject.Reuse.AtPrimeNativeGlobalSpecComparison
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable (G : GroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
variable [IsNoetherianRing (Localization.AtPrime q)]
variable (hx : IsSMulRegular (Localization.AtPrime q) x)
variable (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
variable (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span {x,y})
local notation "E" => atPrimeNativeGroupExtension R q x y G hx hy hm
set_option quotPrecheck false in
local notation "j" => (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι

theorem atPrimeNativeGroupExtension_finite_flat_lfp :
    IsFinite (E).hom ∧ Flat (E).hom ∧ LocallyOfFinitePresentation (E).hom :=
  nativeGlobalSpecMap_finite_flat_lfp (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ j)
    (atPrimeNativeGlobalSections_finite_free R q x y G.hom hx hy hm)

theorem atPrimeNativeGroupExtension_isPullback :
    IsPullback G.carrier.toSpecΓ G.hom (E).hom j :=
  atPrimeNativeGlobalSpec_isPullback R q x y G.hom

theorem atPrimeNativeGroupExtension_one_restriction :
    j ≫ (E).one = G.one ≫ G.carrier.toSpecΓ :=
  atPrimeNativeGroupOne_restriction R q x y G hx hy

theorem atPrimeNativeGroupExtension_inv_restriction :
    G.carrier.toSpecΓ ≫ (E).inv = G.inv ≫ G.carrier.toSpecΓ :=
  atPrimeNativeGroupInv_restriction R q x y G

theorem atPrimeNativeGroupExtension_mul_restriction :
    atPrimeNativeProductToGlobal R q x y G.hom ≫ (E).mul = G.mul ≫ G.carrier.toSpecΓ :=
  atPrimeNativeGroupMul_restriction R q x y G hx hy hm

/-- The packaged model really restricts to the original group, with literal comparison maps. -/
theorem atPrimeNativeGroupExtension_certificate :
    (E).carrier = Spec Γ(G.carrier,⊤) ∧
    IsFinite (E).hom ∧ Flat (E).hom ∧ LocallyOfFinitePresentation (E).hom ∧
    ∃ (a : G.carrier ⟶ (E).carrier) (ha : a ≫ (E).hom = G.hom ≫ j),
      IsPullback a G.hom (E).hom j ∧
      j ≫ (E).one = G.one ≫ a ∧
      a ≫ (E).inv = G.inv ≫ a ∧
      pullback.map G.hom G.hom (E).hom (E).hom a a j ha.symm ha.symm ≫ (E).mul = G.mul ≫ a := by
  have hprops := atPrimeNativeGroupExtension_finite_flat_lfp R q x y G hx hy hm
  refine ⟨rfl, hprops.1, hprops.2.1, hprops.2.2,
    G.carrier.toSpecΓ, nativeGlobalToSpec_over _ (G.hom ≫ j),
    atPrimeNativeGroupExtension_isPullback R q x y G hx hy hm,
    atPrimeNativeGroupExtension_one_restriction R q x y G hx hy hm,
    atPrimeNativeGroupExtension_inv_restriction R q x y G hx hy hm, ?_⟩
  exact atPrimeNativeGroupExtension_mul_restriction R q x y G hx hy hm
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroupExtension_certificate
