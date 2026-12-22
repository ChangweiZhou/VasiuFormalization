import RequestProject.Vasiu.PositiveDiagonalNativeUnitInvariantDescent
import RequestProject.Vasiu.PositiveDiagonalNativeHigherQuotientComparison

/-! Unit-reindexed higher quotient on the SAME original source and target.
The receiver is an exact original SECTION readback for the lowered first
marking; the kernel splitting, native quotient comparison and group laws
are proved, not supplied. The diagonal-unit marking arithmetic discharges
this readback in the original finite source application. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeUnitHigherComparisonElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)
variable [NeZero d] (N : ℕ) [NeZero N] (hd2 : 2 ≤ d)
  (hu : IsUnit ((d*(3*N):ℕ):ℂ))
  (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (projectiveCommGroupScheme (model J)).hom)
  (hb : (projectiveCommGroupScheme (model J)).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B)
  (u : (ZMod (d*(3*N)))ˣ)
  (hfirst : nativeCyclicHigherKernelFirst (model J) N A =
    affinePointToSection (model J) (uniformizationAddHom J ((u.val.val:ℂ)/(d:ℂ))))

include hfirst in
theorem unitHigherQuotient_comparison :
    ∃ E : Grp.mk (nativeCyclicHigherMarkedFamily (model J) d N hd2 hu A B hb).family.toCommGroupSchemeOver.overObj ≅
      Grp.mk (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).overObj,
      (nativeCyclicHigherMarkedHom (model J) d N hd2 hu A B hb).left ≫ E.hom.hom.hom.left = M.hom := by
  let W := model J
  let G := projectiveCommGroupScheme W
  let H := (nativeCyclicHigherMarkedFamily W d N hd2 hu A B hb).family.toCommGroupSchemeOver
  let K := projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))
  let q := nativeCyclicHigherMarkedHom W d N hd2 hu A B hb
  let r : G.overObj ⟶ K.overObj := Over.homMk M.hom M.over_base
  letI : IsMonHom r := M.group
  let P := nativeCyclicHigherKernelFirst W N A
  let a : Unit → (projectiveScheme W ⟶ projectiveScheme W) :=
    fun _ => (G.sectionTranslationIso P).hom
  have ha : a () = (affinePointTranslationIso W
      (uniformizationAddHom J ((u.val.val:ℂ)/(d:ℂ)))).hom := by
    dsimp only [a,P]
    rw [hfirst]
    rfl
  have hq : a () ≫ q.left = q.left :=
    G.sectionTranslation_comp_of_killed H q P
      (nativeCyclicHigherMarkedHom_first_killed W d N hd2 hu A B hb)
  have hp : positiveDiagonalPeriodCurvePointHom J d hd
      (uniformizationAddHom J ((u.val.val:ℂ)/(d:ℂ))) = 0 := by
    apply (positiveDiagonalPeriodCurvePointHom_kernel J d hd _).mpr
    refine ⟨(u.val.val:ℤ),?_⟩
    rw [← map_zsmul]
    congr 1
    simp only [zsmul_eq_mul,Int.cast_natCast]
    ring
  have hk : (affinePointToSection W (uniformizationAddHom J ((u.val.val:ℂ)/(d:ℂ)))).val ≫ M.hom =
      yOriginSection (model (positiveDiagonalPeriodHodge J d hd)) := by
    rw [M.point,hp,affinePointToSection_zero]
  have hM : a () ≫ M.hom = M.hom := by
    rw [ha]
    exact affinePointTranslation_comp_of_killed W (model (positiveDiagonalPeriodHodge J d hd))
      M.hom M.over_base _ hk
  have dq : ∀ {Z : Scheme} (f : projectiveScheme W ⟶ Z),
      (∀ i : Unit, a i ≫ f = f) → ∃! h, q.left ≫ h = f := by
    intro Z f hf
    exact nativeCyclicHigherMarkedHom_generator_descent W d N hd2 hu A B hb f (hf ())
  have dM : ∀ {Z : Scheme} (f : projectiveScheme W ⟶ Z),
      (∀ i : Unit, a i ≫ f = f) → ∃! h, M.hom ≫ h = f := by
    intro Z f hf
    apply M.unit_generator_invariant_descent (3*N) u f
    rw [← ha]
    exact hf ()
  obtain ⟨e,he,_⟩ := uniqueInvariantDescentComparison_exists_iso (Iso.refl (projectiveScheme W))
    q.left M.hom a a (fun _ => hq) (fun _ => hM) (fun _ => by simp) dq dM
  have he' : q.left ≫ e.hom = r.left := by simpa using! he
  have hgeo := nativeCyclicHigherMarkedHom_finiteEtale_surjective W d N hd2 hu A B hb
  letI : Etale q.left := hgeo.2.1
  letI : Surjective q.left := hgeo.2.2
  let E := G.etaleQuotientComparisonGroupIso H K q r e he'
  refine ⟨E,?_⟩
  change q.left ≫ (G.etaleQuotientComparisonGroupIso H K q r e he').hom.hom.hom.left = M.hom
  rw [CommGroupSchemeOver.etaleQuotientComparisonGroupIso_hom_left]
  exact he'
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.unitHigherQuotient_comparison
