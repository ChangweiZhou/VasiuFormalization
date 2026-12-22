import RequestProject.Vasiu.ModularCurveLiteralBoundary

/-! Exact generic arithmetic-base and pullback helpers, separated from old
finite-EP model producers. No extension property or normalization claim. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
namespace VasiuICM.StandardModularFixedModelBoundary
/-- The arithmetic generic base, viewed as a generic scheme over itself.  This
is the value of the fixed interpretation at reflex primes other than the fixed
modular one. -/
def pointVariety (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    GenericShimuraVariety E w where
  testClass := ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  carrier := ICMGeometry.genericBase w.localRing
  structureMorphism := 𝟙 _

/-- **All reflex primes compared by the modular boundary coincide.**

Every reflex field of the modular Shimura boundary is the one computed field
`E(G^ad, X^ad)`, so an inclusion of reflex fields is the identity and the
lying-over relation of a finite map of modular Shimura quadruples degenerates
to equality of the two prime records. -/
theorem primeDatum_eq_of_liesOver {E : ReflexNumberField}
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w) :
    v = w := by
  have hid : ReflexNumberField.ringOfIntegersHom h = RingHom.id _ := rfl
  rw [ReflexPrimeDatum.LiesOver, hid, Ideal.comap_id] at hlo
  cases v
  cases w
  simpa using! hlo

/-- The fraction-field map attached to a prime lying over itself is the
identity. -/
theorem fractionRingHom_self {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    {h : E.field ≤ E.field} (hlo : v.LiesOver h v) :
    ReflexPrimeDatum.fractionRingHom hlo = RingHom.id (FractionRing v.localRing) := by
  have hloc : ReflexPrimeDatum.localizationHom hlo = RingHom.id v.localRing := by
    rw [ReflexPrimeDatum.localizationHom_eq_localRingEquivOfEq h rfl hlo]
    rfl
  have he : ∀ x : v.localRing,
      v.localFractionEquiv.symm
          (algebraMap v.localRing (FractionRing (NumberField.RingOfIntegers E.field)) x)
        = algebraMap v.localRing (FractionRing v.localRing) x := by
    intro x
    rw [← ReflexPrimeDatum.localFractionEquiv_algebraMap]
    exact v.localFractionEquiv.symm_apply_apply _
  have key : (ReflexPrimeDatum.fractionRingHom hlo).comp
        v.localFractionEquiv.symm.toRingHom =
      (RingHom.id (FractionRing v.localRing)).comp
        v.localFractionEquiv.symm.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors v.localRing)
      (RingHom.ext fun x => ?_)
    show ReflexPrimeDatum.fractionRingHom hlo
        (v.localFractionEquiv.symm
          (algebraMap v.localRing (FractionRing (NumberField.RingOfIntegers E.field)) x))
      = v.localFractionEquiv.symm
          (algebraMap v.localRing (FractionRing (NumberField.RingOfIntegers E.field)) x)
    rw [he x]
    have h1 := ReflexPrimeDatum.fractionRingHom_algebraMap hlo x
    rw [hloc] at h1
    simpa using! h1
  refine RingHom.ext fun z => ?_
  have hz : z = v.localFractionEquiv.symm (v.localFractionEquiv z) :=
    (v.localFractionEquiv.symm_apply_apply z).symm
  rw [hz]
  exact congrArg (fun F : _ →+* _ => F (v.localFractionEquiv z)) key

/-- Hence the arithmetic base map of such a lying-over relation is the
identity morphism of the generic base. -/
theorem specMap_fractionRingHom_self {E : ReflexNumberField}
    {v : ReflexPrimeDatum E} {h : E.field ≤ E.field} (hlo : v.LiesOver h v) :
    Spec.map (CommRingCat.ofHom (ReflexPrimeDatum.fractionRingHom hlo)) =
      𝟙 (ICMGeometry.genericBase v.localRing) := by
  rw [fractionRingHom_self hlo]
  simp [ICMGeometry.genericBase]

/-- Transport of a generic base-change map along an equality of arithmetic base
maps. -/
def transportBaseChangeMap {E F : ReflexNumberField} {v : ReflexPrimeDatum E}
    {w : ReflexPrimeDatum F} {X : GenericShimuraVariety E v}
    {Y : GenericShimuraVariety F w}
    {b b' : ICMGeometry.genericBase w.localRing ⟶ ICMGeometry.genericBase v.localRing}
    (hb : b = b') (F' : GenericShimuraBaseChangeMap X Y b) :
    GenericShimuraBaseChangeMap X Y b' := hb ▸ F'

/-- Transport preserves the property of the comparison morphism being an
isomorphism. -/
theorem transportBaseChangeMap_hom_isIso {E F : ReflexNumberField}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F} {X : GenericShimuraVariety E v}
    {Y : GenericShimuraVariety F w}
    {b b' : ICMGeometry.genericBase w.localRing ⟶ ICMGeometry.genericBase v.localRing}
    (hb : b = b') (F' : GenericShimuraBaseChangeMap X Y b) (hF : IsIso F'.hom) :
    IsIso (transportBaseChangeMap hb F').hom := by
  subst hb
  exact hF

end VasiuICM.StandardModularFixedModelBoundary
namespace VasiuICM.StandardModularCoverNormalizationTrivial
/-- The first projection of a pullback along an isomorphism is an
isomorphism. -/
theorem isIso_pullback_fst {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Z ⟶ Y) [IsIso g] :
    IsIso (pullback.fst f g) := by
  refine ⟨pullback.lift (𝟙 X) (f ≫ inv g) (by simp), ?_, ?_⟩
  · apply pullback.hom_ext
    · simp
    · have hc : pullback.fst f g ≫ f = pullback.snd f g ≫ g := pullback.condition
      simp only [Category.assoc, limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app,
        Category.id_comp]
      rw [← Category.assoc, hc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · simp

end VasiuICM.StandardModularCoverNormalizationTrivial

#print axioms VasiuICM.StandardModularFixedModelBoundary.fractionRingHom_self
#print axioms VasiuICM.StandardModularFixedModelBoundary.transportBaseChangeMap_hom_isIso
#print axioms VasiuICM.StandardModularCoverNormalizationTrivial.isIso_pullback_fst
