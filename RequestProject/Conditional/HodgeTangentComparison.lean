import RequestProject.Conditional.ClosedPointCotangent

/-!
# Common-model comparison for the Hodge cotangent spaces

This file formalizes the linear-algebra content of Lemma `lem:tangent` in
`Vasiu_integral_models_streamlined.tex`: the source and target closed-point
cotangent spaces are compatibly identified with the same Lie quotient model.
-/

universe uO uR uS uL uM uN

namespace VasiuICM

namespace LinearEquiv

/-- **Equal-model linear algebra used in Lemma `lem:tangent`.**

If `eM` and `eN` identify two vector spaces with the same model and `f`
respects those identifications, then `f` itself is a linear equivalence.  Its
bijectivity is derived rather than assumed. -/
noncomputable def of_comp_eq
    {k : Type*} [Field k]
    {M : Type uM} {N : Type uN} {L : Type uL}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    [Module k M] [Module k N] [Module k L]
    (f : M →ₗ[k] N) (eM : M ≃ₗ[k] L) (eN : N ≃ₗ[k] L)
    (h : eN.toLinearMap.comp f = eM.toLinearMap) : M ≃ₗ[k] N := by
  refine {
    toFun := f
    invFun := eM.symm ∘ eN
    map_add' := f.map_add
    map_smul' := f.map_smul
    left_inv := ?_
    right_inv := ?_
  }
  · intro x
    have : eN (f x) = eM x := LinearMap.congr_fun h x
    simp [this]
  · intro y
    have : eN (f (eM.symm (eN y))) = eM (eM.symm (eN y)) := LinearMap.congr_fun h _
    simp at this
    exact this

/-- Application formula for the common-model equivalence in Lemma
`lem:tangent`: its forward map is the original comparison map. -/
@[simp] theorem of_comp_eq_apply
    {k : Type*} [Field k]
    {M : Type uM} {N : Type uN} {L : Type uL}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    [Module k M] [Module k N] [Module k L]
    (f : M →ₗ[k] N) (eM : M ≃ₗ[k] L) (eN : N ≃ₗ[k] L)
    (h : eN.toLinearMap.comp f = eM.toLinearMap) (x : M) :
    of_comp_eq f eM eN h x = f x := by
  rfl

/-- The linear map underlying the common-model equivalence of Lemma
`lem:tangent` is exactly the supplied comparison map. -/
theorem of_comp_eq_toLinearMap
    {k : Type*} [Field k]
    {M : Type uM} {N : Type uN} {L : Type uL}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    [Module k M] [Module k N] [Module k L]
    (f : M →ₗ[k] N) (eM : M ≃ₗ[k] L) (eN : N ≃ₗ[k] L)
    (h : eN.toLinearMap.comp f = eM.toLinearMap) :
    (of_comp_eq f eM eN h).toLinearMap = f := by
  ext x
  rfl

/-- The compatibility with a common model genuinely forces the comparison
map in Lemma `lem:tangent` to be bijective. -/
theorem of_comp_eq_bijective
    {k : Type*} [Field k]
    {M : Type uM} {N : Type uN} {L : Type uL}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    [Module k M] [Module k N] [Module k L]
    (f : M →ₗ[k] N) (eM : M ≃ₗ[k] L) (eN : N ≃ₗ[k] L)
    (h : eN.toLinearMap.comp f = eM.toLinearMap) :
    Function.Bijective f := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : eN (f x) = eN (f y) := by rw [hxy]
    have hxe : eN (f x) = eM x := LinearMap.congr_fun h x
    have hye : eN (f y) = eM y := LinearMap.congr_fun h y
    exact eM.injective (hxe.symm.trans (h1.trans hye))
  · intro y
    use eM.symm (eN y)
    have : eN (f (eM.symm (eN y))) = eM (eM.symm (eN y)) := LinearMap.congr_fun h _
    simp at this ⊢
    exact this

end LinearEquiv

/-- **Concrete cotangent comparison underlying Lemma `lem:tangent`.**

The source states an isomorphism on tangent spaces.  A ring map naturally
induces the covariant map on cotangent spaces, so this structure records the
dual convention: both closed-point cotangent spaces are identified with the
same model (the dual of `𝔤_k/𝔭_k`) and only compatibility is stored.  In the
finite-dimensional source situation this is equivalent to the tangent-space
formulation needed for the application.

No surjectivity, bijectivity, ring equivalence, or formal smoothness is stored
as a field. -/
structure HodgeCotangentComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S)
    (Hlocal : CompleteLocalRingHypotheses theta)
    (Hres : ResidueFieldMapSurjective theta Hlocal.local_map) where
  LieCotangentModel : Type uL
  modelAddCommGroup : AddCommGroup LieCotangentModel
  modelModule : Module (IsLocalRing.ResidueField R) LieCotangentModel
  sourceIdentification :
    ClosedPointCotangent R ≃ₗ[IsLocalRing.ResidueField R] LieCotangentModel
  targetIdentification :
    TransportedClosedPointCotangent R S theta Hlocal.local_map Hres
      ≃ₗ[IsLocalRing.ResidueField R] LieCotangentModel
  compatibility : targetIdentification.toLinearMap.comp
      (closedPointCotangentMap theta Hlocal.local_map Hres) =
    sourceIdentification.toLinearMap

namespace HodgeCotangentComparison

/-- **Cotangent comparison reconstructed from the actual map in Lemma
`lem:tangent`.**

When bijectivity of the genuine cotangent map has already been derived (for
example by dualizing the Lie-quotient tangent comparison), this constructor
uses the target cotangent space itself as the common model.  Thus it does not
accept arbitrary identifications as additional geometric input. -/
noncomputable def ofCotangentMapBijective
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S)
    (Hlocal : CompleteLocalRingHypotheses theta)
    (Hres : ResidueFieldMapSurjective theta Hlocal.local_map)
    (h : Function.Bijective
      (closedPointCotangentMap theta Hlocal.local_map Hres)) :
    HodgeCotangentComparison theta Hlocal Hres where
  LieCotangentModel :=
    TransportedClosedPointCotangent R S theta Hlocal.local_map Hres
  modelAddCommGroup := inferInstance
  modelModule := inferInstance
  sourceIdentification :=
    LinearEquiv.ofBijective (closedPointCotangentMap theta Hlocal.local_map Hres) h
  targetIdentification := LinearEquiv.refl _ _
  compatibility := by ext; rfl

variable {O : Type uO} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing R] [CommRing S]
variable [Algebra O R] [Algebra O S]
variable [IsLocalRing R] [IsLocalRing S]
variable {theta : R →ₐ[O] S}
variable {Hlocal : CompleteLocalRingHypotheses theta}
variable {Hres : ResidueFieldMapSurjective theta Hlocal.local_map}

attribute [local instance] HodgeCotangentComparison.modelAddCommGroup
attribute [local instance] HodgeCotangentComparison.modelModule

/-- **Concrete cotangent isomorphism derived in Lemma `lem:tangent`.**

It is obtained solely from the two identifications with the common Lie
cotangent model and their compatibility. -/
noncomputable def cotangentLinearEquiv
    (C : HodgeCotangentComparison theta Hlocal Hres) :
    ClosedPointCotangent R ≃ₗ[IsLocalRing.ResidueField R]
      TransportedClosedPointCotangent R S theta Hlocal.local_map Hres :=
  LinearEquiv.of_comp_eq (closedPointCotangentMap theta Hlocal.local_map Hres)
    C.sourceIdentification C.targetIdentification C.compatibility

/-- The actual closed-point cotangent map in Lemma `lem:tangent` is
bijective, derived from compatible common-model identifications. -/
theorem cotangentMap_bijective
    (C : HodgeCotangentComparison theta Hlocal Hres) :
    Function.Bijective (closedPointCotangentMap theta Hlocal.local_map Hres) :=
  LinearEquiv.of_comp_eq_bijective _ C.sourceIdentification
    C.targetIdentification C.compatibility

/-- The actual closed-point cotangent map in Lemma `lem:tangent` is
surjective. -/
theorem cotangentMap_surjective
    (C : HodgeCotangentComparison theta Hlocal Hres) :
    Function.Surjective (closedPointCotangentMap theta Hlocal.local_map Hres) :=
  C.cotangentMap_bijective.2

/-- **Cohen/Nakayama cotangent input supplied by Lemma `lem:tangent`.**

Surjectivity of the genuine quotient-space map is translated back to the
explicit maximal-ideal-modulo-square predicate consumed by the completed-local
surjectivity theorem. -/
theorem toCotangentMapSurjective
    (C : HodgeCotangentComparison theta Hlocal Hres) :
    CotangentMapSurjective theta := by
  intro y hy
  have hsurj := C.cotangentMap_surjective
  -- The class of y in TransportedClosedPointCotangent
  let y_class : TransportedClosedPointCotangent R S theta Hlocal.local_map Hres :=
    (IsLocalRing.maximalIdeal S).toCotangent ⟨y, hy⟩
  -- Use surjectivity to get a preimage
  obtain ⟨x', hx'⟩ := hsurj y_class
  -- x' is in ClosedPointCotangent R = 𝔪_R/𝔪_R²
  -- Need to lift x' to an element of 𝔪_R
  -- Get a representative in the maximal ideal
  have : ∃ x : IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal R).toCotangent x = x' :=
    Quotient.mk_surjective x'
  obtain ⟨x, hx_eq⟩ := this
  use x
  refine ⟨x.prop, ?_⟩
  -- From hx' and hx_eq, we get that the images are equal:
  -- closedPointCotangentMap ... (toCotangent x) = y_class
  -- By closedPointCotangentMap_toCotangent, this equals toCotangent ⟨theta x, _⟩
  rw [← hx_eq] at hx'
  rw [closedPointCotangentMap_toCotangent theta Hlocal.local_map Hres x] at hx'
  -- hx' says the two classes are equal, meaning their difference is in I²
  simp [y_class] at hx'
  have hx_mem : theta x ∈ IsLocalRing.maximalIdeal S := by
    intro h
    exact x.prop (Hlocal.local_map.map_nonunit x h)
  -- Use linearity: toCotangent a - toCotangent b = toCotangent (a - b)
  have hdiff : Ideal.toCotangent (IsLocalRing.maximalIdeal S) ⟨theta x, hx_mem⟩ -
               Ideal.toCotangent (IsLocalRing.maximalIdeal S) ⟨y, hy⟩ =
      Ideal.toCotangent (IsLocalRing.maximalIdeal S) ⟨theta x - y, sub_mem hx_mem hy⟩ := by
    rw [← LinearMap.map_sub]
    rfl
  -- From hx', we get toCotangent (theta x - y) = 0
  have hzero : Ideal.toCotangent (IsLocalRing.maximalIdeal S) ⟨theta x - y, sub_mem hx_mem hy⟩ = 0 := by
    rw [← hdiff]
    simp [hx']
  -- From hzero, use the kernel property: ker toCotangent = I²
  -- toCotangent a = 0 means a ∈ I²
  have hθx_my : theta ↑x - y ∈ IsLocalRing.maximalIdeal S := sub_mem hx_mem hy
  -- Check types by trying to use mkQ_eq_zero_iff_mem
  have hzero' : (IsLocalRing.maximalIdeal S).toCotangent ⟨theta ↑x - y, hθx_my⟩ = 0 := hzero
  rw [Ideal.toCotangent_eq_zero] at hzero'
  exact hzero'

end HodgeCotangentComparison

end VasiuICM
