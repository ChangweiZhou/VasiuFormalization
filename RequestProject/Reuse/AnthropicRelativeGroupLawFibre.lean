/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
Adapted from anthropics/fermats-last-theorem, commit
6e837e75355538c7f80bab5b956861e86c4eacc2. Exact upstream source paths:
Definitions/Def_AlgebraicGeometry_SchemeFibreEndo.lean
Definitions/Def_GoodReductionJacobian_RelativeGroupLawFibre.lean
P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_fibre_schemeNsmul_eq_schemeFibreEndo.lean
P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_fibre_mul_comm.lean
P2M/Sol/S_AlgebraicGeometry_locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo.lean
Modified 2026-10-09: narrowed imports, removed P2M namespace/export wrappers,
and retained proof bodies under their mathematical theorem API names.
-/
import RequestProject.Reuse.AnthropicRelativeGroupLawKernel
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry

def schemeFibreEndo {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X) (hcomm : h ≫ f = f)
    (s : S) :
    Limits.pullback f (S.fromSpecResidueField s)
      ⟶ Limits.pullback f (S.fromSpecResidueField s) :=
  Limits.pullback.lift (Limits.pullback.fst _ _ ≫ h) (Limits.pullback.snd _ _)
    (by rw [Category.assoc, hcomm, Limits.pullback.condition])

@[simp] theorem schemeFibreEndo_fst {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    schemeFibreEndo f h hcomm s ≫ Limits.pullback.fst _ _ =
      Limits.pullback.fst _ _ ≫ h :=
  Limits.pullback.lift_fst _ _ _

@[simp] theorem schemeFibreEndo_snd {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    schemeFibreEndo f h hcomm s ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
  Limits.pullback.lift_snd _ _ _

end AlgebraicGeometry

namespace GoodReductionJacobian
namespace RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

abbrev baseResidueField (s : (Spec (CommRingCat.of R) : Scheme.{u})) : Type u :=
  (Spec (CommRingCat.of R)).residueField s

abbrev basePointInclusion (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    Spec (CommRingCat.of (baseResidueField s)) ⟶ Spec (CommRingCat.of R) :=
  (Spec (CommRingCat.of R)).fromSpecResidueField s

abbrev fibreScheme (f : A ⟶ Spec (CommRingCat.of R)) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    Scheme.{u} :=
  pullback f (basePointInclusion s)

abbrev fibreStr (f : A ⟶ Spec (CommRingCat.of R)) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    fibreScheme f s ⟶ Spec (CommRingCat.of (baseResidueField s)) :=
  pullback.snd f (basePointInclusion s)

variable (s : (Spec (CommRingCat.of R) : Scheme.{u}))

theorem fibreScheme_eq_fiber : fibreScheme f s = f.fiber s := rfl

theorem fibreStr_eq_fiberToSpecResidueField :
    fibreStr f s = f.fiberToSpecResidueField s := rfl

def fibrePointToBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (x : SchemeHomOver t' (fibreStr f s)) : SchemeHomOver (t' ≫ basePointInclusion s) f :=
  ⟨x.1 ≫ pullback.fst f (basePointInclusion s), by
    rw [Category.assoc, pullback.condition, ← Category.assoc, x.2]⟩

def fibrePointOfBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (y : SchemeHomOver (t' ≫ basePointInclusion s) f) : SchemeHomOver t' (fibreStr f s) :=
  ⟨pullback.lift y.1 t' y.2, pullback.lift_snd _ _ _⟩

@[simp]
theorem fibrePointToBase_coe {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (x : SchemeHomOver t' (fibreStr f s)) :
    (fibrePointToBase s x).1 = x.1 ≫ pullback.fst f (basePointInclusion s) :=
  rfl

@[simp]
theorem fibrePointOfBase_coe {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (y : SchemeHomOver (t' ≫ basePointInclusion s) f) :
    (fibrePointOfBase s y).1 = pullback.lift y.1 t' y.2 :=
  rfl

@[simp]
theorem fibrePointToBase_ofBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (y : SchemeHomOver (t' ≫ basePointInclusion s) f) :
    fibrePointToBase s (fibrePointOfBase s y) = y :=
  Subtype.ext (pullback.lift_fst _ _ _)

@[simp]
theorem fibrePointOfBase_toBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (x : SchemeHomOver t' (fibreStr f s)) :
    fibrePointOfBase s (fibrePointToBase s x) = x := by
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [fibrePointOfBase_coe, pullback.lift_fst, fibrePointToBase_coe]
  · rw [fibrePointOfBase_coe, pullback.lift_snd]
    exact x.2.symm

def fibrePointEquiv {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) :
    SchemeHomOver t' (fibreStr f s) ≃ SchemeHomOver (t' ≫ basePointInclusion s) f where
  toFun := fibrePointToBase s
  invFun := fibrePointOfBase s
  left_inv := fibrePointOfBase_toBase s
  right_inv := fibrePointToBase_ofBase s

theorem fibrePointToBase_schemeHomOverComp {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of (baseResidueField s)))
    (t' : T' ⟶ Spec (CommRingCat.of (baseResidueField s))) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t (fibreStr f s)) :
    fibrePointToBase s (schemeHomOverComp ψ hψ x) =
      schemeHomOverComp ψ (by rw [← Category.assoc, hψ]) (fibrePointToBase s x) :=
  Subtype.ext (Category.assoc _ _ _)

def fibre (G : RelativeGroupLaw R f) : RelativeGroupLaw (baseResidueField s) (fibreStr f s) where
  mul t' x y := fibrePointOfBase s (G.mul _ (fibrePointToBase s x) (fibrePointToBase s y))
  one t' := fibrePointOfBase s (G.one _)
  inv t' x := fibrePointOfBase s (G.inv _ (fibrePointToBase s x))
  mul_assoc t' x y z := by
    simp only [fibrePointToBase_ofBase, G.mul_assoc]
  one_mul t' x := by
    simp only [fibrePointToBase_ofBase, G.one_mul, fibrePointOfBase_toBase]
  mul_one t' x := by
    simp only [fibrePointToBase_ofBase, G.mul_one, fibrePointOfBase_toBase]
  inv_mul_cancel t' x := by
    simp only [fibrePointToBase_ofBase, G.inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [schemeHomOverComp_coe, fibrePointOfBase_coe, fibrePointOfBase_coe, Category.assoc, pullback.lift_fst,
        pullback.lift_fst]
      have h := congrArg Subtype.val
        (G.mul_natural (t ≫ basePointInclusion s) (t' ≫ basePointInclusion s) ψ
          (by rw [← Category.assoc, hψ]) (fibrePointToBase s x) (fibrePointToBase s y))
      rw [schemeHomOverComp_coe] at h
      rw [h, ← fibrePointToBase_schemeHomOverComp, ← fibrePointToBase_schemeHomOverComp]
    · rw [schemeHomOverComp_coe, fibrePointOfBase_coe, fibrePointOfBase_coe, Category.assoc, pullback.lift_snd,
        pullback.lift_snd]
      exact hψ

@[simp]
theorem fibre_mul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) (x y : SchemeHomOver t' (fibreStr f s)) :
    (G.fibre s).mul t' x y = fibrePointOfBase s (G.mul _ (fibrePointToBase s x) (fibrePointToBase s y)) :=
  rfl

@[simp]
theorem fibre_one (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) :
    (G.fibre s).one t' = fibrePointOfBase s (G.one _) :=
  rfl

@[simp]
theorem fibre_inv (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) (x : SchemeHomOver t' (fibreStr f s)) :
    (G.fibre s).inv t' x = fibrePointOfBase s (G.inv _ (fibrePointToBase s x)) :=
  rfl

end RelativeGroupLaw
end GoodReductionJacobian

namespace GoodReductionJacobian
namespace RelativeGroupLaw
variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem fibre_nsmul (G : RelativeGroupLaw R f) (s : (Spec (CommRingCat.of R) : Scheme.{u}))
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) (n : ℕ)
    (x : SchemeHomOver t' (fibreStr f s)) :
    (G.fibre s).nsmul t' n x = fibrePointOfBase s (G.nsmul _ n (fibrePointToBase s x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nsmul_succ, ih, fibre_mul, fibrePointToBase_ofBase, nsmul_succ]

theorem nsmul_coe_eq_comp_schemeNsmul' (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} (n : ℕ) (x : SchemeHomOver t f) :
    (G.nsmul t n x).1 = x.1 ≫ G.schemeNsmul n := by
  have hid : schemeHomOverComp x.1 x.2 (idPoint (f := f)) = x := Subtype.ext (Category.comp_id x.1)
  have h : schemeHomOverComp x.1 x.2 (G.nsmul f n idPoint)
      = G.nsmul t n (schemeHomOverComp x.1 x.2 idPoint) :=
    G.nsmul_natural f t x.1 x.2 n idPoint
  rw [hid] at h
  exact (congrArg Subtype.val h).symm

end GoodReductionJacobian.RelativeGroupLaw

theorem GoodReductionJacobian.RelativeGroupLaw.fibre_schemeNsmul_eq_schemeFibreEndo
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) (n : ℕ) :
    (G.fibre s).schemeNsmul n = schemeFibreEndo f (G.schemeNsmul n) (G.schemeNsmul_over n) s := by
  apply pullback.hom_ext
  · rw [schemeFibreEndo_fst]
    show ((G.fibre s).nsmul (RelativeGroupLaw.fibreStr f s) n RelativeGroupLaw.idPoint).1 ≫ _ = _
    rw [RelativeGroupLaw.fibre_nsmul, RelativeGroupLaw.fibrePointOfBase_coe, pullback.lift_fst,
      RelativeGroupLaw.nsmul_coe_eq_comp_schemeNsmul', RelativeGroupLaw.fibrePointToBase_coe]
    simp only [Category.id_comp]
  · rw [schemeFibreEndo_snd]
    exact (G.fibre s).schemeNsmul_over n

theorem GoodReductionJacobian.RelativeGroupLaw.fibre_mul_comm
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (s : (Spec (CommRingCat.of R) : Scheme.{u}))
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of (RelativeGroupLaw.baseResidueField s)))
    (x y : SchemeHomOver t' (RelativeGroupLaw.fibreStr f s)) :
    (G.fibre s).mul t' x y = (G.fibre s).mul t' y x := by
  rw [RelativeGroupLaw.fibre_mul, RelativeGroupLaw.fibre_mul, hcomm]

theorem AlgebraicGeometry.locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo
    {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X) (hcomm : h ≫ f = f)
    (hfib : ∀ s : S, LocallyQuasiFinite (schemeFibreEndo f h hcomm s)) :
    LocallyQuasiFinite h := by
  apply LocallyQuasiFinite.of_fiberToSpecResidueField
  intro y
  let s : S := f.base y
  let ι : Spec (S.residueField s) ⟶ S := S.fromSpecResidueField s
  let Xs : Scheme.{u} := pullback f ι
  let π : Xs ⟶ X := pullback.fst f ι
  let hs : Xs ⟶ Xs := schemeFibreEndo f h hcomm s
  haveI : LocallyQuasiFinite hs := hfib s

  have hsq : IsPullback π hs h π := by
    refine IsPullback.of_isLimit' ⟨(schemeFibreEndo_fst f h hcomm s).symm⟩ ?_
    refine PullbackCone.IsLimit.mk _ (fun c => pullback.lift c.fst (c.snd ≫ pullback.snd f ι) ?_) ?_ ?_ ?_
    · calc c.fst ≫ f = c.fst ≫ (h ≫ f) := by rw [hcomm]
        _ = (c.fst ≫ h) ≫ f := (Category.assoc _ _ _).symm
        _ = (c.snd ≫ π) ≫ f := by rw [c.condition]
        _ = (c.snd ≫ pullback.snd f ι) ≫ ι := by rw [Category.assoc, pullback.condition, Category.assoc]
    · intro c
      exact pullback.lift_fst _ _ _
    · intro c
      apply pullback.hom_ext
      · rw [Category.assoc, schemeFibreEndo_fst, ← Category.assoc, pullback.lift_fst, c.condition]
      · rw [Category.assoc, schemeFibreEndo_snd, pullback.lift_snd]
    · intro c m hm₁ hm₂
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact hm₁
      · rw [pullback.lift_snd, ← hm₂, Category.assoc, schemeFibreEndo_snd]

  let g : Spec (X.residueField y) ⟶ Xs :=
    pullback.lift (X.fromSpecResidueField y) (Spec.map (f.residueFieldMap y))
      (by rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField])
  have hg : g ≫ π = X.fromSpecResidueField y := pullback.lift_fst _ _ _
  have hcond : h.fiberι y ≫ h = h.fiberToSpecResidueField y ≫ X.fromSpecResidueField y :=
    pullback.condition
  let k : h.fiber y ⟶ Xs :=
    pullback.lift (h.fiberι y) (h.fiberToSpecResidueField y ≫ Spec.map (f.residueFieldMap y))
      (by
        calc h.fiberι y ≫ f = h.fiberι y ≫ (h ≫ f) := by rw [hcomm]
          _ = (h.fiberι y ≫ h) ≫ f := (Category.assoc _ _ _).symm
          _ = (h.fiberToSpecResidueField y ≫ X.fromSpecResidueField y) ≫ f := by rw [hcond]
          _ = (h.fiberToSpecResidueField y ≫ Spec.map (f.residueFieldMap y)) ≫ ι := by
              rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc])
  have hk : k ≫ π = h.fiberι y := pullback.lift_fst _ _ _
  have hmid : k ≫ hs = h.fiberToSpecResidueField y ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc, schemeFibreEndo_fst, ← Category.assoc, hk, hcond, Category.assoc, hg]
    · rw [Category.assoc, schemeFibreEndo_snd, pullback.lift_snd, Category.assoc, pullback.lift_snd]
  have hbig : IsPullback (k ≫ π) (h.fiberToSpecResidueField y) h (g ≫ π) := by
    rw [hk, hg]
    exact IsPullback.of_hasPullback h (X.fromSpecResidueField y)
  have hfinal : IsPullback k (h.fiberToSpecResidueField y) hs g := IsPullback.of_right hbig hmid hsq
  exact MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) hfinal (hfib s)

