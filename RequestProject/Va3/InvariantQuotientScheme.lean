import RequestProject.Va3.InvariantLocalization
import RequestProject.Va3.GenericFibreInvariants
import RequestProject.Va3.GeometricQuotientDescent
import Mathlib.AlgebraicGeometry.Normalization

/-!
# The scheme of invariants of an affine morphism

Let `q : X ⟶ Y` be affine and `σ i : X ⟶ X` maps over `Y` such that every section of `X` over the
preimage of an affine open of `Y` has finitely many translates (open stabilisers in a compact
group). The `σ`-invariant sections glue to a scheme `invQuot` affine over `Y` (the relative spectrum
of the invariants, built like `Scheme.Hom.normalization` from Mathlib's relative gluing), with
`q = toInvQuot ≫ fromInvQuot`. If `q` is a categorical quotient for the `σ i`, the invariant
sections over the preimage of every affine open come from `Y` (`exists_app_of_isQuotient`).
This is the step "a categorical quotient by a profinite group acting with open stabilisers is the
quotient on sections", used to discharge (L6'') for full models.
-/

noncomputable section

namespace VasiuICM.InvariantQuotientScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open VasiuICM.InvarianceTransfer Scheme.AffineZariskiSite Scheme Scheme.Hom

universe u

/-! ## Invariant subrings and localization -/

section RingLevel

variable {ι B B' : Type*} [CommRing B] [CommRing B'] (φ : ι → B →+* B) (ψ : ι → B' →+* B')
  (ℓ : B →+* B') (ρ : B)

/-- **The invariants of a localization are the localization of the invariants.** -/
theorem isLocalization_invariants {SB SB' : Type*} [SetLike SB B] [SubringClass SB B]
    [SetLike SB' B'] [SubringClass SB' B'] (S : SB) (S' : SB')
    (hS : ∀ b, b ∈ S ↔ ∀ i, φ i b = b) (hS' : ∀ c, c ∈ S' ↔ ∀ i, ψ i c = c)
    (hℓS : ∀ x ∈ S, ℓ x ∈ S') (hρ : ρ ∈ S)
    (hunit : IsUnit (ℓ ρ))
    (hloc : ∀ c : B', ∃ (b : B) (n : ℕ), c * ℓ ρ ^ n = ℓ b)
    (heq : ∀ x y : B, ℓ x = ℓ y → ∃ m : ℕ, ρ ^ m * x = ρ ^ m * y)
    (hcomm : ∀ i b, ℓ (φ i b) = ψ i (ℓ b))
    (hfin : ∀ b : B, (Set.range fun i => φ i b).Finite) :
    letI := (ℓ.restrict S S' hℓS).toAlgebra
    IsLocalization.Away (⟨ρ, hρ⟩ : S) S' := by
  letI := (ℓ.restrict S S' hℓS).toAlgebra
  have halg : ∀ x : S, ((algebraMap S S' x : S') : B') = ℓ x := fun x => rfl
  have hρi : ∀ i, φ i ρ = ρ := (hS ρ).1 hρ
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    show IsUnit (algebraMap S S' (⟨ρ, hρ⟩ ^ n))
    rw [map_pow]
    apply IsUnit.pow
    obtain ⟨u, hu⟩ := hunit
    have hinv : ((u⁻¹ : B'ˣ) : B') ∈ S' := by
      rw [hS']
      intro i
      have h1 : ψ i (ℓ ρ) = ℓ ρ := by rw [← hcomm, hρi]
      have h2 : ψ i (u : B') = u := by rw [hu, h1]
      calc ψ i ((u⁻¹ : B'ˣ) : B') = ψ i ((u⁻¹ : B'ˣ) : B') * (ψ i (u : B') * ((u⁻¹ : B'ˣ) : B')) := by
              rw [h2, Units.mul_inv, mul_one]
        _ = ((u⁻¹ : B'ˣ) : B') := by rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    refine ⟨⟨algebraMap S S' ⟨ρ, hρ⟩, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change ℓ ρ * ((u⁻¹ : B'ˣ) : B') = 1
      rw [← hu]; exact Units.mul_inv u
    · apply Subtype.ext
      change ((u⁻¹ : B'ˣ) : B') * ℓ ρ = 1
      rw [← hu]; exact Units.inv_mul u
  · intro z
    obtain ⟨b, n, hbi, hb⟩ := InvariantLocalization.exists_invariant_of_invariant φ ψ ℓ ρ hloc heq
      hcomm hρi hfin z ((hS' z).1 z.2)
    refine ⟨⟨⟨b, (hS b).2 hbi⟩, ⟨_, n, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, halg, SubmonoidClass.coe_pow]
    rw [map_pow]; exact hb
  · intro x y hxy
    have h' : ℓ x = ℓ y := by
      have := congrArg Subtype.val hxy; simpa only [halg] using this
    obtain ⟨m, hm⟩ := heq _ _ h'
    exact ⟨⟨_, m, rfl⟩, Subtype.ext (by simpa using hm)⟩

end RingLevel

/-! ## The diagram of invariant sections -/

variable {X Y : Scheme.{u}} (q : X ⟶ Y) {ι : Type*} (σ : ι → (X ⟶ X)) (hq : ∀ i, σ i ≫ q = q)

theorem secMap_app_base (i : ι) (W : Y.Opens) (a : Γ(Y, W)) :
    secMap σ q hq i W (q.app W a) = q.app W a := by
  have h : q.app W ≫ secMap σ q hq i W = q.app W := by
    rw [secMap, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    congr 1
    · exact hq i
  exact congrArg (fun φ => φ a) h

/-- The `σ`-invariant sections of `X` over `q⁻¹ U`, as a `Γ(Y, U)`-subalgebra. -/
def invSub (U : Y.Opens) :
    letI := (q.app U).hom.toAlgebra
    Subalgebra Γ(Y, U) Γ(X, q ⁻¹ᵁ U) :=
  letI := (q.app U).hom.toAlgebra
  { carrier := {b | ∀ i, secMap σ q hq i U b = b}
    mul_mem' := fun {a b} ha hb i => by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha i, hb i]
    add_mem' := fun {a b} ha hb i => by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha i, hb i]
    algebraMap_mem' := fun a i => secMap_app_base q σ hq i U a }

theorem mem_invSub (U : Y.Opens) (b : Γ(X, q ⁻¹ᵁ U)) :
    b ∈ invSub q σ hq U ↔ ∀ i, secMap σ q hq i U b = b := Iff.rfl

/-- The presheaf of invariant sections. -/
def invDiagram : Y.Opensᵒᵖ ⥤ CommRingCat where
  obj U := .of (invSub q σ hq U.unop)
  map {V U} i :=
    CommRingCat.ofHom ((X.presheaf.map (homOfLE (q.preimage_mono i.unop.le)).op).hom.restrict
      _ _ fun x hx j => by
        rw [← GenericFibreInvariants.secMap_res σ q hq j i.unop.le x]
        exact congrArg _ (hx j))
  map_id U := by simp; rfl
  map_comp i j := by
    simp only [← CommRingCat.ofHom_comp]
    rw [← homOfLE_comp (q.preimage_mono j.unop.le) (q.preimage_mono i.unop.le), op_comp]
    simp_rw [X.presheaf.map_comp]
    rfl

/-- The inclusion of the structure presheaf of `Y` into the invariant sections. -/
def invDiagramMap : Y.presheaf ⟶ invDiagram q σ hq where
  app U :=
    letI := (q.app U.unop).hom.toAlgebra
    CommRingCat.ofHom (algebraMap Γ(Y, U.unop) (invSub q σ hq U.unop))
  naturality {U V} i := by ext x; exact Subtype.ext congr($(q.naturality i) x)

variable [IsAffineHom q]
  (hfin : ∀ U : Y.Opens, IsAffineOpen U → ∀ b : Γ(X, q ⁻¹ᵁ U),
    (Set.range fun i => secMap σ q hq i U b).Finite)

include hfin in
set_option backward.isDefEq.respectTransparency false in
lemma coequifibered_invDiagramMap :
    ((toOpensFunctor Y).op.whiskerLeft (invDiagramMap q σ hq)).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U r ↦ ?_
  have hV : IsAffineOpen (q ⁻¹ᵁ U.val) := IsAffineHom.isAffine_preimage _ U.property
  set ρ : Γ(X, q ⁻¹ᵁ U.val) := q.app U.val r
  have hO : q ⁻¹ᵁ Y.basicOpen r = X.basicOpen ρ := Scheme.preimage_basicOpen q r
  letI := hV.isLocalization_basicOpen ρ
  set ℓ := (X.presheaf.map (homOfLE (q.preimage_mono (Y.basicOpen_le r))).op).hom
  set e := X.presheaf.map (eqToHom hO).op
  have hℓ : ∀ x, ℓ x = e (algebraMap Γ(X, q ⁻¹ᵁ U.val) Γ(X, X.basicOpen ρ) x) := by
    intro x
    rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have he : Function.Bijective e := ConcreteCategory.bijective_of_isIso e
  have hunit : IsUnit (ℓ ρ) := by
    rw [hℓ]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Γ(X, X.basicOpen ρ)) ρ).map e.hom
  have hloc : ∀ c, ∃ (b : Γ(X, q ⁻¹ᵁ U.val)) (n : ℕ), c * ℓ ρ ^ n = ℓ b := by
    intro c
    obtain ⟨c', rfl⟩ := he.2 c
    obtain ⟨⟨b, _, n, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers ρ) c'
    have hb' : c' * algebraMap _ Γ(X, X.basicOpen ρ) (ρ ^ n) = algebraMap _ _ b := hb
    refine ⟨b, n, ?_⟩
    rw [hℓ, hℓ, ← map_pow, ← map_mul, ← map_pow, hb']
  have heq : ∀ x y, ℓ x = ℓ y → ∃ m : ℕ, ρ ^ m * x = ρ ^ m * y := by
    intro x y hxy
    rw [hℓ, hℓ] at hxy
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers ρ) _).1 (he.1 hxy)
    exact ⟨m, hm⟩
  have hcomm : ∀ i b, ℓ (secMap σ q hq i U.val b) = secMap σ q hq i (Y.basicOpen r) (ℓ b) :=
    fun i b => GenericFibreInvariants.secMap_res σ q hq i (Y.basicOpen_le r) b
  have hfin' : ∀ b, (Set.range fun i => (secMap σ q hq i U.val).hom b).Finite :=
    hfin U.val U.property
  exact isLocalization_invariants (fun i => (secMap σ q hq i U.val).hom)
    (fun i => (secMap σ q hq i (Y.basicOpen r)).hom) ℓ ρ (invSub q σ hq U.val)
    (invSub q σ hq (Y.basicOpen r)) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun x hx i => by rw [← hcomm, hx i])
    (fun i => secMap_app_base q σ hq i U.val r) hunit hloc heq hcomm hfin'

/-! ## The glued scheme of invariants (following `Scheme.Hom.normalization`) -/

def invGlueData := relativeGluingData (coequifibered_invDiagramMap q σ hq hfin)

instance : ((invGlueData q σ hq hfin).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

/-- Given `f : X ⟶ Y`, `(invQuot q σ hq hfin)` is the scheme of invariants of `Y` in `X`. -/
@[stacks 035H]
def invQuot : Scheme := (invGlueData q σ hq hfin).glued

/-- This is the open cover of `(invQuot q σ hq hfin)` by `Spec` of integral closures of `Γ(Y, U)`
in `Γ(X, f ⁻¹ U)` where `U` ranges over all affine opens. -/
def invOpenCover : (invQuot q σ hq hfin).OpenCover :=
  (invGlueData q σ hq hfin).cover

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The dominant morphism into the scheme of invariants. -/
def toInvQuot : X ⟶ (invQuot q σ hq hfin) :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected
    ((directedCover Y).pullback₁ q)
    (fun U ↦ letI := (q.app U.val).hom.toAlgebra
      (pullbackRestrictIsoRestrict q _).hom ≫
      (q ⁻¹ᵁ U.val).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom <| invSub q σ hq U.val
      |>.val.toRingHom) ≫ (invOpenCover q σ hq hfin).f U) fun {U V : Y.AffineZariskiSite} i ↦ by
  have : (pullbackRestrictIsoRestrict q U.val).inv ≫
      Cover.trans ((directedCover Y).pullback₁ q) i ≫
      (pullbackRestrictIsoRestrict q V.val).hom = X.homOfLE
        (q.preimage_mono (toOpens_mono i.down.down)) := by
    rw [← cancel_mono (Scheme.Opens.ι _)]
    simp +instances [Cover.trans, Cover.locallyDirectedPullbackCover]
  rw [← Iso.inv_comp_eq, reassoc_of% this, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← Spec.map_comp_assoc]
  dsimp [invOpenCover]
  rw [← colimit.w (invGlueData q σ hq hfin).functor i]
  dsimp [invGlueData, relativeGluingData]
  rw [← Spec.map_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
@[reassoc]
lemma ι_toInvQuot (U : Y.affineOpens) :
    letI := (q.app U.val).hom.toAlgebra
    (q ⁻¹ᵁ U.val).ι ≫ (toInvQuot q σ hq hfin) = (q ⁻¹ᵁ U.val).toSpecΓ ≫
      Spec.map
        (CommRingCat.ofHom <| invSub q σ hq U.val |>.val.toRingHom) ≫
        (invOpenCover q σ hq hfin).f U := by
  rw [← cancel_epi (pullbackRestrictIsoRestrict q U.val).hom, ← Category.assoc]
  trans ((directedCover Y).pullback₁ q).f U ≫ (toInvQuot q σ hq hfin)
  · congr 1; simp
  delta toInvQuot
  generalize_proofs _ _ _ _ H
  exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected _ _ H _

/-- The morphism from the scheme of invariants to itself. This map is integral. -/
def fromInvQuot : (invQuot q σ hq hfin) ⟶ Y :=
  (invGlueData q σ hq hfin).toBase

@[reassoc]
lemma ι_fromInvQuot (U : Y.affineOpens) :
    (invOpenCover q σ hq hfin).f U ≫ (fromInvQuot q σ hq hfin) =
      Spec.map ((invDiagramMap q σ hq).app (.op U.val)) ≫ U.property.fromSpec :=
  colimit.ι_desc _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma fromInvQuot_preimage (U : Y.affineOpens) :
    (fromInvQuot q σ hq hfin) ⁻¹ᵁ U = ((invOpenCover q σ hq hfin).f U).opensRange := by
  simpa using! (invGlueData q σ hq hfin).toBase_preimage_eq_opensRange_ι U

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma toInvQuot_fromInvQuot :
    (toInvQuot q σ hq hfin) ≫ (fromInvQuot q σ hq hfin) = q := by
  refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover _
    (.comap (iSup_affineOpens_eq_top Y) q.base.hom')) _ _ fun U ↦ ?_
  refine (ι_toInvQuot_assoc q σ hq hfin _ _).trans ?_
  rw [ι_fromInvQuot q σ hq hfin, ← Spec.map_comp_assoc]
  change (q ⁻¹ᵁ U.val).toSpecΓ ≫ Spec.map (q.app _) ≫ U.property.fromSpec = (q ⁻¹ᵁ U.val).ι ≫ _
  simp

set_option backward.isDefEq.respectTransparency.types false in
/-- The sections of the scheme of invariants on the preimage of an affine open is isomorphic to
the integral closure. -/
noncomputable
def invObjIso {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := (q.app U).hom.toAlgebra
    Γ((invQuot q σ hq hfin), (fromInvQuot q σ hq hfin) ⁻¹ᵁ U) ≅
      .of (invSub q σ hq U) :=
  (invQuot q σ hq hfin).presheaf.mapIso (eqToIso
    (by simpa using! (fromInvQuot_preimage q σ hq hfin ⟨U, hU⟩).symm)).op ≪≫
  ((invOpenCover q σ hq hfin).f ⟨U, hU⟩).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

set_option backward.isDefEq.respectTransparency false in
lemma toInvQuot_app_preimage (U : Y.affineOpens) :
    let := (q.app U.val).hom.toAlgebra
    dsimp% (toInvQuot q σ hq hfin).app ((fromInvQuot q σ hq hfin) ⁻¹ᵁ ↑U) =
      ((invObjIso q σ hq hfin) U.property).hom ≫
      CommRingCat.ofHom (invSub q σ hq ↑U).val.toRingHom ≫
      X.presheaf.map (eqToHom (by simp [← Scheme.Hom.comp_preimage])).op := by
  let := (q.app U.val).hom.toAlgebra
  dsimp [invObjIso]
  change _ = (invQuot q σ hq hfin).presheaf.map (eqToHom (by simp [fromInvQuot_preimage])).op ≫
      (((invOpenCover q σ hq hfin).f U).appIso _).hom ≫
      (Scheme.ΓSpecIso _).hom ≫
      CommRingCat.ofHom (invSub q σ hq ↑U).val.toRingHom ≫
      X.presheaf.map (eqToHom (by simp [← Scheme.Hom.comp_preimage])).op
  have H : (toInvQuot q σ hq hfin) ⁻¹ᵁ (fromInvQuot q σ hq hfin) ⁻¹ᵁ U =
      (q ⁻¹ᵁ U).ι ''ᵁ (((q ⁻¹ᵁ U).ι ≫ (toInvQuot q σ hq hfin)) ⁻¹ᵁ (fromInvQuot q σ hq hfin) ⁻¹ᵁ U) := by
    simp [← Scheme.Hom.comp_preimage]
  convert! congr($(Scheme.Hom.congr_app (ι_toInvQuot q σ hq hfin U) ((fromInvQuot q σ hq hfin) ⁻¹ᵁ U)) ≫
    X.presheaf.map (eqToHom H).op) using 1
  · simp [Hom.app_eq_appLE]
  dsimp
  simp only [eqToHom_op, Hom.appIso_hom, Category.assoc, Scheme.Hom.naturality_assoc, eqToHom_unop,
    ← Functor.map_comp_assoc, eqToHom_map (TopologicalSpace.Opens.map _), eqToHom_trans]
  congr 1
  rw [← IsIso.eq_inv_comp, ← Functor.map_inv, inv_eqToHom]
  simp [← Functor.map_comp, Scheme.Opens.toSpecΓ_appTop,
    ΓSpecIso_naturality_assoc (CommRingCat.ofHom _)]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma fromInvQuot_app {U : Y.Opens} (hU : IsAffineOpen U) :
    (fromInvQuot q σ hq hfin).app U = CommRingCat.ofHom (algebraMap _ _) ≫
      ((invObjIso q σ hq hfin) hU).inv := by
  let := (q.app U).hom.toAlgebra
  have : IsIso (((invOpenCover q σ hq hfin).f ⟨U, hU⟩).app ((fromInvQuot q σ hq hfin) ⁻¹ᵁ U)) :=
    Scheme.Hom.isIso_app _ _ (by simp [← fromInvQuot_preimage])
  have H : ⊤ = ((invOpenCover q σ hq hfin).f ⟨U, hU⟩ ≫ fromInvQuot q σ hq hfin) ⁻¹ᵁ U := by
    rw [ι_fromInvQuot q σ hq hfin]; simp
  rw [← cancel_mono (((invOpenCover q σ hq hfin).f ⟨U, hU⟩).app ((fromInvQuot q σ hq hfin) ⁻¹ᵁ U)),
    ← Scheme.Hom.comp_app, Scheme.Hom.congr_app (ι_fromInvQuot q σ hq hfin ⟨U, hU⟩) U,
    ← cancel_mono (((invOpenCover q σ hq hfin).X ⟨U, hU⟩).presheaf.map (eqToHom H).op)]
  dsimp [invObjIso]
  rw [IsAffineOpen.fromSpec_app_self]
  simp only [app_eq_appLE, Category.assoc, map_appLE, appLE_map]
  simp [Scheme.Hom.appLE, ← ΓSpecIso_inv_naturality]
  rfl

lemma invObjIso_hom_val {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := (q.app U).hom.toAlgebra
    ((invObjIso q σ hq hfin) hU).hom ≫ CommRingCat.ofHom (Subalgebra.val _).toRingHom =
    (toInvQuot q σ hq hfin).appLE _ _ (by simp [← Scheme.Hom.comp_preimage]) := by
  rw [appLE, toInvQuot_app_preimage q σ hq hfin ⟨U, hU⟩, Category.assoc]
  simp [← Functor.map_comp]
  rfl

instance : IsAffineHom (fromInvQuot q σ hq hfin) :=
  ⟨fun U hU => by
    rw [fromInvQuot_preimage q σ hq hfin ⟨U, hU⟩]
    exact @isAffineOpen_opensRange _ _ (inferInstanceAs (IsAffine (Spec _))) _
      ((invOpenCover q σ hq hfin).map_prop _)⟩

/-! ## Maps into a scheme affine over `Y` are determined on sections -/

omit [IsAffineHom q] in
/-- Two maps `g₁ g₂ : X ⟶ Z` over `Y`, with `Z` affine over `Y`, agreeing on the sections over the
preimages of affine opens, are equal. -/
theorem hom_ext_of_appLE {Z : Scheme.{u}} (r : Z ⟶ Y) [IsAffineHom r] (g₁ g₂ : X ⟶ Z)
    (h₁ : g₁ ≫ r = q) (h₂ : g₂ ≫ r = q)
    (H : ∀ U : Y.Opens, IsAffineOpen U → ∀ (e₁ : q ⁻¹ᵁ U ≤ g₁ ⁻¹ᵁ (r ⁻¹ᵁ U))
      (e₂ : q ⁻¹ᵁ U ≤ g₂ ⁻¹ᵁ (r ⁻¹ᵁ U)), g₁.appLE (r ⁻¹ᵁ U) (q ⁻¹ᵁ U) e₁ = g₂.appLE (r ⁻¹ᵁ U) (q ⁻¹ᵁ U) e₂) :
    g₁ = g₂ := by
  apply hom_ext_of_forall
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q x)) isOpen_univ
  have e₁ : q ⁻¹ᵁ U ≤ g₁ ⁻¹ᵁ (r ⁻¹ᵁ U) := by
    change q ⁻¹ᵁ U ≤ (g₁ ≫ r) ⁻¹ᵁ U; rw [h₁]
  have e₂ : q ⁻¹ᵁ U ≤ g₂ ⁻¹ᵁ (r ⁻¹ᵁ U) := by
    change q ⁻¹ᵁ U ≤ (g₂ ≫ r) ⁻¹ᵁ U; rw [h₂]
  refine ⟨q ⁻¹ᵁ U, hxU, ?_⟩
  rw [← resLE_comp_ι g₁ e₁, ← resLE_comp_ι g₂ e₂]
  congr 1
  haveI : IsAffine (r ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage U hU
  apply ext_of_isAffine
  simp only [Scheme.Hom.appTop, resLE_app_top, H U hU e₁ e₂]

/-! ## The map to the scheme of invariants is invariant -/

include hfin in
theorem σ_toInvQuot (i : ι) : σ i ≫ toInvQuot q σ hq hfin = toInvQuot q σ hq hfin := by
  refine hom_ext_of_appLE q (fromInvQuot q σ hq hfin) _ _ ?_ (toInvQuot_fromInvQuot q σ hq hfin)
    (fun U hU e₁ e₂ => ?_)
  · rw [Category.assoc, toInvQuot_fromInvQuot, hq i]
  · have hv := invObjIso_hom_val q σ hq hfin hU
    rw [← Scheme.Hom.appLE_comp_appLE (σ i) (toInvQuot q σ hq hfin) _ (q ⁻¹ᵁ U) _ e₂
      (preimage_le σ q hq i U)]
    ext x
    have hx := congrArg (fun φ => φ x) hv
    simp only [CommRingCat.comp_apply] at hx
    rw [CommRingCat.comp_apply]
    have : (toInvQuot q σ hq hfin).appLE _ (q ⁻¹ᵁ U) e₂ x =
        (toInvQuot q σ hq hfin).appLE _ (q ⁻¹ᵁ U) (by simp [← Scheme.Hom.comp_preimage]) x := rfl
    rw [this, ← hx]
    exact ((invObjIso q σ hq hfin hU).hom x).2 i

/-! ## Categorical quotients are quotients on sections -/

include hfin in
/-- **Invariant sections come from the base.** If `q` is a categorical quotient for the `σ i`
(every `σ`-invariant morphism out of `X` factors uniquely through `q`), then every `σ`-invariant
section of `X` over the preimage of an affine open `U` of `Y` is pulled back from `U`. -/
theorem exists_app_of_isQuotient
    (hcat : ∀ {T : Scheme.{u}} (g : X ⟶ T), (∀ i, σ i ≫ g = g) → ∃! h : Y ⟶ T, q ≫ h = g)
    (U : Y.Opens) (hU : IsAffineOpen U) (b : Γ(X, q ⁻¹ᵁ U))
    (hb : ∀ i, secMap σ q hq i U b = b) : ∃ a : Γ(Y, U), q.app U a = b := by
  obtain ⟨s, hs, -⟩ := hcat (toInvQuot q σ hq hfin) (σ_toInvQuot q σ hq hfin)
  have hsf : s ≫ fromInvQuot q σ hq hfin = 𝟙 Y := by
    obtain ⟨h, -, huniq⟩ := hcat q hq
    exact (huniq _ (show q ≫ (s ≫ _) = q by rw [← Category.assoc, hs, toInvQuot_fromInvQuot])).trans
      (huniq _ (Category.comp_id q)).symm
  have hle : U ≤ s ⁻¹ᵁ (fromInvQuot q σ hq hfin ⁻¹ᵁ U) := by
    change U ≤ (s ≫ fromInvQuot q σ hq hfin) ⁻¹ᵁ U; rw [hsf]; exact le_rfl
  set t := (invObjIso q σ hq hfin hU).inv ⟨b, hb⟩
  refine ⟨s.appLE _ U hle t, ?_⟩
  have hv := invObjIso_hom_val q σ hq hfin hU
  have h1 : q.app U (s.appLE _ U hle t) = (toInvQuot q σ hq hfin).appLE _ (q ⁻¹ᵁ U)
      (by simp [← Scheme.Hom.comp_preimage]) t := by
    rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun φ : Γ(invQuot q σ hq hfin, fromInvQuot q σ hq hfin ⁻¹ᵁ U) ⟶ Γ(X, q ⁻¹ᵁ U) =>
      φ t) (GeometricQuotient.appLE_congr' hs _ _ _ _)
  rw [h1, ← hv, CommRingCat.comp_apply]
  have : (invObjIso q σ hq hfin hU).hom t = ⟨b, hb⟩ := by
    simp only [t]
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  rw [this]; rfl

include hfin in
/-- The map `toInvQuot` is injective on the sections over `fromInvQuot⁻¹ U`, `U` affine. -/
theorem toInvQuot_appLE_injective (U : Y.Opens) (hU : IsAffineOpen U) (e) :
    Function.Injective ((toInvQuot q σ hq hfin).appLE (fromInvQuot q σ hq hfin ⁻¹ᵁ U) (q ⁻¹ᵁ U) e) := by
  have hv := invObjIso_hom_val q σ hq hfin hU
  letI := (q.app U).hom.toAlgebra
  have : (toInvQuot q σ hq hfin).appLE (fromInvQuot q σ hq hfin ⁻¹ᵁ U) (q ⁻¹ᵁ U) e =
      (invObjIso q σ hq hfin hU).hom ≫ CommRingCat.ofHom (invSub q σ hq U).val.toRingHom := by
    rw [hv]
  rw [this]
  intro x y hxy
  simp only [CommRingCat.comp_apply] at hxy
  exact (ConcreteCategory.bijective_of_isIso (invObjIso q σ hq hfin hU).hom).1 (Subtype.val_injective hxy)

include hfin in
/-- **For a categorical quotient, the scheme of invariants is the base.** -/
theorem isIso_fromInvQuot
    (hcat : ∀ {T : Scheme.{u}} (g : X ⟶ T), (∀ i, σ i ≫ g = g) → ∃! h : Y ⟶ T, q ≫ h = g) :
    IsIso (fromInvQuot q σ hq hfin) := by
  obtain ⟨s, hs, -⟩ := hcat (toInvQuot q σ hq hfin) (σ_toInvQuot q σ hq hfin)
  have hsf : s ≫ fromInvQuot q σ hq hfin = 𝟙 Y := by
    obtain ⟨h, -, huniq⟩ := hcat q hq
    exact (huniq _ (show q ≫ (s ≫ _) = q by rw [← Category.assoc, hs, toInvQuot_fromInvQuot])).trans
      (huniq _ (Category.comp_id q)).symm
  have hfs : fromInvQuot q σ hq hfin ≫ s = 𝟙 _ := by
    refine hom_ext_of_appLE (fromInvQuot q σ hq hfin) (fromInvQuot q σ hq hfin) _ _
      (by rw [Category.assoc, hsf, Category.comp_id]) (Category.id_comp _) (fun U hU e₁ e₂ => ?_)
    have he : q ⁻¹ᵁ U ≤ toInvQuot q σ hq hfin ⁻¹ᵁ (fromInvQuot q σ hq hfin ⁻¹ᵁ U) := by
      simp [← Scheme.Hom.comp_preimage]
    ext x
    apply toInvQuot_appLE_injective q σ hq hfin U hU he
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    have hc : toInvQuot q σ hq hfin ≫ fromInvQuot q σ hq hfin ≫ s = toInvQuot q σ hq hfin ≫ 𝟙 _ := by
      rw [← Category.assoc, toInvQuot_fromInvQuot, hs, Category.comp_id]
    exact congrArg (fun φ : Γ(invQuot q σ hq hfin, fromInvQuot q σ hq hfin ⁻¹ᵁ U) ⟶ Γ(X, q ⁻¹ᵁ U) =>
      φ x) (GeometricQuotient.appLE_congr' hc _ _ _ _)
  exact ⟨⟨s, hfs, hsf⟩⟩

include hfin in
/-- **For a categorical quotient, the pull-back of sections over an affine open is injective.** -/
theorem app_injective_of_isQuotient
    (hcat : ∀ {T : Scheme.{u}} (g : X ⟶ T), (∀ i, σ i ≫ g = g) → ∃! h : Y ⟶ T, q ≫ h = g)
    (U : Y.Opens) (hU : IsAffineOpen U) : Function.Injective (q.app U) := by
  haveI := isIso_fromInvQuot q σ hq hfin hcat
  have he : q ⁻¹ᵁ U ≤ toInvQuot q σ hq hfin ⁻¹ᵁ (fromInvQuot q σ hq hfin ⁻¹ᵁ U) := by
    simp [← Scheme.Hom.comp_preimage]
  have h : q.app U = (fromInvQuot q σ hq hfin).app U ≫
      (toInvQuot q σ hq hfin).appLE (fromInvQuot q σ hq hfin ⁻¹ᵁ U) (q ⁻¹ᵁ U) he := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact (GeometricQuotient.appLE_congr' (toInvQuot_fromInvQuot q σ hq hfin) _ _ _ _).symm
  rw [h]
  exact (toInvQuot_appLE_injective q σ hq hfin U hU he).comp
    (ConcreteCategory.bijective_of_isIso _).1

end VasiuICM.InvariantQuotientScheme
