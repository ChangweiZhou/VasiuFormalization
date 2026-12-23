/- Exact narrow donor adaptation from ChangweiZhou/arithmetic-cohomology
commit 03b36f2e8cb87677f89b0db236195dbfa1380832, RequestProject/TwistGeneration/AffineDenominators.lean.
Git blob 937d062106409bcdf689f223db94ee62933f1250; original SHA256 af755ff5b51b7aa5d92c8d202c7154140d466421568d95e5e024ecbb5c3bcc3a.
Original comments and notices retained. Adaptations: module/public wrappers removed;
imports remapped within this bounded affine-localization closure; all source
heartbeat overrides removed. AffineDenominators additionally replaces Away.surj
with native IsLocalizedModule.surj and its powers witness. No all-degree
cohomology or base-change conclusion is imported. -/

import RequestProject.Vasiu.DonorAffineQuasicoherent
import RequestProject.Vasiu.DonorCoherenceDescent

/-! Actual denominator clearing for quasicoherent modules on affine opens.
Both conclusions concern the original sheaf and the actual scheme basic open. -/

noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance (X : Scheme.{u}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance (X : Scheme.{u}) (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

namespace ArithCoh.TwistGeneration

/-- Open restriction preserves the actual local presentations defining quasicoherence. -/
theorem restrict_isQuasicoherent {X Y : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (g : Y ⟶ X) [IsOpenImmersion g] :
    (F.restrict g).IsQuasicoherent := by
  obtain ⟨ι, V, P, hV, -⟩ := F.exists_isOpenCover_presentation
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u} (F.restrict g) := {
    I := ι
    X := fun i ↦ g ⁻¹ᵁ V i
    coversTop := (Opens.coversTop_iff _ _).mpr (g.iSup_preimage_eq_top hV)
    presentation i := by
      let e : (F.restrict (V i).ι).restrict (g ∣_ V i) ≅
          (F.restrict g).restrict (g ⁻¹ᵁ V i).ι :=
        ((Scheme.Modules.restrictFunctorComp (g ∣_ V i) (V i).ι).app F).symm ≪≫
          (Scheme.Modules.restrictFunctorCongr (morphismRestrict_ι g (V i))).app F ≪≫
          (Scheme.Modules.restrictFunctorComp (g ⁻¹ᵁ V i).ι g).app F
      exact Scheme.Modules.presentationOverOfRestrict _ _
        (SheafOfModules.Presentation.of_isIso.{u, u, u} e.hom
          (Scheme.Modules.presentationRestrict (g ∣_ V i) (P i))) }
  exact D.isQuasicoherent

variable {X : Scheme.{u}} (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)

/-- The actual sections on an affine chart are obtained from the canonical Spec restriction. -/
private def affineSectionsIso (V : (Spec Γ(X, U)).Opens) (W : X.Opens)
    (hW : W = hU.fromSpec ''ᵁ V) :
    Γ(F.restrict hU.fromSpec, V) ≅ Γ(F, W) :=
  F.restrictAppIso hU.fromSpec V ≪≫ F.presheaf.mapIso (eqToIso hW).op

private lemma affineSectionsIso_smul (V : (Spec Γ(X, U)).Opens) (W : X.Opens)
    (hW : W = hU.fromSpec ''ᵁ V) (hWU : W ≤ U) (r : Γ(X, U))
    (s : Γ(F.restrict hU.fromSpec, V)) :
    (affineSectionsIso F hU V W hW).hom (r • s) =
      X.presheaf.map (homOfLE hWU).op r •
        (affineSectionsIso F hU V W hW).hom s := by
  have hVU : V ≤ hU.fromSpec ⁻¹ᵁ U := by rw [hU.fromSpec_preimage_self]; exact le_top
  have happ : hU.fromSpec.appLE U V hVU =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map V.leTop.op := by
    simp only [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc,
      ← Functor.map_comp]
    rfl
  have hring :
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map V.leTop.op ≫
        (hU.fromSpec.appIso V).inv ≫ X.presheaf.map (eqToHom hW).op =
          X.presheaf.map (homOfLE hWU).op := by
    rw [← Category.assoc, ← happ, Scheme.Hom.appLE_appIso_inv_assoc,
      ← X.presheaf.map_comp]
    rfl
  change F.presheaf.map (eqToHom hW).op
    ((F.restrictAppIso hU.fromSpec V).hom (r • s)) = _
  rw [Scheme.Modules.smul_Spec_def, Scheme.Modules.smul_restrictAppIso_hom_apply,
    F.map_smul]
  have hr := congrArg (fun k : Γ(X, U) ⟶ Γ(X, W) ↦ k r) hring
  change X.presheaf.map (eqToHom hW).op ((hU.fromSpec.appIso V).inv
    ((Spec Γ(X, U)).presheaf.map V.leTop.op ((Scheme.ΓSpecIso Γ(X, U)).inv r))) =
      X.presheaf.map (homOfLE hWU).op r at hr
  rw [hr]
  rfl

variable [F.IsQuasicoherent]

include hU in
/-- A section on the actual distinguished open of an affine chart lifts after a power.
The scalar on the distinguished open is the actual restriction of `f ^ n`. -/
theorem affine_exists_pow_smul_lift (f : Γ(X, U)) (s : Γ(F, X.basicOpen f)) :
    ∃ (n : ℕ) (t : Γ(F, U)),
      F.presheaf.map (homOfLE (X.basicOpen_le f)).op t =
        X.presheaf.map (homOfLE (X.basicOpen_le f)).op (f ^ n) • s := by
  let M : (Spec Γ(X, U)).Modules := F.restrict hU.fromSpec
  haveI : M.IsQuasicoherent := restrict_isQuasicoherent F hU.fromSpec
  haveI : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  let ρ : op (⊤ : (Spec Γ(X, U)).Opens) ⟶ op (PrimeSpectrum.basicOpen f) :=
    (homOfLE (show (PrimeSpectrum.basicOpen f : (Spec Γ(X, U)).Opens) ≤ ⊤ from le_top)).op
  have hloc : IsLocalizedModule.Away f
      ((modulesSpecToSheaf.obj M).val.map ρ).hom :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance f
  have htop : U = hU.fromSpec ''ᵁ ⊤ := by simp
  let e₀ : Γ(M, ⊤) ≅ Γ(F, U) := affineSectionsIso F hU ⊤ U htop
  let e₁ : Γ(M, PrimeSpectrum.basicOpen f) ≅ Γ(F, X.basicOpen f) :=
    affineSectionsIso F hU (PrimeSpectrum.basicOpen f) (X.basicOpen f)
    (hU.fromSpec_image_basicOpen f).symm
  have hres : M.presheaf.map ρ ≫ e₁.hom =
      e₀.hom ≫ F.presheaf.map (homOfLE (X.basicOpen_le f)).op := by
    dsimp only [e₀, e₁, affineSectionsIso, Iso.trans_hom, Functor.mapIso_hom,
      Iso.op_hom, eqToIso.hom, M]
    rw [← Category.assoc, Scheme.Modules.map_restrictAppIso_hom]
    simp only [Category.assoc, ← F.presheaf.map_comp]
    congr 1
  letI := hloc
  obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, ht⟩ := IsLocalizedModule.surj
    (Submonoid.powers f) ((modulesSpecToSheaf.obj M).val.map ρ).hom (e₁.inv s)
  change f ^ n • e₁.inv s = M.presheaf.map ρ t at ht
  refine ⟨n, e₀.hom t, ?_⟩
  have hr := congrArg (fun k : Γ(M, ⊤) ⟶ Γ(F, X.basicOpen f) ↦ k t) hres
  change e₁.hom (M.presheaf.map ρ t) =
    F.presheaf.map (homOfLE (X.basicOpen_le f)).op (e₀.hom t) at hr
  rw [← hr, ← ht]
  have hs := affineSectionsIso_smul F hU (PrimeSpectrum.basicOpen f) (X.basicOpen f)
    (hU.fromSpec_image_basicOpen f).symm (X.basicOpen_le f) (f ^ n) (e₁.inv s)
  change e₁.hom (f ^ n • e₁.inv s) =
    X.presheaf.map (homOfLE (X.basicOpen_le f)).op (f ^ n) • e₁.hom (e₁.inv s) at hs
  simpa only [Iso.inv_hom_id_apply] using! hs

include hU in
/-- A section that vanishes on the actual distinguished open is killed by a power. -/
theorem affine_exists_pow_smul_eq_zero (f : Γ(X, U)) (t : Γ(F, U))
    (ht : F.presheaf.map (homOfLE (X.basicOpen_le f)).op t = 0) :
    ∃ n : ℕ, f ^ n • t = 0 := by
  let M : (Spec Γ(X, U)).Modules := F.restrict hU.fromSpec
  haveI : M.IsQuasicoherent := restrict_isQuasicoherent F hU.fromSpec
  haveI : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  let ρ : op (⊤ : (Spec Γ(X, U)).Opens) ⟶ op (PrimeSpectrum.basicOpen f) :=
    (homOfLE (show (PrimeSpectrum.basicOpen f : (Spec Γ(X, U)).Opens) ≤ ⊤ from le_top)).op
  have hloc : IsLocalizedModule.Away f
      ((modulesSpecToSheaf.obj M).val.map ρ).hom :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance f
  have htop : U = hU.fromSpec ''ᵁ ⊤ := by simp
  let e₀ : Γ(M, ⊤) ≅ Γ(F, U) := affineSectionsIso F hU ⊤ U htop
  let e₁ : Γ(M, PrimeSpectrum.basicOpen f) ≅ Γ(F, X.basicOpen f) :=
    affineSectionsIso F hU (PrimeSpectrum.basicOpen f) (X.basicOpen f)
    (hU.fromSpec_image_basicOpen f).symm
  have hres : M.presheaf.map ρ ≫ e₁.hom =
      e₀.hom ≫ F.presheaf.map (homOfLE (X.basicOpen_le f)).op := by
    dsimp only [e₀, e₁, affineSectionsIso, Iso.trans_hom, Functor.mapIso_hom,
      Iso.op_hom, eqToIso.hom, M]
    rw [← Category.assoc, Scheme.Modules.map_restrictAppIso_hom]
    simp only [Category.assoc, ← F.presheaf.map_comp]
    congr 1
  have hz : M.presheaf.map ρ (e₀.inv t) = 0 := by
    apply (ConcreteCategory.bijective_of_isIso e₁.hom).injective
    have hr := congrArg (fun k : Γ(M, ⊤) ⟶ Γ(F, X.basicOpen f) ↦ k (e₀.inv t)) hres
    change e₁.hom (M.presheaf.map ρ (e₀.inv t)) =
      F.presheaf.map (homOfLE (X.basicOpen_le f)).op (e₀.hom (e₀.inv t)) at hr
    simpa only [Iso.inv_hom_id_apply, ht, map_zero] using! hr
  letI := hloc
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers f)
    ((modulesSpecToSheaf.obj M).val.map ρ).hom).mp hz
  refine ⟨n, ?_⟩
  have hs := affineSectionsIso_smul F hU ⊤ U htop le_rfl (f ^ n) (e₀.inv t)
  change e₀.hom (f ^ n • e₀.inv t) =
    X.presheaf.map (homOfLE le_rfl).op (f ^ n) • e₀.hom (e₀.inv t) at hs
  have H := congrArg (fun x : Γ(M, ⊤) ↦ e₀.hom x) hn
  have he : (homOfLE (le_refl U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  simpa only [he, X.presheaf.map_id, CommRingCat.id_apply,
    Iso.inv_hom_id_apply, map_zero] using hs.symm.trans (H.trans (map_zero e₀.hom.hom))

end ArithCoh.TwistGeneration

#print axioms ArithCoh.TwistGeneration.affine_exists_pow_smul_lift
#print axioms ArithCoh.TwistGeneration.affine_exists_pow_smul_eq_zero
