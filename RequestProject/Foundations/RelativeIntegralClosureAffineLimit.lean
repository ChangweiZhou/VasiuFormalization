import RequestProject.Foundations.IntegralClosureDirectedLimit
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-! Actual affine-limit section rings and relative integral closedness. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace VasiuICM.RelativeNormalizationAffineLimit
universe u

section RingTransport

variable {A B A' B' : Type*} [CommRing A] [CommRing B]
  [CommRing A'] [CommRing B']

/-- Transport relative integral closedness through an actual commuting pair
of ring equivalences. -/
theorem isIntegrallyClosedIn_of_ringEquiv
    (f : A →+* B) (f' : A' →+* B') (eA : A ≃+* A') (eB : B ≃+* B')
    (hcomm : eB.toRingHom.comp f = f'.comp eA.toRingHom)
    (hclosed : letI := f.toAlgebra; IsIntegrallyClosedIn A B) :
    letI := f'.toAlgebra
    IsIntegrallyClosedIn A' B' := by
  letI := f.toAlgebra
  letI := f'.toAlgebra
  letI : IsIntegrallyClosedIn A B := hclosed
  have hcomm' : eB.symm.toRingHom.comp f' = f.comp eA.symm.toRingHom := by
    ext a
    change eB.symm (f' a) = f (eA.symm a)
    apply eB.injective
    have h : eB (f (eA.symm a)) = f' (eA (eA.symm a)) :=
      DFunLike.congr_fun hcomm (eA.symm a)
    simpa only [RingEquiv.apply_symm_apply] using! h.symm
  apply isIntegrallyClosedIn_iff.mpr
  constructor
  · intro a b hab
    apply eA.symm.injective
    apply IsIntegralClosure.algebraMap_injective A A B
    change f (eA.symm a) = f (eA.symm b)
    have ha : eB.symm (f' a) = f (eA.symm a) := DFunLike.congr_fun hcomm' a
    have hb : eB.symm (f' b) = f (eA.symm b) := DFunLike.congr_fun hcomm' b
    exact ha.symm.trans ((congrArg eB.symm hab).trans hb)
  · intro x hx
    have hx' : f.IsIntegralElem (eB.symm x) := by
      have h := RingHom.IsIntegralElem.map (f := f') hx eB.symm.toRingHom
      rw [hcomm'] at h
      exact h.of_comp
    obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hx'
    refine ⟨eA a, ?_⟩
    change f' (eA a) = x
    change f a = eB.symm x at ha
    have h : eB (f a) = f' (eA a) := DFunLike.congr_fun hcomm a
    rw [ha, RingEquiv.apply_symm_apply] at h
    exact h.symm

end RingTransport

section AffineSections

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (D : ιᵒᵖ ⥤ Scheme.{u})

/-- Coordinate rings of the actual affine stages. -/
abbrev sectionRing (i : ι) : Type u := Γ(D.obj (Opposite.op i), ⊤)

/-- The actual pullback on global sections along a transition. -/
def sectionMap (i j : ι) (h : i ≤ j) : sectionRing D i →+* sectionRing D j :=
  (D.map (homOfLE h).op).appTop.hom

instance sectionMap_directedSystem :
    DirectedSystem (sectionRing D) (fun i j h => sectionMap D i j h) where
  map_self := by
    intro i x
    change (D.map (𝟙 (Opposite.op i))).appTop x = x
    simp
  map_map := by
    intro k j i hij hjk x
    change ((D.map (homOfLE hij).op).appTop ≫
      (D.map (homOfLE hjk).op).appTop) x = _
    rw [← Scheme.Hom.comp_appTop, ← D.map_comp]
    rfl

variable (c : Cone D)

/-- The canonical map from the explicit direct limit to the coordinate
ring of the actual scheme limit. -/
def limitSectionMap :
    Ring.DirectLimit (sectionRing D) (fun i j h => sectionMap D i j h) →+*
      ↑(c.pt.presheaf.obj (Opposite.op ⊤)) :=
  Ring.DirectLimit.lift _ _ _ (fun i => (c.π.app (Opposite.op i)).appTop.hom)
    (fun i j h x => by
      exact congrArg (fun f : c.pt ⟶ D.obj (Opposite.op i) => f.appTop.hom x)
        (c.w (homOfLE h).op))

@[simp]
theorem limitSectionMap_of (i : ι) (x : sectionRing D i) :
    limitSectionMap D c
      (Ring.DirectLimit.of (sectionRing D) (fun i j h => sectionMap D i j h) i x) =
      (c.π.app (Opposite.op i)).appTop x :=
  Ring.DirectLimit.lift_of _ _ _ _ _

variable (hc : IsLimit c) [∀ i, IsAffine (D.obj i)]
  (hinj : ∀ {i j : ιᵒᵖ} (f : i ⟶ j), Function.Injective (D.map f).appTop)

include hc hinj in
/-- Injective transition maps make each actual limiting section map
injective; equality at the limit already holds at a finite stage. -/
theorem limit_appTop_injective (i : ι) :
    Function.Injective (c.π.app (Opposite.op i)).appTop := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨j, f, hf⟩ := exists_appTop_map_eq_zero_of_isAffine_of_isLimit
    D c hc (Opposite.op i) x hx
  apply hinj f
  simpa using! hf

include hc hinj in
/-- The actual coordinate ring of an affine inverse limit is the explicit
ring direct limit used in the relative integral-closure theorem. -/
noncomputable def limitSectionEquiv :
    Ring.DirectLimit (sectionRing D) (fun i j h => sectionMap D i j h) ≃+*
      ↑(c.pt.presheaf.obj (Opposite.op ⊤)) :=
  RingEquiv.ofBijective (limitSectionMap D c) (by
    constructor
    · dsimp only [limitSectionMap]
      apply Ring.DirectLimit.lift_injective
      exact fun i => limit_appTop_injective D c hc hinj i
    · intro x
      obtain ⟨i, y, hy⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit D c hc x
      exact ⟨Ring.DirectLimit.of _ _ i.unop y, by simpa using! hy⟩)

@[simp]
theorem limitSectionEquiv_apply
    (x : Ring.DirectLimit (sectionRing D) (fun i j h => sectionMap D i j h)) :
    limitSectionEquiv D c hc hinj x = limitSectionMap D c x := rfl

end AffineSections

section Pairs

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {D E : ιᵒᵖ ⥤ Scheme.{u}} [∀ i, IsAffine (D.obj i)] [∀ i, IsAffine (E.obj i)]
  (α : E ⟶ D) (cD : Cone D) (cE : Cone E)
  (hcD : IsLimit cD) (hcE : IsLimit cE)
  (p : cE.pt ⟶ cD.pt)
  (hp : ∀ i, cE.π.app i ≫ α.app i = p ≫ cD.π.app i)
  (hD : ∀ {i j} (f : i ⟶ j), Function.Injective (D.map f).appTop)
  (hE : ∀ {i j} (f : i ⟶ j), Function.Injective (E.map f).appTop)

include hcD hcE hp hD hE in
/-- Relative integral closedness passes from a directed system of affine
scheme pairs to the actual morphism of their actual limits. -/
theorem isIntegrallyClosedIn_appTop_of_isLimit
    (hclosed : ∀ i,
      letI := (α.app i).appTop.hom.toAlgebra
      IsIntegrallyClosedIn Γ(D.obj i, ⊤) Γ(E.obj i, ⊤)) :
    letI := p.appTop.hom.toAlgebra
    IsIntegrallyClosedIn Γ(cD.pt, ⊤) Γ(cE.pt, ⊤) := by
  let a (i : ι) : sectionRing D i →+* sectionRing E i :=
    (α.app (Opposite.op i)).appTop.hom
  have ha : ∀ i j h,
      (a j).comp (sectionMap D i j h) = (sectionMap E i j h).comp (a i) := by
    intro i j h
    ext x
    simpa only [a, sectionMap, Scheme.Hom.comp_appTop,
      CommRingCat.hom_comp, RingHom.comp_apply] using congrArg
        (fun f : E.obj (Opposite.op j) ⟶ D.obj (Opposite.op i) => f.appTop.hom x)
        (α.naturality (homOfLE h).op).symm
  let φ := Ring.DirectLimit.map a ha
  have hφ : letI := φ.toAlgebra
      IsIntegrallyClosedIn
        (Ring.DirectLimit (sectionRing D) (fun i j h => sectionMap D i j h))
        (Ring.DirectLimit (sectionRing E) (fun i j h => sectionMap E i j h)) := by
    apply isIntegrallyClosedIn_directLimit (sectionRing D) (sectionRing E)
      (sectionMap D) (sectionMap E) a ha
      (fun _ _ h => hD (homOfLE h).op) (fun _ _ h => hE (homOfLE h).op)
    · intro i x hx
      letI := (a i).toAlgebra
      letI := hclosed (Opposite.op i)
      exact IsIntegrallyClosedIn.algebraMap_eq_of_integral hx
    · intro i
      letI := (a i).toAlgebra
      letI := hclosed (Opposite.op i)
      exact IsIntegralClosure.algebraMap_injective (sectionRing D i)
        (sectionRing D i) (sectionRing E i)
  let eD := limitSectionEquiv D cD hcD hD
  let eE := limitSectionEquiv E cE hcE hE
  have hcomm : eE.toRingHom.comp φ = p.appTop.hom.comp eD.toRingHom := by
    apply Ring.DirectLimit.hom_ext
    intro i
    ext x
    change limitSectionMap E cE (φ (Ring.DirectLimit.of _ _ i x)) =
      p.appTop (limitSectionMap D cD (Ring.DirectLimit.of _ _ i x))
    rw [Ring.DirectLimit.map_apply_of, limitSectionMap_of, limitSectionMap_of]
    simpa only [a, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
      RingHom.comp_apply] using! congrArg
        (fun f : cE.pt ⟶ D.obj (Opposite.op i) => f.appTop.hom x)
        (hp (Opposite.op i))
  exact isIntegrallyClosedIn_of_ringEquiv φ p.appTop.hom eD eE hcomm hφ

end Pairs

end VasiuICM.RelativeNormalizationAffineLimit

#print axioms VasiuICM.RelativeNormalizationAffineLimit.isIntegrallyClosedIn_of_ringEquiv
#print axioms VasiuICM.RelativeNormalizationAffineLimit.limitSectionEquiv
#print axioms VasiuICM.RelativeNormalizationAffineLimit.isIntegrallyClosedIn_appTop_of_isLimit
