import RequestProject.Vasiu.NativeCubicTraceOpenScalars

/-! Recover the literal algebra evaluation from a complex section lying in
an original affine open, with its original scalar map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (W : WeierstrassCurve ℂ) [W.IsElliptic]
variable {A : Type} [CommRing A]
variable (j : Spec (CommRingCat.of A) ⟶ projectiveScheme W) [IsOpenImmersion j]

 theorem exists_openSection_algebraPoint
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (structureMorphism W))
    (hs : Set.range s.val ⊆ Set.range j) :
    letI : Algebra ℂ A := (traceOpenBaseMap W j).toAlgebra
    ∃ a : A →ₐ[ℂ] ℂ, Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j = s.val := by
  letI : Algebra ℂ A := (traceOpenBaseMap W j).toAlgebra
  let q := IsOpenImmersion.lift j s.val hs
  have hq : q ≫ j = s.val := IsOpenImmersion.lift_fac _ _ _
  let a : A →+* ℂ := (Spec.preimage q).hom
  have ha : a.comp (traceOpenBaseMap W j) = RingHom.id ℂ := by
    have he : CommRingCat.ofHom (a.comp (traceOpenBaseMap W j)) =
        CommRingCat.ofHom (RingHom.id ℂ) := by
      apply Spec.map_injective
      rw [CommRingCat.ofHom_comp,Spec.map_comp]
      change Spec.map (Spec.preimage q) ≫ Spec.map (Spec.preimage (j ≫ structureMorphism W)) = _
      rw [Spec.map_preimage,Spec.map_preimage,← Category.assoc,hq,s.property]
      exact (Spec.map_id _).symm
    exact congrArg CommRingCat.Hom.hom he
  let f : A →ₐ[ℂ] ℂ :=
    { a with commutes' := fun c => RingHom.congr_fun ha c }
  refine ⟨f,?_⟩
  change Spec.map (Spec.preimage q) ≫ j = _
  rw [Spec.map_preimage]
  exact hq

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.exists_openSection_algebraPoint
