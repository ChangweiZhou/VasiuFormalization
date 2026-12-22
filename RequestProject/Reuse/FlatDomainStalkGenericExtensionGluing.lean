import RequestProject.Reuse.LiteralGenericPullbackMap
import RequestProject.Reuse.FlatDomainStalkGenericMorphismUniqueness
import Mathlib.AlgebraicGeometry.Gluing

/-! Gluing actual local extensions, with overlap compatibility PRODUCED from
flat generic density and domain stalks. The local extensions remain the exact
affine algebraic work; this theorem does not assume a global extension property.
No Noetherian neighborhoods or finite-presentation hypothesis on the target. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.LiteralGenericGluing

abbrev arithmeticGenericMap (O : Type) [CommRing O] :
    Spec (CommRingCat.of (FractionRing O)) ⟶ Spec (CommRingCat.of O) :=
  Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Y Z : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of O)) [Flat fY]
variable (hdom : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) [Z.IsSeparated]
variable (C : Y.OpenCover)
variable (u : pullback fY (arithmeticGenericMap O) ⟶ Z)
variable (v : ∀ i, C.X i ⟶ Z)
variable (hv : ∀ i,
  pullback.fst (C.f i ≫ fY) (arithmeticGenericMap O) ≫ v i =
    mapOver (arithmeticGenericMap O) (C.f i ≫ fY) fY (C.f i) rfl ≫ u)

include hdom hv in
theorem localExtensions_overlap (i j : C.I₀) :
    pullback.fst (C.f i) (C.f j) ≫ v i =
      pullback.snd (C.f i) (C.f j) ≫ v j := by
  let W := pullback (C.f i) (C.f j)
  let a : W ⟶ C.X i := pullback.fst _ _
  let b : W ⟶ C.X j := pullback.snd _ _
  let fW := a ≫ C.f i ≫ fY
  have hb : b ≫ (C.f j ≫ fY) = fW := by
    dsimp [fW,a,b]
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
  letI : Flat fW := by dsimp [fW,a]; infer_instance
  have hw : ∀ w : W, IsDomain (W.presheaf.stalk w) := by
    intro w
    letI := hdom ((a ≫ C.f i) w)
    exact MulEquiv.isDomain (Y.presheaf.stalk ((a ≫ C.f i) w))
      (asIso ((a ≫ C.f i).stalkMap w)).commRingCatIsoToRingEquiv.symm.toMulEquiv
  apply flatDomainStalk_hom_eq_of_generic_eq fW hw
  let ai := mapOver (arithmeticGenericMap O) fW (C.f i ≫ fY) a rfl
  let bj := mapOver (arithmeticGenericMap O) fW (C.f j ≫ fY) b hb
  have hi : pullback.fst fW (arithmeticGenericMap O) ≫ (a ≫ v i) =
      ai ≫ mapOver (arithmeticGenericMap O) (C.f i ≫ fY) fY (C.f i) rfl ≫ u := by
    rw [← mapOver_fst_assoc (arithmeticGenericMap O) fW (C.f i ≫ fY) a rfl,
      hv i]
  have hj : pullback.fst fW (arithmeticGenericMap O) ≫ (b ≫ v j) =
      bj ≫ mapOver (arithmeticGenericMap O) (C.f j ≫ fY) fY (C.f j) rfl ≫ u := by
    rw [← mapOver_fst_assoc (arithmeticGenericMap O) fW (C.f j ≫ fY) b hb,
      hv j]
  have hab : ai ≫ mapOver (arithmeticGenericMap O) (C.f i ≫ fY) fY (C.f i) rfl =
      bj ≫ mapOver (arithmeticGenericMap O) (C.f j ≫ fY) fY (C.f j) rfl := by
    apply pullback.hom_ext
    · dsimp [ai,bj]
      simp only [Category.assoc, mapOver_fst_assoc, mapOver_fst]
      simpa only [a,b,Category.assoc] using! congrArg
        (fun k : W ⟶ Y => pullback.fst fW (arithmeticGenericMap O) ≫ k)
        (pullback.condition (f := C.f i) (g := C.f j))
    · simp [ai,bj,Category.assoc]
  exact hi.trans ((congrArg (fun k => k ≫ u) hab).trans hj.symm)

include hdom hv in
theorem existsUnique_extension_of_local_extensions :
    ∃! w : Y ⟶ Z, pullback.fst fY (arithmeticGenericMap O) ≫ w = u := by
  let hc := localExtensions_overlap fY hdom C u v hv
  let w := C.glueMorphisms v hc
  have hw : pullback.fst fY (arithmeticGenericMap O) ≫ w = u := by
    apply Scheme.Cover.hom_ext (C.pullback₁ (pullback.fst fY (arithmeticGenericMap O)))
    intro i
    change pullback.fst (pullback.fst fY (arithmeticGenericMap O)) (C.f i) ≫
        (pullback.fst fY (arithmeticGenericMap O) ≫ w) =
      pullback.fst (pullback.fst fY (arithmeticGenericMap O)) (C.f i) ≫ u
    rw [← Category.assoc, pullback.condition, Category.assoc]
    have hwi : C.f i ≫ w = v i := C.ι_glueMorphisms v hc i
    rw [hwi]
    have h := congrArg (fun k => coverLift (arithmeticGenericMap O) fY (C.f i) ≫ k) (hv i)
    simpa only [← Category.assoc, coverLift_fst, coverLift_mapOver] using! h
  refine ⟨w,hw,?_⟩
  intro w' hw'
  exact flatDomainStalk_hom_eq_of_generic_eq fY hdom w' w (hw'.trans hw.symm)

end VasiuICM.LiteralGenericGluing
#print axioms VasiuICM.LiteralGenericGluing.localExtensions_overlap
#print axioms VasiuICM.LiteralGenericGluing.existsUnique_extension_of_local_extensions
