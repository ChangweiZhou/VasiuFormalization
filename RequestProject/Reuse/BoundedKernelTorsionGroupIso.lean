import RequestProject.Reuse.BoundedKernelTorsionRestrictionIso
import RequestProject.Reuse.CommGroupSchemeKernelGeometry

/-! Group compatibility and over-base geometry of the same bounded-kernel comparison. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}}

theorem boundedKernel_exists_torsionRestrictionGroupIso
    (G H : CommGroupSchemeOver S)
    (f : G.overObj ⟶ H.overObj) [IsMonHom f]
    (h : H.overObj ⟶ G.overObj) [IsMonHom h]
    (p r k : ℕ) (hrk : r ≤ k) (hf : f ≫ h = G.mulByNOver (p ^ r)) :
    let fn := intrinsicTorsionHomOver G H f (p ^ k)
    letI : IsMonHom fn := intrinsicTorsionHomOver_isMonHom G H f (p ^ k)
    let K0 := morphismKernel G H f
    let K1 := morphismKernel (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn
    ∃ (e : K1.carrier ≅ K0.carrier) (he : e.hom ≫ K0.hom = K1.hom),
      e.hom ≫ morphismKernelIncl G H f =
        morphismKernelIncl (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn ≫ G.torsionIncl (p ^ k) ∧
      e.inv ≫ morphismKernelIncl (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn =
        morphismKernelToPrimePowerTorsion G H f h p r hf ≫
          G.torsionInclusionOfDvd (Nat.pow_dvd_pow p hrk) ∧
      e.inv ≫ K1.hom = K0.hom ∧
      (let eS : K1.overObj ≅ K0.overObj := Over.isoMk e he
       IsMonHom eS.hom ∧ IsMonHom eS.inv) ∧
      (IsFinite K1.hom ↔ IsFinite K0.hom) ∧
      (Flat K1.hom ↔ Flat K0.hom) ∧
      (LocallyOfFinitePresentation K1.hom ↔ LocallyOfFinitePresentation K0.hom) := by
  dsimp only
  let fn := intrinsicTorsionHomOver G H f (p ^ k)
  letI : IsMonHom fn := intrinsicTorsionHomOver_isMonHom G H f (p ^ k)
  let K0 := morphismKernel G H f
  let K1 := morphismKernel (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn
  obtain ⟨e, hi, ht, hj, hu⟩ := boundedKernel_exists_torsionRestrictionIso G H f h p r k hrk hf
  have ht0 : e.hom ≫ K0.hom = K1.hom := ht
  have ht1 : e.inv ≫ K1.hom = K0.hom := hu
  let eS : K1.overObj ≅ K0.overObj := Over.isoMk e ht0
  let i0 : K0.overObj ⟶ G.overObj := Over.homMk (morphismKernelIncl G H f)
    (morphismKernelIncl_comp_hom G H f)
  let i1 : K1.overObj ⟶ (G.torsion (p ^ k)).overObj :=
    Over.homMk (morphismKernelIncl (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn)
      (morphismKernelIncl_comp_hom _ _ fn)
  haveI : IsMonHom i0 := morphismKernelIncl_isMonHom G H f
  haveI : IsMonHom i1 := morphismKernelIncl_isMonHom _ _ fn
  haveI : Mono i0.left := by
    change Mono (pullback.fst f.left H.one)
    infer_instance
  haveI : Mono i0 := Over.mono_of_mono_left _
  have hc : eS.hom ≫ i0 = i1 ≫ G.torsionInclOver (p ^ k) := by
    apply Over.OverMorphism.ext
    exact hi
  haveI : IsMonHom eS.hom := by
    apply isMonHom_of_pointwise
    · intro Y
      apply (cancel_mono i0).1
      simp only [Category.assoc, hc, MonObj.one_comp]
    · intro Y a b
      apply (cancel_mono i0).1
      simp only [Category.assoc, hc, MonObj.mul_comp]
  have hgroup : IsMonHom eS.hom ∧ IsMonHom eS.inv := ⟨inferInstance, inferInstance⟩
  have hfinite : IsFinite K1.hom ↔ IsFinite K0.hom := by
    constructor
    · intro hF
      letI := hF
      rw [← ht1]
      infer_instance
    · intro hF
      letI := hF
      rw [← ht0]
      infer_instance
  have hflat : Flat K1.hom ↔ Flat K0.hom := by
    constructor
    · intro hF
      letI := hF
      rw [← ht1]
      infer_instance
    · intro hF
      letI := hF
      rw [← ht0]
      infer_instance
  have hlfp : LocallyOfFinitePresentation K1.hom ↔ LocallyOfFinitePresentation K0.hom := by
    constructor
    · intro hF
      letI := hF
      rw [← ht1]
      infer_instance
    · intro hF
      letI := hF
      rw [← ht0]
      infer_instance
  exact ⟨e, ht0, hi, hj, ht1, hgroup, hfinite, hflat, hlfp⟩
end VasiuICM.CommGroupSchemeOver
