import RequestProject.Vasiu.TensorIdempotentFiniteField
import RequestProject.Vasiu.StructureSheafLiteralFlatH0RingEquiv
import RequestProject.Vasiu.SchemeConnectedIdempotents

/-! For the actual geometric base change of a quasi-compact separated scheme
over a field, disconnectedness over any extension is detected over some
finite field extension. The initial nonemptiness is explicit; no finite
extension lifting over a local ring is asserted here. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

theorem scheme_disconnected_baseChange_detected_finite_field
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [QuasiCompact p] [IsSeparated p]
    [Nonempty ↥(pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})]
    (hK : ¬ ConnectedSpace ↥(pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L), Module.Finite k L ∧
      ¬ ConnectedSpace ↥(pullback p (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u}) := by
  classical
  letI := p.sectionsAlgebra ⊤
  let Y := pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  have hbad := mt (scheme_connectedSpace_iff_global_idempotents Y).2 hK
  push_neg at hbad
  obtain ⟨d,hd,hd0,hd1⟩ := hbad
  obtain ⟨E,hE⟩ := structureSheaf_literal_flat_H0_ringEquiv (D := K) p
  have he : IsIdempotentElem (E.symm d) := hd.map E.symm.toRingHom
  have he0 : E.symm d ≠ 0 := by
    intro hz
    apply hd0
    exact E.symm.injective (hz.trans E.symm.map_zero.symm)
  have he1 : E.symm d ≠ 1 := by
    intro hz
    apply hd1
    exact E.symm.injective (hz.trans E.symm.map_one.symm)
  obtain ⟨L,hL,hkL,hfinite,z,hz,hz0,hz1⟩ :=
    tensor_idempotent_detected_over_finite_field k K Γ(X,⊤) (E.symm d) he he0 he1
  letI := hL
  letI := hkL
  refine ⟨L,hL,hkL,hfinite,?_⟩
  obtain ⟨F,hF⟩ := structureSheaf_literal_flat_H0_ringEquiv (D := L) p
  intro hconn
  letI := hconn
  have ht := (scheme_connectedSpace_iff_global_idempotents
    (pullback p (Spec.map (CommRingCat.ofHom (algebraMap k L))))).1 hconn
      (F z) (hz.map F.toRingHom)
  rcases ht with hzero | hone
  · exact hz0 (F.injective (hzero.trans F.map_zero.symm))
  · exact hz1 (F.injective (hone.trans F.map_one.symm))

end VasiuICM
#print axioms VasiuICM.scheme_disconnected_baseChange_detected_finite_field
