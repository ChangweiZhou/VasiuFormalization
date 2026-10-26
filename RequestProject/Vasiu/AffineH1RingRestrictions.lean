/- Durable narrow H1-only donor extraction from ChangweiZhou/arithmetic-cohomology
commit 03b36f2e8cb87677f89b0db236195dbfa1380832; RequestProject/Geometry/TwoChartGluing.lean
Git blob 1aa7668d4c798247a1f558dc3a3329f4c8a704d4. Original source has no separate copyright header.
Adaptations: legacy module/public syntax removed; six imports redirected locally.
Only resO restriction definitions/lemmas retained; no two-chart bundle construction. -/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.Geom
variable {X : Scheme.{u}}
def resO {W W' : X.Opens} (h : W' ≤ W) : Γ(X, W) →+* Γ(X, W') :=
  (X.presheaf.map (homOfLE h).op).hom

@[simp] lemma resO_resO {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W') (s : Γ(X, W)) :
    resO h' (resO h s) = resO (h'.trans h) s := by
  simp only [resO, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

@[simp] lemma resO_refl {W : X.Opens} (h : W ≤ W) (s : Γ(X, W)) : resO h s = s := by
  simp only [resO]
  rw [show homOfLE h = 𝟙 W from rfl, op_id, X.presheaf.map_id]
  rfl

lemma resO_map {W W' : X.Opens} (i : W' ⟶ W) (s : Γ(X, W)) :
    X.presheaf.map i.op s = resO i.le s := rfl

/-- Two restrictions along (possibly different proofs of) inclusions agree after the obvious
further restriction; the key bookkeeping lemma. -/
lemma resO_congr {W W' : X.Opens} (h h' : W' ≤ W) (s : Γ(X, W)) : resO h s = resO h' s := rfl


end ArithCoh.Geom


#print axioms ArithCoh.Geom.resO_resO
