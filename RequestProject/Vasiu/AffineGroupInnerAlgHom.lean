import RequestProject.Concrete.AffineGroupPoints

noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
universe u v w
namespace VasiuICM.AffineGroupHopf
variable {k : Type u} [CommRing k]

/-- Conjugation of the universal represented point gives an actual algebra
endomorphism of the coordinate ring. Coalgebra compatibility is separate. -/
def innerAlgHom (G : AffineGroupHopf.{u,v} k) (g : G.Points k) :
    G.Coord →ₐ[k] G.Coord :=
  Points.toAlgHom
    (Points.mapAlg G (Algebra.ofId k G.Coord) g *
      Points.ofAlgHom (AlgHom.id k G.Coord) *
        (Points.mapAlg G (Algebra.ofId k G.Coord) g)⁻¹)

/-- Exact conjugation readback on every coefficient algebra. -/
theorem innerAlgHom_comp (G : AffineGroupHopf.{u,v} k) (g : G.Points k)
    {A : Type w} [CommRing A] [Algebra k A] (x : G.Points A) :
    (Points.toAlgHom x).comp (innerAlgHom G g) =
      Points.toAlgHom
        (Points.mapAlg G (Algebra.ofId k A) g * x *
          (Points.mapAlg G (Algebra.ofId k A) g)⁻¹) := by
  have hc : Points.mapAlg G (Points.toAlgHom x)
      (Points.mapAlg G (Algebra.ofId k G.Coord) g) =
        Points.mapAlg G (Algebra.ofId k A) g := by
    apply Points.ext
    intro a
    change (Points.toAlgHom x) (algebraMap k G.Coord (g a)) = algebraMap k A (g a)
    exact (Points.toAlgHom x).commutes (g a)
  have hi : Points.mapAlg G (Points.toAlgHom x)
      (Points.ofAlgHom (AlgHom.id k G.Coord)) = x := by
    apply Points.ext
    intro a
    rfl
  change Points.toAlgHom (Points.mapAlg G (Points.toAlgHom x)
    (Points.mapAlg G (Algebra.ofId k G.Coord) g *
      Points.ofAlgHom (AlgHom.id k G.Coord) *
        (Points.mapAlg G (Algebra.ofId k G.Coord) g)⁻¹)) = _
  rw [map_mul, map_mul, map_inv, hc, hi]

#print axioms innerAlgHom
#print axioms innerAlgHom_comp
end VasiuICM.AffineGroupHopf
