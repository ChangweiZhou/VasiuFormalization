import RequestProject.Vasiu.AffineGroupInnerHom

noncomputable section
universe u v w
namespace VasiuICM.AffineGroupHopf
variable {k : Type u} [CommRing k]

/-- The universal coordinate-algebra-valued point detects actual Hopf maps. -/
theorem Hom.ext_of_pointsMap_universal
    {G H : AffineGroupHopf.{u,v} k} {f h : AffineGroupHopf.Hom G H}
    (he : Hom.pointsMap f (Points.ofAlgHom (AlgHom.id k G.Coord)) =
      Hom.pointsMap h (Points.ofAlgHom (AlgHom.id k G.Coord))) : f = h := by
  apply Hom.ext
  intro a
  exact congrArg (fun x : H.Points G.Coord => x a) he

/-- Exact compatibility of the native point map with coefficient extension. -/
theorem Hom.pointsMap_mapAlg
    {G H : AffineGroupHopf.{u,v} k} (f : AffineGroupHopf.Hom G H)
    {A : Type w} [CommRing A] [Algebra k A] (g : G.Points k) :
    Hom.pointsMap f (Points.mapAlg G (Algebra.ofId k A) g) =
      Points.mapAlg H (Algebra.ofId k A) (Hom.pointsMap f g) := rfl

/-- Naturality of actual algebraic inner conjugation, as equality of full
Hopf morphisms, not only of real-point or imaginary-point evaluations. -/
theorem innerHom_naturality
    {G H : AffineGroupHopf.{u,v} k} (f : AffineGroupHopf.Hom G H)
    (g : G.Points k) :
    Hom.comp (innerHom H (Hom.pointsMap f g)) f =
      Hom.comp f (innerHom G g) := by
  apply Hom.ext_of_pointsMap_universal
  rw [Hom.pointsMap_comp, Hom.pointsMap_comp,
    innerHom_pointsMap, innerHom_pointsMap, map_mul, map_mul, map_inv,
    Hom.pointsMap_mapAlg]

/-- Composition of inner conjugations retains the literal multiplication
order of the two conjugating base points. -/
theorem innerHom_mul (G : AffineGroupHopf.{u,v} k) (a b : G.Points k) :
    innerHom G (a*b) = Hom.comp (innerHom G a) (innerHom G b) := by
  apply Hom.ext_of_pointsMap_universal
  rw [Hom.pointsMap_comp, innerHom_pointsMap, innerHom_pointsMap, innerHom_pointsMap]
  simp only [map_mul, mul_inv_rev, mul_assoc]

#print axioms Hom.ext_of_pointsMap_universal
#print axioms Hom.pointsMap_mapAlg
#print axioms innerHom_naturality
#print axioms innerHom_mul
end VasiuICM.AffineGroupHopf
