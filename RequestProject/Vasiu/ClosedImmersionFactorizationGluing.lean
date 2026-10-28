import RequestProject.Vasiu.SchemeTwoOpenGluing
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- Genuine local lifts through a closed immersion glue to a unique global
lift, retaining the literal chart readbacks. This says nothing about the
resulting source map being an immersion. -/
theorem existsUnique_closedImmersion_factorization_of_two_open_cover
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (i : Z ⟶ Y) [IsClosedImmersion i]
    (U V : X.Opens) (hcover : U ⊔ V = ⊤)
    (u : U.toScheme ⟶ Z) (v : V.toScheme ⟶ Z)
    (hu : u ≫ i = U.ι ≫ f) (hv : v ≫ i = V.ι ≫ f) :
    ∃! g : X ⟶ Z, g ≫ i = f ∧ U.ι ≫ g = u ∧ V.ι ≫ g = v := by
  have huv : X.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ u =
      X.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ v := by
    apply (cancel_mono i).mp
    simp only [Category.assoc,hu,hv,Scheme.homOfLE_ι_assoc]
  obtain ⟨g,hg,hgunique⟩ := existsUnique_scheme_morphism_of_two_open_cover U V hcover u v huv
  have hbase : X.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ (U.ι ≫ f) =
      X.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ (V.ι ≫ f) := by
    simp only [Scheme.homOfLE_ι_assoc]
  obtain ⟨w,hw,hwunique⟩ := existsUnique_scheme_morphism_of_two_open_cover
    U V hcover (U.ι ≫ f) (V.ι ≫ f) hbase
  have hgi : g ≫ i = f := by
    apply (hwunique (g ≫ i) ?_).trans (hwunique f ⟨rfl,rfl⟩).symm
    constructor
    · rw [← Category.assoc,hg.1,hu]
    · rw [← Category.assoc,hg.2,hv]
  refine ⟨g,⟨hgi,hg.1,hg.2⟩,?_⟩
  intro g' hg'
  exact (cancel_mono i).mp (hg'.1.trans hgi.symm)

/-- In particular the original morphism has a unique global factorization,
not merely a unique lift among those already satisfying chart readbacks. -/
theorem existsUnique_closedImmersion_factorization
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (i : Z ⟶ Y) [IsClosedImmersion i]
    (U V : X.Opens) (hcover : U ⊔ V = ⊤)
    (u : U.toScheme ⟶ Z) (v : V.toScheme ⟶ Z)
    (hu : u ≫ i = U.ι ≫ f) (hv : v ≫ i = V.ι ≫ f) :
    ∃! g : X ⟶ Z, g ≫ i = f := by
  obtain ⟨g,hg,_⟩ := existsUnique_closedImmersion_factorization_of_two_open_cover
    f i U V hcover u v hu hv
  refine ⟨g,hg.1,?_⟩
  intro g' hg'
  exact (cancel_mono i).mp (hg'.trans hg.1.symm)

end VasiuICM
#print axioms VasiuICM.existsUnique_closedImmersion_factorization_of_two_open_cover
#print axioms VasiuICM.existsUnique_closedImmersion_factorization
