import Mathlib.AlgebraicGeometry.Gluing

/-! Native gluing of two charts along supplied actual open embeddings.
This receiver does not assert that any candidate quotient overlap has those
embeddings; that geometric identification remains a separate input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u
variable {Q01 : Scheme.{u}} {Q : Fin 2 → Scheme.{u}}
variable (e : ∀ b, Q01 ⟶ Q b) [∀ b, IsOpenImmersion (e b)]

abbrev twoOpenChartDiagram : WidePushoutShape (Fin 2) ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan Q01 Q e

instance twoOpenChartDiagram_map_isOpenImmersion
    {i j : WidePushoutShape (Fin 2)} (f : i ⟶ j) :
    IsOpenImmersion ((twoOpenChartDiagram e).map f) := by
  cases f with
  | id i => change IsOpenImmersion (𝟙 _); infer_instance
  | init b => change IsOpenImmersion (e b); infer_instance

abbrev twoOpenChartGlue : Scheme.{u} := colimit (twoOpenChartDiagram e)

abbrev twoOpenChartInclusion (b : Fin 2) : Q b ⟶ twoOpenChartGlue e :=
  WidePushout.ι e b

instance twoOpenChartInclusion_isOpenImmersion (b : Fin 2) :
    IsOpenImmersion (twoOpenChartInclusion e b) := by
  change IsOpenImmersion (colimit.ι (twoOpenChartDiagram e) (some b))
  infer_instance

@[reassoc]
theorem twoOpenChartInclusion_overlap :
    e 0 ≫ twoOpenChartInclusion e 0 = e 1 ≫ twoOpenChartInclusion e 1 := by
  exact (WidePushout.arrow_ι e 0).trans (WidePushout.arrow_ι e 1).symm

 theorem twoOpenChartInclusion_jointly_surjective (x : twoOpenChartGlue e) :
    ∃ (b : Fin 2) (y : Q b), twoOpenChartInclusion e b y = x := by
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (twoOpenChartDiagram e) x
  cases i with
  | some b => exact ⟨b, y, hy⟩
  | none =>
    refine ⟨0, e 0 y, ?_⟩
    change (e 0 ≫ WidePushout.ι e 0) y = x
    rw [WidePushout.arrow_ι]
    exact hy

variable {S : Scheme.{u}} (p01 : Q01 ⟶ S) (p : ∀ b, Q b ⟶ S)
variable (hp : ∀ b, e b ≫ p b = p01)

abbrev twoOpenChartGroundMap : twoOpenChartGlue e ⟶ S :=
  WidePushout.desc p01 p hp

@[reassoc]
theorem twoOpenChartInclusion_ground (b : Fin 2) :
    twoOpenChartInclusion e b ≫ twoOpenChartGroundMap e p01 p hp = p b :=
  WidePushout.ι_desc e p01 p hp b

 theorem twoOpenChartGroundMap_unique (f : twoOpenChartGlue e ⟶ S)
    (hf : ∀ b, twoOpenChartInclusion e b ≫ f = p b) :
    f = twoOpenChartGroundMap e p01 p hp := by
  change f = WidePushout.desc p01 p hp
  apply WidePushout.eq_desc_of_comp_eq e p01 p hp f hf
  rw [← WidePushout.arrow_ι e 0, Category.assoc, hf 0]
  exact hp 0

end VasiuICM
#print axioms VasiuICM.twoOpenChartInclusion_jointly_surjective
#print axioms VasiuICM.twoOpenChartGroundMap_unique
