import RequestProject.Reuse.WittCoordinateQuotientFrameProjection

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

theorem wittCoordinateQuotientIdealElement_surjective (n : ℕ) :
    Function.Surjective (wittCoordinateQuotientIdealElement p k n) := by
  intro z
  have hs := Ideal.mem_span_singleton'.mp z.property
  obtain ⟨b,hb⟩ := hs
  have hq := Ideal.Quotient.mk_surjective b
  obtain ⟨a,ha⟩ := hq
  let za : Ideal.span {E} := ⟨a*E,
    (Ideal.span {E}).mul_mem_left a (Ideal.subset_span (Set.mem_singleton E))⟩
  refine ⟨za,?_⟩
  apply Subtype.ext
  have hc := wittCoordinateQuotientIdealElement_coe p k n za
  have hm := map_mul (Ideal.Quotient.mk (J^n)) a E
  have he := congrArg (fun b : S ⧸ J^n => b * Ideal.Quotient.mk (J^n) E) ha
  exact hc.trans (hm.trans (he.trans hb))
end VasiuICM
