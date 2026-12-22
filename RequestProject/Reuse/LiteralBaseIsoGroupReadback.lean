import RequestProject.Reuse.LiteralBaseIsoRestriction
import RequestProject.Reuse.GroupReadbackChain
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open TwoPatchGroupReflection
variable {S T T' : Scheme} (G : CommGroupSchemeOver S)
  (u : T ⟶ S) (v : T' ⟶ S) (e : T ≅ T') (h : e.hom ≫ v = u)

def literalBaseIsoGroupReadback : Readback (G.baseChange u) (G.baseChange v) e.hom
    (literalBaseIsoRestriction G.hom u v e h).hom := by
  have hc : u ≫ 𝟙 S = e.hom ≫ v := by simpa using! h.symm
  have he : (Readback.id G).baseChangeMap u v e.hom hc =
      (literalBaseIsoRestriction G.hom u v e h).hom := by
    apply pullback.hom_ext <;>
      simp only [Readback.baseChangeMap, Readback.id, literalBaseIsoRestriction,
        asIso_hom, pullback.map, pullback.lift_fst, pullback.lift_snd]
  exact he ▸ (Readback.id G).baseChange u v e.hom hc

namespace TwoPatchGroupReflection.Readback
 def compId {S T : Scheme} {A B : CommGroupSchemeOver S} {C : CommGroupSchemeOver T}
    {q : A.carrier ⟶ B.carrier} {v : B.carrier ⟶ C.carrier} {c : S ⟶ T}
    (r : Readback A B (𝟙 S) q) (t : Readback B C c v) :
    Readback A C c (q ≫ v) := by
  simpa only [Category.id_comp] using! r.comp t
end TwoPatchGroupReflection.Readback
end VasiuICM
