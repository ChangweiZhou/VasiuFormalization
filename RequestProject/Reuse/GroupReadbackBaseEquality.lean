import RequestProject.Reuse.GroupReadbackChain
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection.Readback
 def rebase {S T : Scheme} {A : CommGroupSchemeOver S} {B : CommGroupSchemeOver T}
    {b c : S ⟶ T} {q : A.carrier ⟶ B.carrier}
    (r : Readback A B b q) (h : b = c) : Readback A B c q := h ▸ r
end VasiuICM.TwoPatchGroupReflection.Readback
