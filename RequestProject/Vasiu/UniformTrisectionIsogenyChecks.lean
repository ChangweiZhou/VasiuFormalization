import RequestProject.Vasiu.UniformTrisectionData

/-!
# Uniform trisection: the isogeny image `φ(P') = Q'`

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  Kernel-checked identities in the tower of
`UniformTrisectionData`; one module per check group keeps kernel memory bounded.
-/

namespace VasiuICM
namespace UniformTrisection

open PolyNormalForm

noncomputable section

local infixl:65 " +' " => o5.add
local infixl:70 " *' " => o5.mul

/-- `x(Q') = 3(U² + UT + T² + α(T - U))`. -/
def Xq : E5 := [[[[[],[]],[[0,-3],[]],[[3],[]]],[[[0,3],[]],[[3],[]]],[[[3],[]]]],[[],[],[]],[[],[],[]]]
/-- `y(Q') = 4α³ - 4 + 9α²U - 9αU² + 9αUT + 9U³ + 9U²T + 9UT²`. -/
def Yq : E5 := [[[[[-4,0,0,4],[]],[[0,0,9],[]],[[0,-9],[]],[[9],[]]],[[[],[]],[[0,9],[]],[[9],[]]],[[[],[]],[[9],[]]]],[[],[],[]],[[],[],[]]]

/-- `x(φ(P')) = x(Q')`: `X'³ + A₁A₃X' + A₃² = X'² x(Q')`. -/
theorem check_phiX : o5.isZero (sub5 (Xp *' Xp *' Xp +' A1 *' A3 *' Xp +' A3 *' A3)
    (Xp *' Xp *' Xq)) = true := by
  decide +kernel

/-- `y(φ(P')) = y(Q')`. -/
theorem check_phiY : o5.isZero (sub5 (Yp *' Xp *' Xp *' Xp +'
    k5 [0, 0, 9, 0, 0, -9] *' Xp *' Xp +'
    (k5 [0, 3, 0, 0, -3] *' Yp +' k5 [0, -6, 0, 0, 12, 0, 0, -6]) *' Xp +'
    (k5 [-2, 0, 0, 4, 0, 0, -2] *' Yp +' k5 [1, 0, 0, -3, 0, 0, 3, 0, 0, -1]))
    (Xp *' Xp *' Xp *' Yq)) = true := by
  decide +kernel

end

end UniformTrisection
end VasiuICM
