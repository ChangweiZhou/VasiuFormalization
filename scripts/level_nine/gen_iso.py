L='/tmp/claude-0/-home-user-VasiuFormalization/2a31717b-0b33-53b8-b80c-bab32249cce9/scratchpad/l9'
lit=lambda f: open(L+'/'+f).read().strip()
hdr='''import RequestProject.Vasiu.UniformTrisectionData

/-!
# Uniform trisection: @TITLE@

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  Kernel-checked identities in the tower of
`UniformTrisectionData`; one module per check group keeps kernel memory bounded.
-/

namespace VasiuICM
namespace UniformTrisection

open PolyNormalForm

noncomputable section

local infixl:65 " +' " => o5.add
local infixl:70 " *' " => o5.mul

'''
foot='''
end

end UniformTrisection
end VasiuICM
'''
iso = hdr.replace('@TITLE@', "the isogeny image `φ(P') = Q'`") + '''/-- `x(Q') = 3(U² + UT + T² + α(T - U))`. -/
def Xq : E5 := @XQ@
/-- `y(Q') = 4α³ - 4 + 9α²U - 9αU² + 9αUT + 9U³ + 9U²T + 9UT²`. -/
def Yq : E5 := @YQ@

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
'''.replace('@XQ@', lit('Xq.lit')).replace('@YQ@', lit('Yq.lit')) + foot
open('RequestProject/Vasiu/UniformTrisectionIsogenyChecks.lean','w').write(iso)
sl = hdr.replace('@TITLE@', "the tangent slope at `P'`") + '''/-- The tangent-slope numerator at `P'` over the denominator `D(R)`. -/
def Mmu : E5 := @MMU@
/-- `D(R) = 2Y(R) + A₁X(R) + A₃`. -/
def DR : E5 := k5 [2] *' YR +' A1 *' XR +' A3

/-- `Mμ · D(P') = (3X'² - A₁Y') · D(R)`. -/
theorem check_slope : o5.isZero (sub5 (Mmu *' (k5 [2] *' Yp +' A1 *' Xp +' A3))
    ((k5 [3] *' Xp *' Xp +' k5 [-1] *' A1 *' Yp) *' DR)) = true := by
  decide +kernel
'''.replace('@MMU@', lit('Mmu.lit')) + foot
open('RequestProject/Vasiu/UniformTrisectionSlopeCheck.lean','w').write(sl)
