import Block49
import Panels
namespace Micic
theorem ok50r1 : panelOK 1449 1448 1448 577 851580 1376256 0 [] = true := by decide +kernel
theorem cover50r1 (k : ℕ) (p : 9699328 < k) (q : k ≤ 15204352) (r : k%4 = 1)  : covered k 3072 := by
  let t := (k-6293009)/4
  have eq : k = 4*t + 1449^2 + 1448^2 + 1448^2 := by
    change k = 4*t + 2099601 + 2096704 + 2096704
    unfold t
    omega
  refine panelSound (n:=577) (u:=1448) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok50r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok50r2 : panelOK 1449 1449 1448 577 850856 1376256 0 [] = true := by decide +kernel
theorem cover50r2 (k : ℕ) (p : 9699328 < k) (q : k ≤ 15204352) (r : k%4 = 2)  : covered k 3072 := by
  let t := (k-6295906)/4
  have eq : k = 4*t + 1449^2 + 1449^2 + 1448^2 := by
    change k = 4*t + 2099601 + 2099601 + 2096704
    unfold t
    omega
  refine panelSound (n:=577) (u:=1448) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok50r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok50r3 : panelOK 1449 1449 1449 577 850132 1376256 (oddMask 23) [] = true := by decide +kernel
theorem cover50r3 (k : ℕ) (p : 9699328 < k) (q : k ≤ 15204352) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 3072 := by
  let t := (k-6298803)/4
  have eq : k = 4*t + 1449^2 + 1449^2 + 1449^2 := by
    change k = 4*t + 2099601 + 2099601 + 2099601
    unfold t
    omega
  refine panelSound (n:=577) (u:=1448) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok50r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win9699328 : region 9699328 15204352 := by
  intro k p q h s
  refine ⟨(9699328,3072),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover50r1 k p q r
  · exact cover50r2 k p q r
  · exact cover50r3 k p q r s
theorem block50 : region 445 15204352 := concat block49 win9699328
end Micic
