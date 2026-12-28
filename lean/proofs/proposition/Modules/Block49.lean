import Block48
import Panels
namespace Micic
theorem ok49r1 : panelOK 1333 1332 1332 408 798586 294912 0 [] = true := by decide +kernel
theorem cover49r1 (k : ℕ) (p : 8519680 < k) (q : k ≤ 9699328) (r : k%4 = 1)  : covered k 2304 := by
  let t := (k-5325337)/4
  have eq : k = 4*t + 1333^2 + 1332^2 + 1332^2 := by
    change k = 4*t + 1776889 + 1774224 + 1774224
    unfold t
    omega
  refine panelSound (n:=408) (u:=1332) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok49r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok49r2 : panelOK 1333 1333 1332 408 797920 294912 0 [] = true := by decide +kernel
theorem cover49r2 (k : ℕ) (p : 8519680 < k) (q : k ≤ 9699328) (r : k%4 = 2)  : covered k 2304 := by
  let t := (k-5328002)/4
  have eq : k = 4*t + 1333^2 + 1333^2 + 1332^2 := by
    change k = 4*t + 1776889 + 1776889 + 1774224
    unfold t
    omega
  refine panelSound (n:=408) (u:=1332) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok49r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok49r3 : panelOK 1333 1333 1333 408 797254 294912 (oddMask 23) [] = true := by decide +kernel
theorem cover49r3 (k : ℕ) (p : 8519680 < k) (q : k ≤ 9699328) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 2304 := by
  let t := (k-5330667)/4
  have eq : k = 4*t + 1333^2 + 1333^2 + 1333^2 := by
    change k = 4*t + 1776889 + 1776889 + 1776889
    unfold t
    omega
  refine panelSound (n:=408) (u:=1332) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok49r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win8519680 : region 8519680 9699328 := by
  intro k p q h s
  refine ⟨(8519680,2304),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover49r1 k p q r
  · exact cover49r2 k p q r
  · exact cover49r3 k p q r s
theorem block49 : region 445 9699328 := concat block48 win8519680
end Micic
