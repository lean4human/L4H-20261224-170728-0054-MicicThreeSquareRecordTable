import Block43
import Panels
namespace Micic
theorem ok44r1 : panelOK 553 552 552 318 303676 73728 0 [] = true := by decide +kernel
theorem cover44r1 (k : ℕ) (p : 2129920 < k) (q : k ≤ 2424832) (r : k%4 = 1)  : covered k 1152 := by
  let t := (k-915217)/4
  have eq : k = 4*t + 553^2 + 552^2 + 552^2 := by
    change k = 4*t + 305809 + 304704 + 304704
    unfold t
    omega
  refine panelSound (n:=318) (u:=552) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok44r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok44r2 : panelOK 553 553 552 318 303400 73728 0 [] = true := by decide +kernel
theorem cover44r2 (k : ℕ) (p : 2129920 < k) (q : k ≤ 2424832) (r : k%4 = 2)  : covered k 1152 := by
  let t := (k-916322)/4
  have eq : k = 4*t + 553^2 + 553^2 + 552^2 := by
    change k = 4*t + 305809 + 305809 + 304704
    unfold t
    omega
  refine panelSound (n:=318) (u:=552) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok44r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok44r3 : panelOK 553 553 553 318 303124 73728 (oddMask 23) [] = true := by decide +kernel
theorem cover44r3 (k : ℕ) (p : 2129920 < k) (q : k ≤ 2424832) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 1152 := by
  let t := (k-917427)/4
  have eq : k = 4*t + 553^2 + 553^2 + 553^2 := by
    change k = 4*t + 305809 + 305809 + 305809
    unfold t
    omega
  refine panelSound (n:=318) (u:=552) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok44r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win2129920 : region 2129920 2424832 := by
  intro k p q h s
  refine ⟨(2129920,1152),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover44r1 k p q r
  · exact cover44r2 k p q r
  · exact cover44r3 k p q r s
theorem block44 : region 445 2424832 := concat block43 win2129920
end Micic
