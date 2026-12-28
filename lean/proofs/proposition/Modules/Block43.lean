import Block42
import Panels
namespace Micic
theorem ok43r1 : panelOK 505 504 504 305 264916 76800 0 [] = true := by decide +kernel
theorem cover43r1 (k : ℕ) (p : 1822720 < k) (q : k ≤ 2129920) (r : k%4 = 1)  : covered k 1088 := by
  let t := (k-763057)/4
  have eq : k = 4*t + 505^2 + 504^2 + 504^2 := by
    change k = 4*t + 255025 + 254016 + 254016
    unfold t
    omega
  refine panelSound (n:=305) (u:=504) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok43r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok43r2 : panelOK 505 505 504 305 264664 76800 0 [] = true := by decide +kernel
theorem cover43r2 (k : ℕ) (p : 1822720 < k) (q : k ≤ 2129920) (r : k%4 = 2)  : covered k 1088 := by
  let t := (k-764066)/4
  have eq : k = 4*t + 505^2 + 505^2 + 504^2 := by
    change k = 4*t + 255025 + 255025 + 254016
    unfold t
    omega
  refine panelSound (n:=305) (u:=504) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok43r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok43r3 : panelOK 505 505 505 305 264412 76800 (oddMask 23) [] = true := by decide +kernel
theorem cover43r3 (k : ℕ) (p : 1822720 < k) (q : k ≤ 2129920) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 1088 := by
  let t := (k-765075)/4
  have eq : k = 4*t + 505^2 + 505^2 + 505^2 := by
    change k = 4*t + 255025 + 255025 + 255025
    unfold t
    omega
  refine panelSound (n:=305) (u:=504) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok43r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win1822720 : region 1822720 2129920 := by
  intro k p q h s
  refine ⟨(1822720,1088),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover43r1 k p q r
  · exact cover43r2 k p q r
  · exact cover43r3 k p q r s
theorem block43 : region 445 2129920 := concat block42 win1822720
end Micic
