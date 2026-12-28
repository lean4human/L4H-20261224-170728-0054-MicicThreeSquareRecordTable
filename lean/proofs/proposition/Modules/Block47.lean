import Block46
import Panels
namespace Micic
theorem ok47r1 : panelOK 833 832 832 538 528992 774144 0 [] = true := by decide +kernel
theorem cover47r1 (k : ℕ) (p : 4194304 < k) (q : k ≤ 7290880) (r : k%4 = 1)  : covered k 2048 := by
  let t := (k-2078337)/4
  have eq : k = 4*t + 833^2 + 832^2 + 832^2 := by
    change k = 4*t + 693889 + 692224 + 692224
    unfold t
    omega
  refine panelSound (n:=538) (u:=832) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok47r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok47r2 : panelOK 833 833 832 538 528576 774144 0 [] = true := by decide +kernel
theorem cover47r2 (k : ℕ) (p : 4194304 < k) (q : k ≤ 7290880) (r : k%4 = 2)  : covered k 2048 := by
  let t := (k-2080002)/4
  have eq : k = 4*t + 833^2 + 833^2 + 832^2 := by
    change k = 4*t + 693889 + 693889 + 692224
    unfold t
    omega
  refine panelSound (n:=538) (u:=832) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok47r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok47r3 : panelOK 833 833 833 538 528160 774144 (oddMask 23) [] = true := by decide +kernel
theorem cover47r3 (k : ℕ) (p : 4194304 < k) (q : k ≤ 7290880) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 2048 := by
  let t := (k-2081667)/4
  have eq : k = 4*t + 833^2 + 833^2 + 833^2 := by
    change k = 4*t + 693889 + 693889 + 693889
    unfold t
    omega
  refine panelSound (n:=538) (u:=832) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok47r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win4194304 : region 4194304 7290880 := by
  intro k p q h s
  refine ⟨(4194304,2048),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover47r1 k p q r
  · exact cover47r2 k p q r
  · exact cover47r3 k p q r s
theorem block47 : region 445 7290880 := concat block46 win4194304
end Micic
