import Block45
import Panels
namespace Micic
theorem ok46r1 : panelOK 773 772 772 380 502898 98304 0 [] = true := by decide +kernel
theorem cover46r1 (k : ℕ) (p : 3801088 < k) (q : k ≤ 4194304) (r : k%4 = 1)  : covered k 1792 := by
  let t := (k-1789497)/4
  have eq : k = 4*t + 773^2 + 772^2 + 772^2 := by
    change k = 4*t + 597529 + 595984 + 595984
    unfold t
    omega
  refine panelSound (n:=380) (u:=772) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok46r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok46r2 : panelOK 773 773 772 380 502512 98304 0 [] = true := by decide +kernel
theorem cover46r2 (k : ℕ) (p : 3801088 < k) (q : k ≤ 4194304) (r : k%4 = 2)  : covered k 1792 := by
  let t := (k-1791042)/4
  have eq : k = 4*t + 773^2 + 773^2 + 772^2 := by
    change k = 4*t + 597529 + 597529 + 595984
    unfold t
    omega
  refine panelSound (n:=380) (u:=772) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok46r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok46r3 : panelOK 773 773 773 380 502126 98304 (oddMask 23) [] = true := by decide +kernel
theorem cover46r3 (k : ℕ) (p : 3801088 < k) (q : k ≤ 4194304) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 1792 := by
  let t := (k-1792587)/4
  have eq : k = 4*t + 773^2 + 773^2 + 773^2 := by
    change k = 4*t + 597529 + 597529 + 597529
    unfold t
    omega
  refine panelSound (n:=380) (u:=772) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok46r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win3801088 : region 3801088 4194304 := by
  intro k p q h s
  refine ⟨(3801088,1792),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover46r1 k p q r
  · exact cover46r2 k p q r
  · exact cover46r3 k p q r s
theorem block46 : region 445 4194304 := concat block45 win3801088
end Micic
