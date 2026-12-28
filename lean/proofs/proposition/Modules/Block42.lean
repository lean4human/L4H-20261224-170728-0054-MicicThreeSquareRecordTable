import Block41
import Panels
namespace Micic
theorem ok42r1 : panelOK 333 332 332 352 179310 193536 0 [] = true := by decide +kernel
theorem cover42r1 (k : ℕ) (p : 1048576 < k) (q : k ≤ 1822720) (r : k%4 = 1)  : covered k 1024 := by
  let t := (k-331337)/4
  have eq : k = 4*t + 333^2 + 332^2 + 332^2 := by
    change k = 4*t + 110889 + 110224 + 110224
    unfold t
    omega
  refine panelSound (n:=352) (u:=332) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok42r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok42r2 : panelOK 333 333 332 352 179144 193536 0 [] = true := by decide +kernel
theorem cover42r2 (k : ℕ) (p : 1048576 < k) (q : k ≤ 1822720) (r : k%4 = 2)  : covered k 1024 := by
  let t := (k-332002)/4
  have eq : k = 4*t + 333^2 + 333^2 + 332^2 := by
    change k = 4*t + 110889 + 110889 + 110224
    unfold t
    omega
  refine panelSound (n:=352) (u:=332) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok42r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok42r3 : panelOK 333 333 333 352 178978 193536 (oddMask 23) [] = true := by decide +kernel
theorem cover42r3 (k : ℕ) (p : 1048576 < k) (q : k ≤ 1822720) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 1024 := by
  let t := (k-332667)/4
  have eq : k = 4*t + 333^2 + 333^2 + 333^2 := by
    change k = 4*t + 110889 + 110889 + 110889
    unfold t
    omega
  refine panelSound (n:=352) (u:=332) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok42r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win1048576 : region 1048576 1822720 := by
  intro k p q h s
  refine ⟨(1048576,1024),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover42r1 k p q r
  · exact cover42r2 k p q r
  · exact cover42r3 k p q r s
theorem block42 : region 445 1822720 := concat block41 win1048576
end Micic
