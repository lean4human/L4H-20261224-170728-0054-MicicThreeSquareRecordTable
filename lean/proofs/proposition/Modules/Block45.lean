import Block44
import Panels
namespace Micic
theorem ok45r1 : panelOK 549 548 548 464 380706 344064 0 [] = true := by decide +kernel
theorem cover45r1 (k : ℕ) (p : 2424832 < k) (q : k ≤ 3801088) (r : k%4 = 1)  : covered k 1536 := by
  let t := (k-902009)/4
  have eq : k = 4*t + 549^2 + 548^2 + 548^2 := by
    change k = 4*t + 301401 + 300304 + 300304
    unfold t
    omega
  refine panelSound (n:=464) (u:=548) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok45r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok45r2 : panelOK 549 549 548 464 380432 344064 0 [] = true := by decide +kernel
theorem cover45r2 (k : ℕ) (p : 2424832 < k) (q : k ≤ 3801088) (r : k%4 = 2)  : covered k 1536 := by
  let t := (k-903106)/4
  have eq : k = 4*t + 549^2 + 549^2 + 548^2 := by
    change k = 4*t + 301401 + 301401 + 300304
    unfold t
    omega
  refine panelSound (n:=464) (u:=548) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok45r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok45r3 : panelOK 549 549 549 464 380158 344064 (oddMask 23) [] = true := by decide +kernel
theorem cover45r3 (k : ℕ) (p : 2424832 < k) (q : k ≤ 3801088) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 1536 := by
  let t := (k-904203)/4
  have eq : k = 4*t + 549^2 + 549^2 + 549^2 := by
    change k = 4*t + 301401 + 301401 + 301401
    unfold t
    omega
  refine panelSound (n:=464) (u:=548) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok45r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win2424832 : region 2424832 3801088 := by
  intro k p q h s
  refine ⟨(2424832,1536),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover45r1 k p q r
  · exact cover45r2 k p q r
  · exact cover45r3 k p q r s
theorem block45 : region 445 3801088 := concat block44 win2424832
end Micic
