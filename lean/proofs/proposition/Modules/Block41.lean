import Block40
import Panels
namespace Micic
theorem ok41r1 : panelOK 337 336 336 240 152728 24576 0 [] = true := by decide +kernel
theorem cover41r1 (k : ℕ) (p : 950272 < k) (q : k ≤ 1048576) (r : k%4 = 1)  : covered k 896 := by
  let t := (k-339361)/4
  have eq : k = 4*t + 337^2 + 336^2 + 336^2 := by
    change k = 4*t + 113569 + 112896 + 112896
    unfold t
    omega
  refine panelSound (n:=240) (u:=336) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok41r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok41r2 : panelOK 337 337 336 240 152560 24576 0 [] = true := by decide +kernel
theorem cover41r2 (k : ℕ) (p : 950272 < k) (q : k ≤ 1048576) (r : k%4 = 2)  : covered k 896 := by
  let t := (k-340034)/4
  have eq : k = 4*t + 337^2 + 337^2 + 336^2 := by
    change k = 4*t + 113569 + 113569 + 112896
    unfold t
    omega
  refine panelSound (n:=240) (u:=336) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok41r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok41r3 : panelOK 337 337 337 240 152392 24576 (oddMask 23) [] = true := by decide +kernel
theorem cover41r3 (k : ℕ) (p : 950272 < k) (q : k ≤ 1048576) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 896 := by
  let t := (k-340707)/4
  have eq : k = 4*t + 337^2 + 337^2 + 337^2 := by
    change k = 4*t + 113569 + 113569 + 113569
    unfold t
    omega
  refine panelSound (n:=240) (u:=336) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok41r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win950272 : region 950272 1048576 := by
  intro k p q h s
  refine ⟨(950272,896),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover41r1 k p q r
  · exact cover41r2 k p q r
  · exact cover41r3 k p q r s
theorem block41 : region 445 1048576 := concat block40 win950272
end Micic
