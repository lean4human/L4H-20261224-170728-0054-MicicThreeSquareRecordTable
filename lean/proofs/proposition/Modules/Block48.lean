import Block47
import Panels
namespace Micic
theorem ok48r1 : panelOK 1209 1208 1208 414 727668 307200 0 [] = true := by decide +kernel
theorem cover48r1 (k : ℕ) (p : 7290880 < k) (q : k ≤ 8519680) (r : k%4 = 1)  : covered k 2176 := by
  let t := (k-4380209)/4
  have eq : k = 4*t + 1209^2 + 1208^2 + 1208^2 := by
    change k = 4*t + 1461681 + 1459264 + 1459264
    unfold t
    omega
  refine panelSound (n:=414) (u:=1208) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok48r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok48r2 : panelOK 1209 1209 1208 414 727064 307200 0 [] = true := by decide +kernel
theorem cover48r2 (k : ℕ) (p : 7290880 < k) (q : k ≤ 8519680) (r : k%4 = 2)  : covered k 2176 := by
  let t := (k-4382626)/4
  have eq : k = 4*t + 1209^2 + 1209^2 + 1208^2 := by
    change k = 4*t + 1461681 + 1461681 + 1459264
    unfold t
    omega
  refine panelSound (n:=414) (u:=1208) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok48r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok48r3 : panelOK 1209 1209 1209 414 726460 307200 (oddMask 23) [] = true := by decide +kernel
theorem cover48r3 (k : ℕ) (p : 7290880 < k) (q : k ≤ 8519680) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 2176 := by
  let t := (k-4385043)/4
  have eq : k = 4*t + 1209^2 + 1209^2 + 1209^2 := by
    change k = 4*t + 1461681 + 1461681 + 1461681
    unfold t
    omega
  refine panelSound (n:=414) (u:=1208) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok48r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win7290880 : region 7290880 8519680 := by
  intro k p q h s
  refine ⟨(7290880,2176),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover48r1 k p q r
  · exact cover48r2 k p q r
  · exact cover48r3 k p q r s
theorem block48 : region 445 8519680 := concat block47 win7290880
end Micic
