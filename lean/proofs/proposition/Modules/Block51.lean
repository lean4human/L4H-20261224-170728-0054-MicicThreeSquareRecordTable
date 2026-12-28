import Block50
import Panels
namespace Micic
theorem ok51r1 : panelOK 1901 1900 1900 407 1092638 393216 0 [] = true := by decide +kernel
theorem cover51r1 (k : ℕ) (p : 15204352 < k) (q : k ≤ 16777216) (r : k%4 = 1)  : covered k 3584 := by
  let t := (k-10833801)/4
  have eq : k = 4*t + 1901^2 + 1900^2 + 1900^2 := by
    change k = 4*t + 3613801 + 3610000 + 3610000
    unfold t
    omega
  refine panelSound (n:=407) (u:=1900) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok51r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok51r2 : panelOK 1901 1901 1900 407 1091688 393216 0 [] = true := by decide +kernel
theorem cover51r2 (k : ℕ) (p : 15204352 < k) (q : k ≤ 16777216) (r : k%4 = 2)  : covered k 3584 := by
  let t := (k-10837602)/4
  have eq : k = 4*t + 1901^2 + 1901^2 + 1900^2 := by
    change k = 4*t + 3613801 + 3613801 + 3610000
    unfold t
    omega
  refine panelSound (n:=407) (u:=1900) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok51r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok51r3 : panelOK 1901 1901 1901 407 1090738 393216 (oddMask 23) [1093636, 1119556, 1379596, 1426656, 1441960] = true := by decide +kernel
theorem cover51r3 (k : ℕ) (p : 15204352 < k) (q : k ≤ 16777216) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 3584 := by
  let t := (k-10841403)/4
  have eq : k = 4*t + 1901^2 + 1901^2 + 1901^2 := by
    change k = 4*t + 3613801 + 3613801 + 3613801
    unfold t
    omega
  have valid : ∀ j ∈ ([1093636, 1119556, 1379596, 1426656, 1441960] : List ℕ), covered (4*j + 1901^2 + 1901^2 + 1901^2) 3584 := by
    refine List.forall_mem_cons.mpr ⟨⟨2505,2481,1669,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨2525,2349,1851,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨2575,2541,1809,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨2549,2549,1885,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨2655,2547,1753,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=407) (u:=1900) (l:=[1093636, 1119556, 1379596, 1426656, 1441960]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok51r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win15204352 : region 15204352 16777216 := by
  intro k p q h s
  refine ⟨(15204352,3584),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover51r1 k p q r
  · exact cover51r2 k p q r
  · exact cover51r3 k p q r s
theorem block51 : region 445 16777216 := concat block50 win15204352
end Micic
