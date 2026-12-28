import Patches
namespace Micic.Center
theorem ok545259520p0 : doneAt 545259520 18432 5 3451136 := by
  have h : cert 545259520 480 860 18432 40336 182 5 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok545259520p1 : doneAt 545259521 18432 8 3451136 := by
  have h : cert 545259521 480 860 18432 40337 182 8 3451136 [1118353, 2450773] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14709,13375,12339,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14751,13345,12429,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win545259520 : region 545259520 552161792 :=
  patched (base:=545259520) (k:=545259520) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok545259520p0 ok545259520p1
end Micic.Center
