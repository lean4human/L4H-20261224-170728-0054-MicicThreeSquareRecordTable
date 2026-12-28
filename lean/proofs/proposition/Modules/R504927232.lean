import Patches
namespace Micic.Center
theorem ok504927232p0 : doneAt 504927232 17408 5 3192576 := by
  have h : cert 504927232 480 860 17408 38808 179 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok504927232p1 : doneAt 504927233 17408 8 3192576 := by
  have h : cert 504927233 480 860 17408 38807 180 8 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win504927232 : region 504927232 511312384 :=
  patched (base:=466616320) (k:=504927232) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok504927232p0 ok504927232p1
end Micic.Center
