import Patches
namespace Micic.Center
theorem ok473001472p0 : doneAt 473001472 17408 5 3192576 := by
  have h : cert 473001472 480 860 17408 37554 185 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok473001472p1 : doneAt 473001473 17408 8 3192576 := by
  have h : cert 473001473 480 860 17408 37553 186 8 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win473001472 : region 473001472 479386624 :=
  patched (base:=466616320) (k:=473001472) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok473001472p0 ok473001472p1
end Micic.Center
