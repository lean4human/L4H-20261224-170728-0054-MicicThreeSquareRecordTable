import Patches
namespace Micic.Center
theorem ok485771776p0 : doneAt 485771776 17408 5 3192576 := by
  have h : cert 485771776 480 860 17408 38060 183 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok485771776p1 : doneAt 485771777 17408 8 3192576 := by
  have h : cert 485771777 480 860 17408 38061 182 8 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win485771776 : region 485771776 492156928 :=
  patched (base:=466616320) (k:=485771776) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok485771776p0 ok485771776p1
end Micic.Center
