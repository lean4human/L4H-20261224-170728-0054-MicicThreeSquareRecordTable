import Patches
namespace Micic.Center
theorem ok29163520p0 : doneAt 29163520 4352 5 750000 := by
  have h : cert 29163520 304 576 4352 9154 219 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok29163520p1 : doneAt 29163521 4352 8 750000 := by
  have h : cert 29163521 304 576 4352 9155 219 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win29163520 : region 29163520 30663520 :=
  patched (base:=29163520) (k:=29163520) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok29163520p0 ok29163520p1
end Micic.Center
