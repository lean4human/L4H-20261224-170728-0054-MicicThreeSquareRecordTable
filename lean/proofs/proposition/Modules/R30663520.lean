import Patches
namespace Micic.Center
theorem ok30663520p0 : doneAt 30663520 4352 5 750000 := by
  have h : cert 30663520 304 576 4352 9396 214 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok30663520p1 : doneAt 30663521 4352 8 750000 := by
  have h : cert 30663521 304 576 4352 9397 213 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win30663520 : region 30663520 32163520 :=
  patched (base:=29163520) (k:=30663520) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok30663520p0 ok30663520p1
end Micic.Center
