import Patches
namespace Micic.Center
theorem ok32163520p0 : doneAt 32163520 4352 5 750000 := by
  have h : cert 32163520 304 576 4352 9632 209 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok32163520p1 : doneAt 32163521 4352 8 750000 := by
  have h : cert 32163521 304 576 4352 9633 209 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win32163520 : region 32163520 33663520 :=
  patched (base:=29163520) (k:=32163520) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok32163520p0 ok32163520p1
end Micic.Center
