import Patches
namespace Micic.Center
theorem ok447626752p0 : doneAt 447626752 16384 5 2421504 := by
  have h : cert 447626752 480 860 16384 36526 159 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok447626752p1 : doneAt 447626753 16384 8 2421504 := by
  have h : cert 447626753 480 860 16384 36525 160 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win447626752 : region 447626752 452469760 :=
  patched (base:=268435456) (k:=447626752) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok447626752p0 ok447626752p1
end Micic.Center
