import Patches
namespace Micic.Center
theorem ok287807488p0 : doneAt 287807488 16384 5 2421504 := by
  have h : cert 287807488 480 860 16384 29236 198 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok287807488p1 : doneAt 287807489 16384 8 2421504 := by
  have h : cert 287807489 480 860 16384 29235 198 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win287807488 : region 287807488 292650496 :=
  patched (base:=268435456) (k:=287807488) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok287807488p0 ok287807488p1
end Micic.Center
