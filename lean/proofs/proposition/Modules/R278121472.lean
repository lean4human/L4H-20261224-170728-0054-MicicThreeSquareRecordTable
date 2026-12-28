import Patches
namespace Micic.Center
theorem ok278121472p0 : doneAt 278121472 16384 5 2421504 := by
  have h : cert 278121472 480 860 16384 28734 201 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok278121472p1 : doneAt 278121473 16384 8 2421504 := by
  have h : cert 278121473 480 860 16384 28735 201 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win278121472 : region 278121472 282964480 :=
  patched (base:=268435456) (k:=278121472) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok278121472p0 ok278121472p1
end Micic.Center
