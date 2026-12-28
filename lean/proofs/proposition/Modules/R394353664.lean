import Patches
namespace Micic.Center
theorem ok394353664p0 : doneAt 394353664 16384 5 2421504 := by
  have h : cert 394353664 480 860 16384 34268 170 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok394353664p1 : doneAt 394353665 16384 8 2421504 := by
  have h : cert 394353665 480 860 16384 34269 169 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win394353664 : region 394353664 399196672 :=
  patched (base:=268435456) (k:=394353664) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok394353664p0 ok394353664p1
end Micic.Center
