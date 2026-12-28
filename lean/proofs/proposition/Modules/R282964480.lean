import Patches
namespace Micic.Center
theorem ok282964480p0 : doneAt 282964480 16384 5 2421504 := by
  have h : cert 282964480 480 860 16384 28986 200 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok282964480p1 : doneAt 282964481 16384 8 2421504 := by
  have h : cert 282964481 480 860 16384 28985 200 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win282964480 : region 282964480 287807488 :=
  patched (base:=268435456) (k:=282964480) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok282964480p0 ok282964480p1
end Micic.Center
