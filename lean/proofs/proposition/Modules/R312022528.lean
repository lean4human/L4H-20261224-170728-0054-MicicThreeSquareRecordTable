import Patches
namespace Micic.Center
theorem ok312022528p0 : doneAt 312022528 16384 5 2421504 := by
  have h : cert 312022528 480 860 16384 30452 190 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok312022528p1 : doneAt 312022529 16384 8 2421504 := by
  have h : cert 312022529 480 860 16384 30453 190 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win312022528 : region 312022528 316865536 :=
  patched (base:=268435456) (k:=312022528) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok312022528p0 ok312022528p1
end Micic.Center
