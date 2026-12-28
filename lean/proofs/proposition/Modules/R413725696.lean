import Patches
namespace Micic.Center
theorem ok413725696p0 : doneAt 413725696 16384 5 2421504 := by
  have h : cert 413725696 480 860 16384 35106 165 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok413725696p1 : doneAt 413725697 16384 8 2421504 := by
  have h : cert 413725697 480 860 16384 35107 165 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win413725696 : region 413725696 418568704 :=
  patched (base:=268435456) (k:=413725696) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok413725696p0 ok413725696p1
end Micic.Center
