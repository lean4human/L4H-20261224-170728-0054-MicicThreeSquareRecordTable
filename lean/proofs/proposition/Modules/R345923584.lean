import Patches
namespace Micic.Center
theorem ok345923584p0 : doneAt 345923584 16384 5 2421504 := by
  have h : cert 345923584 480 860 16384 32078 181 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok345923584p1 : doneAt 345923585 16384 8 2421504 := by
  have h : cert 345923585 480 860 16384 32079 181 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win345923584 : region 345923584 350766592 :=
  patched (base:=268435456) (k:=345923584) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok345923584p0 ok345923584p1
end Micic.Center
