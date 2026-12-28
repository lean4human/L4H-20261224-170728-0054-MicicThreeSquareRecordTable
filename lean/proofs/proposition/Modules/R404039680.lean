import Patches
namespace Micic.Center
theorem ok404039680p0 : doneAt 404039680 16384 5 2421504 := by
  have h : cert 404039680 480 860 16384 34690 167 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok404039680p1 : doneAt 404039681 16384 8 2421504 := by
  have h : cert 404039681 480 860 16384 34689 168 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win404039680 : region 404039680 408882688 :=
  patched (base:=268435456) (k:=404039680) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok404039680p0 ok404039680p1
end Micic.Center
