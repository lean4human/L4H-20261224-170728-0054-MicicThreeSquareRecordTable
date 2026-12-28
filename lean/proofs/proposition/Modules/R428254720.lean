import Patches
namespace Micic.Center
theorem ok428254720p0 : doneAt 428254720 16384 5 2421504 := by
  have h : cert 428254720 480 860 16384 35722 162 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok428254720p1 : doneAt 428254721 16384 8 2421504 := by
  have h : cert 428254721 480 860 16384 35721 163 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win428254720 : region 428254720 433097728 :=
  patched (base:=268435456) (k:=428254720) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok428254720p0 ok428254720p1
end Micic.Center
