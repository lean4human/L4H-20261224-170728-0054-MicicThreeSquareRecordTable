import Patches
namespace Micic.Center
theorem ok331394560p0 : doneAt 331394560 16384 5 2421504 := by
  have h : cert 331394560 480 860 16384 31392 185 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok331394560p1 : doneAt 331394561 16384 8 2421504 := by
  have h : cert 331394561 480 860 16384 31393 184 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win331394560 : region 331394560 336237568 :=
  patched (base:=268435456) (k:=331394560) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok331394560p0 ok331394560p1
end Micic.Center
