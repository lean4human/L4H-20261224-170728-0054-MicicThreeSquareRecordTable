import Patches
namespace Micic.Center
theorem ok316865536p0 : doneAt 316865536 16384 5 2421504 := by
  have h : cert 316865536 480 860 16384 30690 189 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok316865536p1 : doneAt 316865537 16384 8 2421504 := by
  have h : cert 316865537 480 860 16384 30691 188 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win316865536 : region 316865536 321708544 :=
  patched (base:=268435456) (k:=316865536) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok316865536p0 ok316865536p1
end Micic.Center
