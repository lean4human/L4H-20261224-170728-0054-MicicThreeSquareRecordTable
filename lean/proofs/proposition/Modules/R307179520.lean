import Patches
namespace Micic.Center
theorem ok307179520p0 : doneAt 307179520 16384 5 2421504 := by
  have h : cert 307179520 480 860 16384 30214 191 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok307179520p1 : doneAt 307179521 16384 8 2421504 := by
  have h : cert 307179521 480 860 16384 30213 192 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win307179520 : region 307179520 312022528 :=
  patched (base:=268435456) (k:=307179520) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok307179520p0 ok307179520p1
end Micic.Center
