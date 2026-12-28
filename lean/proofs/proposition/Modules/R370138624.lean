import Patches
namespace Micic.Center
theorem ok370138624p0 : doneAt 370138624 16384 5 2421504 := by
  have h : cert 370138624 480 860 16384 33192 175 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok370138624p1 : doneAt 370138625 16384 8 2421504 := by
  have h : cert 370138625 480 860 16384 33191 175 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win370138624 : region 370138624 374981632 :=
  patched (base:=268435456) (k:=370138624) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok370138624p0 ok370138624p1
end Micic.Center
