import Patches
namespace Micic.Center
theorem ok355609600p0 : doneAt 355609600 16384 5 2421504 := by
  have h : cert 355609600 480 860 16384 32528 179 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok355609600p1 : doneAt 355609601 16384 8 2421504 := by
  have h : cert 355609601 480 860 16384 32529 178 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win355609600 : region 355609600 360452608 :=
  patched (base:=268435456) (k:=355609600) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok355609600p0 ok355609600p1
end Micic.Center
