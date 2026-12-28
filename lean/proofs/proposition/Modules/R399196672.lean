import Patches
namespace Micic.Center
theorem ok399196672p0 : doneAt 399196672 16384 5 2421504 := by
  have h : cert 399196672 480 860 16384 34480 168 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok399196672p1 : doneAt 399196673 16384 8 2421504 := by
  have h : cert 399196673 480 860 16384 34479 169 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win399196672 : region 399196672 404039680 :=
  patched (base:=268435456) (k:=399196672) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok399196672p0 ok399196672p1
end Micic.Center
