import Patches
namespace Micic.Center
theorem ok452469760p0 : doneAt 452469760 16384 5 2421504 := by
  have h : cert 452469760 480 860 16384 36724 158 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok452469760p1 : doneAt 452469761 16384 8 2421504 := by
  have h : cert 452469761 480 860 16384 36725 158 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win452469760 : region 452469760 457312768 :=
  patched (base:=268435456) (k:=452469760) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok452469760p0 ok452469760p1
end Micic.Center
