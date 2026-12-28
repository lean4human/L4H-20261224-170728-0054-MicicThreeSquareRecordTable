import Patches
namespace Micic.Center
theorem ok273278464p0 : doneAt 273278464 16384 5 2421504 := by
  have h : cert 273278464 480 860 16384 28480 203 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok273278464p1 : doneAt 273278465 16384 8 2421504 := by
  have h : cert 273278465 480 860 16384 28481 203 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win273278464 : region 273278464 278121472 :=
  patched (base:=268435456) (k:=273278464) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok273278464p0 ok273278464p1
end Micic.Center
