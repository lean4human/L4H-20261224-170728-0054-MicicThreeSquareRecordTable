import Patches
namespace Micic.Center
theorem ok268435456p0 : doneAt 268435456 16384 5 2421504 := by
  have h : cert 268435456 480 860 16384 28224 205 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok268435456p1 : doneAt 268435457 16384 8 2421504 := by
  have h : cert 268435457 480 860 16384 28225 204 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win268435456 : region 268435456 273278464 :=
  patched (base:=268435456) (k:=268435456) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok268435456p0 ok268435456p1
end Micic.Center
