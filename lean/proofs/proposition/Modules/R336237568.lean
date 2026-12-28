import Patches
namespace Micic.Center
theorem ok336237568p0 : doneAt 336237568 16384 5 2421504 := by
  have h : cert 336237568 480 860 16384 31622 184 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok336237568p1 : doneAt 336237569 16384 8 2421504 := by
  have h : cert 336237569 480 860 16384 31623 183 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win336237568 : region 336237568 341080576 :=
  patched (base:=268435456) (k:=336237568) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok336237568p0 ok336237568p1
end Micic.Center
