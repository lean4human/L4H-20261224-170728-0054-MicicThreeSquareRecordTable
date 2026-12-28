import Patches
namespace Micic.Center
theorem ok321708544p0 : doneAt 321708544 16384 5 2421504 := by
  have h : cert 321708544 480 860 16384 30926 187 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok321708544p1 : doneAt 321708545 16384 8 2421504 := by
  have h : cert 321708545 480 860 16384 30925 188 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win321708544 : region 321708544 326551552 :=
  patched (base:=268435456) (k:=321708544) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok321708544p0 ok321708544p1
end Micic.Center
