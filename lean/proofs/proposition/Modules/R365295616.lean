import Patches
namespace Micic.Center
theorem ok365295616p0 : doneAt 365295616 16384 5 2421504 := by
  have h : cert 365295616 480 860 16384 32972 176 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok365295616p1 : doneAt 365295617 16384 8 2421504 := by
  have h : cert 365295617 480 860 16384 32973 175 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win365295616 : region 365295616 370138624 :=
  patched (base:=268435456) (k:=365295616) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok365295616p0 ok365295616p1
end Micic.Center
