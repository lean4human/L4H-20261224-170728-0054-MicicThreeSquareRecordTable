import Patches
namespace Micic.Center
theorem ok384667648p0 : doneAt 384667648 16384 5 2421504 := by
  have h : cert 384667648 480 860 16384 33842 171 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok384667648p1 : doneAt 384667649 16384 8 2421504 := by
  have h : cert 384667649 480 860 16384 33841 172 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win384667648 : region 384667648 389510656 :=
  patched (base:=268435456) (k:=384667648) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok384667648p0 ok384667648p1
end Micic.Center
