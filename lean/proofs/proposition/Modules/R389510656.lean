import Patches
namespace Micic.Center
theorem ok389510656p0 : doneAt 389510656 16384 5 2421504 := by
  have h : cert 389510656 480 860 16384 34056 170 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok389510656p1 : doneAt 389510657 16384 8 2421504 := by
  have h : cert 389510657 480 860 16384 34055 171 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win389510656 : region 389510656 394353664 :=
  patched (base:=268435456) (k:=389510656) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok389510656p0 ok389510656p1
end Micic.Center
