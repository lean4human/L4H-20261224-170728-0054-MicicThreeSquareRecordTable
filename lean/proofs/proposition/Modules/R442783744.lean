import Patches
namespace Micic.Center
theorem ok442783744p0 : doneAt 442783744 16384 5 2421504 := by
  have h : cert 442783744 480 860 16384 36326 160 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok442783744p1 : doneAt 442783745 16384 8 2421504 := by
  have h : cert 442783745 480 860 16384 36327 160 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win442783744 : region 442783744 447626752 :=
  patched (base:=268435456) (k:=442783744) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok442783744p0 ok442783744p1
end Micic.Center
