import Patches
namespace Micic.Center
theorem ok326551552p0 : doneAt 326551552 16384 5 2421504 := by
  have h : cert 326551552 480 860 16384 31160 186 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok326551552p1 : doneAt 326551553 16384 8 2421504 := by
  have h : cert 326551553 480 860 16384 31159 186 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win326551552 : region 326551552 331394560 :=
  patched (base:=268435456) (k:=326551552) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok326551552p0 ok326551552p1
end Micic.Center
