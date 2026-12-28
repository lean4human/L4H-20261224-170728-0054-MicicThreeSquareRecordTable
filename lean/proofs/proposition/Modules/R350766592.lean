import Patches
namespace Micic.Center
theorem ok350766592p0 : doneAt 350766592 16384 5 2421504 := by
  have h : cert 350766592 480 860 16384 32304 180 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok350766592p1 : doneAt 350766593 16384 8 2421504 := by
  have h : cert 350766593 480 860 16384 32305 179 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win350766592 : region 350766592 355609600 :=
  patched (base:=268435456) (k:=350766592) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok350766592p0 ok350766592p1
end Micic.Center
