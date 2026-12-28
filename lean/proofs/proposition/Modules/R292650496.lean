import Patches
namespace Micic.Center
theorem ok292650496p0 : doneAt 292650496 16384 5 2421504 := by
  have h : cert 292650496 480 860 16384 29482 197 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok292650496p1 : doneAt 292650497 16384 8 2421504 := by
  have h : cert 292650497 480 860 16384 29483 196 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win292650496 : region 292650496 297493504 :=
  patched (base:=268435456) (k:=292650496) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok292650496p0 ok292650496p1
end Micic.Center
