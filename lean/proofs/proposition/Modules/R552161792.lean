import Patches
namespace Micic.Center
theorem ok552161792p0 : doneAt 552161792 18432 5 3451136 := by
  have h : cert 552161792 480 860 18432 40592 181 5 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok552161792p1 : doneAt 552161793 18432 8 3451136 := by
  have h : cert 552161793 480 860 18432 40593 181 8 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win552161792 : region 552161792 559064064 :=
  patched (base:=545259520) (k:=552161792) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok552161792p0 ok552161792p1
end Micic.Center
