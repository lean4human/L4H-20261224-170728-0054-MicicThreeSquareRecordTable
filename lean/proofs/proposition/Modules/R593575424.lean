import Patches
namespace Micic.Center
theorem ok593575424p0 : doneAt 593575424 18432 5 3451136 := by
  have h : cert 593575424 480 860 18432 42094 175 5 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok593575424p1 : doneAt 593575425 18432 8 3451136 := by
  have h : cert 593575425 480 860 18432 42095 175 8 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win593575424 : region 593575424 600477696 :=
  patched (base:=545259520) (k:=593575424) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok593575424p0 ok593575424p1
end Micic.Center
