import Patches
namespace Micic.Center
theorem ok462155776p0 : doneAt 462155776 16384 5 2230272 := by
  have h : cert 462155776 480 860 16384 37118 149 5 2230272 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok462155776p1 : doneAt 462155777 16384 8 2230272 := by
  have h : cert 462155777 480 860 16384 37117 149 8 2230272 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win462155776 : region 462155776 466616320 :=
  patched (base:=268435456) (k:=462155776) (len:=2230272)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok462155776p0 ok462155776p1
end Micic.Center
