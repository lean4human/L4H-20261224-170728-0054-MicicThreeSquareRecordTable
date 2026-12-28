import Patches
namespace Micic.Center
theorem ok19777216p0 : doneAt 19777216 4096 5 750000 := by
  have h : cert 19777216 304 576 4096 7460 265 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok19777216p1 : doneAt 19777217 4096 8 750000 := by
  have h : cert 19777217 304 576 4096 7459 266 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win19777216 : region 19777216 21277216 :=
  patched (base:=16777216) (k:=19777216) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok19777216p0 ok19777216p1
end Micic.Center
