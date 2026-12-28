import Patches
namespace Micic.Center
theorem ok24277216p0 : doneAt 24277216 4096 5 750000 := by
  have h : cert 24277216 304 576 4096 8316 239 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok24277216p1 : doneAt 24277217 4096 8 750000 := by
  have h : cert 24277217 304 576 4096 8315 240 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win24277216 : region 24277216 25777216 :=
  patched (base:=16777216) (k:=24277216) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok24277216p0 ok24277216p1
end Micic.Center
