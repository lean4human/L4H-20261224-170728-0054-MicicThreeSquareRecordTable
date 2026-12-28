import Patches
namespace Micic.Center
theorem ok22777216p0 : doneAt 22777216 4096 5 750000 := by
  have h : cert 22777216 304 576 4096 8040 248 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok22777216p1 : doneAt 22777217 4096 8 750000 := by
  have h : cert 22777217 304 576 4096 8041 247 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win22777216 : region 22777216 24277216 :=
  patched (base:=16777216) (k:=22777216) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok22777216p0 ok22777216p1
end Micic.Center
