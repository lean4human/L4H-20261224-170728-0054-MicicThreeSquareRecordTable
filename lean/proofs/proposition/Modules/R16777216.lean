import Patches
namespace Micic.Center
theorem ok16777216p0 : doneAt 16777216 4096 5 750000 := by
  have h : cert 16777216 304 576 4096 6830 288 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok16777216p1 : doneAt 16777217 4096 8 750000 := by
  have h : cert 16777217 304 576 4096 6829 288 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win16777216 : region 16777216 18277216 :=
  patched (base:=16777216) (k:=16777216) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok16777216p0 ok16777216p1
end Micic.Center
