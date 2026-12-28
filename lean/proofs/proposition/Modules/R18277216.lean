import Patches
namespace Micic.Center
theorem ok18277216p0 : doneAt 18277216 4096 5 750000 := by
  have h : cert 18277216 304 576 4096 7152 276 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok18277216p1 : doneAt 18277217 4096 8 750000 := by
  have h : cert 18277217 304 576 4096 7151 276 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win18277216 : region 18277216 19777216 :=
  patched (base:=16777216) (k:=18277216) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok18277216p0 ok18277216p1
end Micic.Center
