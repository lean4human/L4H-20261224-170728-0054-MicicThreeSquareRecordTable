import Patches
namespace Micic.Center
theorem ok21277216p0 : doneAt 21277216 4096 5 750000 := by
  have h : cert 21277216 304 576 4096 7756 256 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok21277216p1 : doneAt 21277217 4096 8 750000 := by
  have h : cert 21277217 304 576 4096 7755 256 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win21277216 : region 21277216 22777216 :=
  patched (base:=16777216) (k:=21277216) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok21277216p0 ok21277216p1
end Micic.Center
