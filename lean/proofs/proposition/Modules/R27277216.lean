import Patches
namespace Micic.Center
theorem ok27277216p0 : doneAt 27277216 4096 5 750000 := by
  have h : cert 27277216 304 576 4096 8840 226 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok27277216p1 : doneAt 27277217 4096 8 750000 := by
  have h : cert 27277217 304 576 4096 8839 227 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win27277216 : region 27277216 28777216 :=
  patched (base:=16777216) (k:=27277216) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok27277216p0 ok27277216p1
end Micic.Center
