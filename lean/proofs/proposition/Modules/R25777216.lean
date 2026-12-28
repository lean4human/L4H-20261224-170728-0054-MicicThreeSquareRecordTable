import Patches
namespace Micic.Center
theorem ok25777216p0 : doneAt 25777216 4096 5 750000 := by
  have h : cert 25777216 304 576 4096 8582 233 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok25777216p1 : doneAt 25777217 4096 8 750000 := by
  have h : cert 25777217 304 576 4096 8581 233 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win25777216 : region 25777216 27277216 :=
  patched (base:=16777216) (k:=25777216) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok25777216p0 ok25777216p1
end Micic.Center
