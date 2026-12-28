import Patches
namespace Micic.Center
theorem ok28777216p0 : doneAt 28777216 4096 5 193152 := by
  have h : cert 28777216 304 576 4096 9090 132 5 193152 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok28777216p1 : doneAt 28777217 4096 8 193152 := by
  have h : cert 28777217 304 576 4096 9091 132 8 193152 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win28777216 : region 28777216 29163520 :=
  patched (base:=16777216) (k:=28777216) (len:=193152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok28777216p0 ok28777216p1
end Micic.Center
