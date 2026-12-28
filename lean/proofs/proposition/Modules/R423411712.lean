import Patches
namespace Micic.Center
theorem ok423411712p0 : doneAt 423411712 16384 5 2421504 := by
  have h : cert 423411712 480 860 16384 35518 163 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok423411712p1 : doneAt 423411713 16384 8 2421504 := by
  have h : cert 423411713 480 860 16384 35517 164 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win423411712 : region 423411712 428254720 :=
  patched (base:=268435456) (k:=423411712) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok423411712p0 ok423411712p1
end Micic.Center
