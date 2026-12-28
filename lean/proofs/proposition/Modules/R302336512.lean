import Patches
namespace Micic.Center
theorem ok302336512p0 : doneAt 302336512 16384 5 2421504 := by
  have h : cert 302336512 480 860 16384 29972 193 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok302336512p1 : doneAt 302336513 16384 8 2421504 := by
  have h : cert 302336513 480 860 16384 29971 193 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win302336512 : region 302336512 307179520 :=
  patched (base:=268435456) (k:=302336512) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok302336512p0 ok302336512p1
end Micic.Center
