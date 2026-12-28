import Patches
namespace Micic.Center
theorem ok374981632p0 : doneAt 374981632 16384 5 2421504 := by
  have h : cert 374981632 480 860 16384 33410 174 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok374981632p1 : doneAt 374981633 16384 8 2421504 := by
  have h : cert 374981633 480 860 16384 33409 174 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win374981632 : region 374981632 379824640 :=
  patched (base:=268435456) (k:=374981632) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok374981632p0 ok374981632p1
end Micic.Center
