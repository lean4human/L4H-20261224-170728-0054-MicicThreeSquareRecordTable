import Patches
namespace Micic.Center
theorem ok297493504p0 : doneAt 297493504 16384 5 2421504 := by
  have h : cert 297493504 480 860 16384 29728 195 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok297493504p1 : doneAt 297493505 16384 8 2421504 := by
  have h : cert 297493505 480 860 16384 29729 194 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win297493504 : region 297493504 302336512 :=
  patched (base:=268435456) (k:=297493504) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok297493504p0 ok297493504p1
end Micic.Center
