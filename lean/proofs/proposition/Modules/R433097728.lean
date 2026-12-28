import Patches
namespace Micic.Center
theorem ok433097728p0 : doneAt 433097728 16384 5 2421504 := by
  have h : cert 433097728 480 860 16384 35924 162 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok433097728p1 : doneAt 433097729 16384 8 2421504 := by
  have h : cert 433097729 480 860 16384 35925 161 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win433097728 : region 433097728 437940736 :=
  patched (base:=268435456) (k:=433097728) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok433097728p0 ok433097728p1
end Micic.Center
