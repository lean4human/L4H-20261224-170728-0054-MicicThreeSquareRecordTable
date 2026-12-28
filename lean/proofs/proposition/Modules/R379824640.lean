import Patches
namespace Micic.Center
theorem ok379824640p0 : doneAt 379824640 16384 5 2421504 := by
  have h : cert 379824640 480 860 16384 33626 173 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok379824640p1 : doneAt 379824641 16384 8 2421504 := by
  have h : cert 379824641 480 860 16384 33627 172 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win379824640 : region 379824640 384667648 :=
  patched (base:=268435456) (k:=379824640) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok379824640p0 ok379824640p1
end Micic.Center
