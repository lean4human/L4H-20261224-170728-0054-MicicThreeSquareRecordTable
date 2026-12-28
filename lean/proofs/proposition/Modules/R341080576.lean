import Patches
namespace Micic.Center
theorem ok341080576p0 : doneAt 341080576 16384 5 2421504 := by
  have h : cert 341080576 480 860 16384 31852 182 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok341080576p1 : doneAt 341080577 16384 8 2421504 := by
  have h : cert 341080577 480 860 16384 31851 182 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win341080576 : region 341080576 345923584 :=
  patched (base:=268435456) (k:=341080576) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok341080576p0 ok341080576p1
end Micic.Center
