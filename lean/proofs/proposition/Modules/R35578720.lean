import Patches
namespace Micic.Center
theorem ok35578720p0 : doneAt 35578720 4608 5 750000 := by
  have h : cert 35578720 304 576 4608 10150 199 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok35578720p1 : doneAt 35578721 4608 8 750000 := by
  have h : cert 35578721 304 576 4608 10151 198 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win35578720 : region 35578720 37078720 :=
  patched (base:=34078720) (k:=35578720) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok35578720p0 ok35578720p1
end Micic.Center
