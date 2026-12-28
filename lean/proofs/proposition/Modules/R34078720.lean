import Patches
namespace Micic.Center
theorem ok34078720p0 : doneAt 34078720 4608 5 750000 := by
  have h : cert 34078720 304 576 4608 9926 203 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok34078720p1 : doneAt 34078721 4608 8 750000 := by
  have h : cert 34078721 304 576 4608 9927 203 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win34078720 : region 34078720 35578720 :=
  patched (base:=34078720) (k:=34078720) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok34078720p0 ok34078720p1
end Micic.Center
