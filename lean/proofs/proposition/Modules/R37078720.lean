import Patches
namespace Micic.Center
theorem ok37078720p0 : doneAt 37078720 4608 5 750000 := by
  have h : cert 37078720 304 576 4608 10370 195 5 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok37078720p1 : doneAt 37078721 4608 8 750000 := by
  have h : cert 37078721 304 576 4608 10369 195 8 750000 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win37078720 : region 37078720 38578720 :=
  patched (base:=34078720) (k:=37078720) (len:=750000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok37078720p0 ok37078720p1
end Micic.Center
