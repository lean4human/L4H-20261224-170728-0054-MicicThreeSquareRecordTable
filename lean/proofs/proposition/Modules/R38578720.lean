import Patches
namespace Micic.Center
theorem ok38578720p0 : doneAt 38578720 4608 5 109296 := by
  have h : cert 38578720 304 576 4608 10584 103 5 109296 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok38578720p1 : doneAt 38578721 4608 8 109296 := by
  have h : cert 38578721 304 576 4608 10585 102 8 109296 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win38578720 : region 38578720 38797312 :=
  patched (base:=34078720) (k:=38578720) (len:=109296)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok38578720p0 ok38578720p1
end Micic.Center
