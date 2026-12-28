import Patches
namespace Micic.Center
theorem ok33663520p0 : doneAt 33663520 4352 5 207600 := by
  have h : cert 33663520 304 576 4352 9864 124 5 207600 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok33663520p1 : doneAt 33663521 4352 8 207600 := by
  have h : cert 33663521 304 576 4352 9863 125 8 207600 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win33663520 : region 33663520 34078720 :=
  patched (base:=29163520) (k:=33663520) (len:=207600)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok33663520p0 ok33663520p1
end Micic.Center
