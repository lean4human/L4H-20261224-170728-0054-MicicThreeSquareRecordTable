import Patches
namespace Micic.Center
theorem ok543238144p0 : doneAt 543238144 17408 5 1010688 := by
  have h : cert 543238144 480 860 17408 40262 92 5 1010688 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok543238144p1 : doneAt 543238145 17408 8 1010688 := by
  have h : cert 543238145 480 860 17408 40261 92 8 1010688 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win543238144 : region 543238144 545259520 :=
  patched (base:=466616320) (k:=543238144) (len:=1010688)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok543238144p0 ok543238144p1
end Micic.Center
