import Patches
namespace Micic.Center
theorem ok437940736p0 : doneAt 437940736 16384 5 2421504 := by
  have h : cert 437940736 480 860 16384 36126 161 5 2421504 [147483] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨12915,12174,11101,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok437940736p1 : doneAt 437940737 16384 8 2421504 := by
  have h : cert 437940737 480 860 16384 36125 161 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win437940736 : region 437940736 442783744 :=
  patched (base:=268435456) (k:=437940736) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok437940736p0 ok437940736p1
end Micic.Center
