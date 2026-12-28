import Patches
namespace Micic.Center
theorem ok466616320p0 : doneAt 466616320 17408 5 3192576 := by
  have h : cert 466616320 480 860 17408 37298 186 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok466616320p1 : doneAt 466616321 17408 8 3192576 := by
  have h : cert 466616321 480 860 17408 37297 187 8 3192576 [1252453] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨13509,12411,11515,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win466616320 : region 466616320 473001472 :=
  patched (base:=466616320) (k:=466616320) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok466616320p0 ok466616320p1
end Micic.Center
