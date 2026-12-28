import Patches
namespace Micic.Center
theorem ok524082688p0 : doneAt 524082688 17408 5 3192576 := by
  have h : cert 524082688 480 860 17408 39542 176 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok524082688p1 : doneAt 524082689 17408 8 3192576 := by
  have h : cert 524082689 480 860 17408 39541 176 8 3192576 [335569, 866137, 1456609, 2647477] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14297,13173,12117,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14369,13179,12069,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14427,13107,12127,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14319,13311,12131,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win524082688 : region 524082688 530467840 :=
  patched (base:=466616320) (k:=524082688) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok524082688p0 ok524082688p1
end Micic.Center
