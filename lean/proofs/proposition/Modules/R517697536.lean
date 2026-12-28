import Patches
namespace Micic.Center
theorem ok517697536p0 : doneAt 517697536 17408 5 3192576 := by
  have h : cert 517697536 480 860 17408 39298 177 5 3192576 [165951, 2049471] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14047,13002,12315,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨13707,13695,12098,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok517697536p1 : doneAt 517697537 17408 8 3192576 := by
  have h : cert 517697537 480 860 17408 39299 177 8 3192576 [244013] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14225,13093,12017,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win517697536 : region 517697536 524082688 :=
  patched (base:=466616320) (k:=517697536) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok517697536p0 ok517697536p1
end Micic.Center
