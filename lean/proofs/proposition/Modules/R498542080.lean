import Patches
namespace Micic.Center
theorem ok498542080p0 : doneAt 498542080 17408 5 3192576 := by
  have h : cert 498542080 480 860 17408 38560 181 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok498542080p1 : doneAt 498542081 17408 8 3192576 := by
  have h : cert 498542081 480 860 17408 38561 180 8 3192576 [1270321, 2543173, 2984773] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨13923,12837,11935,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14149,12675,11949,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨13989,12985,11841,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win498542080 : region 498542080 504927232 :=
  patched (base:=466616320) (k:=498542080) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok498542080p0 ok498542080p1
end Micic.Center
