import Patches
namespace Micic.Center
theorem ok479386624p0 : doneAt 479386624 17408 5 3192576 := by
  have h : cert 479386624 480 860 17408 37808 184 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok479386624p1 : doneAt 479386625 17408 8 3192576 := by
  have h : cert 479386625 480 860 17408 37807 184 8 3192576 [977581, 1892501, 1916941, 2512414] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨13659,12695,11559,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨13865,12541,11561,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨13815,12609,11549,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨13242,13108,11715,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win479386624 : region 479386624 485771776 :=
  patched (base:=466616320) (k:=479386624) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok479386624p0 ok479386624p1
end Micic.Center
