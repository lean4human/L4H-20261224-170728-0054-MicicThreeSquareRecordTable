import Patches
namespace Micic.Center
theorem ok511312384p0 : doneAt 511312384 17408 5 3192576 := by
  have h : cert 511312384 480 860 17408 39054 178 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok511312384p1 : doneAt 511312385 17408 8 3192576 := by
  have h : cert 511312385 480 860 17408 39053 179 8 3192576 [1265969, 2164606, 2680261] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨13829,13549,11791,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨13854,13459,11940,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨13783,13677,11817,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win511312384 : region 511312384 517697536 :=
  patched (base:=466616320) (k:=511312384) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok511312384p0 ok511312384p1
end Micic.Center
