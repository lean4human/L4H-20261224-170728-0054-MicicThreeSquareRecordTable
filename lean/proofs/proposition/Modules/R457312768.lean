import Patches
namespace Micic.Center
theorem ok457312768p0 : doneAt 457312768 16384 5 2421504 := by
  have h : cert 457312768 480 860 16384 36922 157 5 2421504 [235395] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨13362,11865,11767,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok457312768p1 : doneAt 457312769 16384 8 2421504 := by
  have h : cert 457312769 480 860 16384 36921 158 8 2421504 [849112] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨13182,12675,11162,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win457312768 : region 457312768 462155776 :=
  patched (base:=268435456) (k:=457312768) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok457312768p0 ok457312768p1
end Micic.Center
