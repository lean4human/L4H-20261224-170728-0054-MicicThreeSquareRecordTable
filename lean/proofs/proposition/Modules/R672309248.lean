import Patches
namespace Micic.Center
theorem ok672309248p0 : doneAt 672309248 24576 5 3682304 := by
  have h : cert 672309248 480 860 24576 44812 172 5 3682304 [116077] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15972,14497,14397,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok672309248p1 : doneAt 672309249 24576 8 3682304 := by
  have h : cert 672309249 480 860 24576 44813 172 8 3682304 [2522744, 2759369] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15786,15210,14029,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16233,14413,14373,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win672309248 : region 672309248 679673856 :=
  patched (base:=620756992) (k:=672309248) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok672309248p0 ok672309248p1
end Micic.Center
