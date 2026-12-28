import Patches
namespace Micic.Center
theorem ok559064064p0 : doneAt 559064064 18432 5 3451136 := by
  have h : cert 559064064 480 860 18432 40846 180 5 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok559064064p1 : doneAt 559064065 18432 8 3451136 := by
  have h : cert 559064065 480 860 18432 40847 180 8 3451136 [2132721, 2328681] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14757,13637,12633,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14397,14187,12457,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win559064064 : region 559064064 565966336 :=
  patched (base:=545259520) (k:=559064064) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok559064064p0 ok559064064p1
end Micic.Center
