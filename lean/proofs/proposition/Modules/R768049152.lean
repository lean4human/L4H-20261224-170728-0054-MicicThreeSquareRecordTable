import Patches
namespace Micic.Center
theorem ok768049152p0 : doneAt 768049152 24576 5 3682304 := by
  have h : cert 768049152 480 860 24576 47910 161 5 3682304 [3000773] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16839,16284,15011,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok768049152p1 : doneAt 768049153 24576 8 3682304 := by
  have h : cert 768049153 480 860 24576 47909 162 8 3682304 [158037, 361757, 801637, 878250, 1222081, 1225305, 1420425] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16649,16599,14685,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17195,15469,15291,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17047,15923,15017,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17010,15743,15252,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17149,15917,14935,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17199,15979,14811,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17051,16269,14679,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win768049152 : region 768049152 775413760 :=
  patched (base:=620756992) (k:=768049152) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok768049152p0 ok768049152p1
end Micic.Center
