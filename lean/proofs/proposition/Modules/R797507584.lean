import Patches
namespace Micic.Center
theorem ok797507584p0 : doneAt 797507584 24576 5 3682304 := by
  have h : cert 797507584 480 860 24576 48824 158 5 3682304 [1543569] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17328,16197,15427,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok797507584p1 : doneAt 797507585 24576 8 3682304 := by
  have h : cert 797507585 480 860 24576 48823 158 8 3682304 [53089, 59854, 915856, 1249141, 1404901, 1916161, 1948096, 2097589, 2108941, 3299636, 3412216] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17373,16315,15153,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17518,15963,15360,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17208,16247,15468,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17571,16051,15285,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17407,16227,15297,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17457,16293,15203,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17144,16479,15360,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17325,16627,15003,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17615,15789,15561,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17276,16291,15500,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17218,16563,15282,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win797507584 : region 797507584 804872192 :=
  patched (base:=620756992) (k:=797507584) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok797507584p0 ok797507584p1
end Micic.Center
