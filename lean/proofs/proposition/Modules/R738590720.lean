import Patches
namespace Micic.Center
theorem ok738590720p0 : doneAt 738590720 24576 5 3682304 := by
  have h : cert 738590720 480 860 24576 46978 165 5 3682304 [1262471, 2367109] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16682,15473,14947,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16677,15628,14865,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok738590720p1 : doneAt 738590721 24576 8 3682304 := by
  have h : cert 738590721 480 860 24576 46979 164 8 3682304 [97781, 266873, 2133476, 2307113, 3296541, 3348053, 3506441] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16695,15753,14557,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16803,15763,14433,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16719,15354,15086,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16749,15689,14715,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16931,15541,14731,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16405,16281,14529,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16917,15615,14683,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win738590720 : region 738590720 745955328 :=
  patched (base:=620756992) (k:=738590720) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok738590720p0 ok738590720p1
end Micic.Center
