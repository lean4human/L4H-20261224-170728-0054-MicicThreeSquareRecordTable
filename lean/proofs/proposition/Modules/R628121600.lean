import Patches
namespace Micic.Center
theorem ok628121600p0 : doneAt 628121600 24576 5 3682304 := by
  have h : cert 628121600 480 860 24576 43308 178 5 3682304 [3345211] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15445,14526,13611,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok628121600p1 : doneAt 628121601 24576 8 3682304 := by
  have h : cert 628121601 480 860 24576 43309 178 8 3682304 [145853, 324821, 558473, 918858, 2039901, 2223206, 2443241] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15639,14269,13425,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15105,15057,13187,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15987,14193,13123,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15412,14383,13622,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15571,14681,13199,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15485,14178,13848,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15585,14663,13233,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win628121600 : region 628121600 635486208 :=
  patched (base:=620756992) (k:=628121600) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok628121600p0 ok628121600p1
end Micic.Center
