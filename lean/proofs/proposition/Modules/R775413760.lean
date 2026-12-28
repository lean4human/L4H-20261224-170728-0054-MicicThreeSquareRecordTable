import Patches
namespace Micic.Center
theorem ok775413760p0 : doneAt 775413760 24576 5 3682304 := by
  have h : cert 775413760 480 860 24576 48140 160 5 3682304 [783111, 1790619, 2099229] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17271,15570,15371,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17087,15930,15273,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17212,15585,15507,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok775413760p1 : doneAt 775413761 24576 8 3682304 := by
  have h : cert 775413761 480 860 24576 48139 161 8 3682304 [598081, 850153, 1341661, 1609708, 1956676, 2203312, 2525296, 2533381, 2854606, 3222133, 3640501] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17169,16221,14789,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17079,16045,15099,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17129,16011,15111,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17323,15588,15348,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16890,16257,15158,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17097,16180,15024,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17118,15915,15302,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17469,15481,15351,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16950,16203,15208,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16905,16599,14851,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17339,15561,15489,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win775413760 : region 775413760 782778368 :=
  patched (base:=620756992) (k:=775413760) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok775413760p0 ok775413760p1
end Micic.Center
