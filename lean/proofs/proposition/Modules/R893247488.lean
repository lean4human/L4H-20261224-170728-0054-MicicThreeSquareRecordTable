import Patches
namespace Micic.Center
theorem ok893247488p0 : doneAt 893247488 24576 5 3682304 := by
  have h : cert 893247488 480 860 24576 51682 149 5 3682304 [464215, 521237, 902227, 2121715, 2341927] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18327,17158,16245,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18313,16948,16483,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18153,17463,16142,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18249,17074,16521,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18099,17505,16246,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok893247488p1 : doneAt 893247489 24576 8 3682304 := by
  have h : cert 893247489 480 860 24576 51681 150 8 3682304 [138257, 630194, 660845, 680597, 800009, 1247417, 1285334, 1343492, 1404437, 1558929, 2714204, 2930069, 3227669, 3446549, 3673697] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18627,16605,16457,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18278,17217,16248,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18317,17343,16071,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18383,17235,16113,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18545,16791,16401,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18545,17037,16173,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18086,17355,16356,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18239,17226,16326,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18297,17355,16127,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18233,17407,16153,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17964,17660,16251,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18551,17055,16251,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18069,17779,16035,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18581,17001,16305,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18593,16815,16497,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win893247488 : region 893247488 900612096 :=
  patched (base:=620756992) (k:=893247488) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok893247488p0 ok893247488p1
end Micic.Center
