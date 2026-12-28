import Patches
namespace Micic.Center
theorem ok863789056p0 : doneAt 863789056 24576 5 3682304 := by
  have h : cert 863789056 480 860 24576 50820 152 5 3682304 [117693, 1448631, 1619163, 1833753, 2685411, 2758041, 3379653] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18009,16656,16195,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17978,16905,16053,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17817,17178,15953,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17679,17289,16000,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17991,16794,16231,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17787,17213,16020,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17996,16611,16455,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok863789056p1 : doneAt 863789057 24576 8 3682304 := by
  have h : cert 863789057 480 860 24576 50819 152 8 3682304 [61993, 160165, 669113, 798073, 1792453, 2130298, 2157805, 2396578, 2939425, 3049300, 3480925, 3519733, 3553078] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18099,16809,15931,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18143,17073,15603,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18115,16907,15847,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18119,16869,15891,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18095,16863,15987,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17991,16814,16176,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18109,16881,15975,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17967,17032,15990,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18009,17301,15685,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17794,17361,15870,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18301,16395,16341,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18309,16519,16209,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18003,16960,16098,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win863789056 : region 863789056 871153664 :=
  patched (base:=620756992) (k:=863789056) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok863789056p0 ok863789056p1
end Micic.Center
