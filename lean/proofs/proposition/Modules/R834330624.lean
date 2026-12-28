import Patches
namespace Micic.Center
theorem ok834330624p0 : doneAt 834330624 24576 5 3682304 := by
  have h : cert 834330624 480 860 24576 49942 155 5 3682304 [220139, 827837, 1502669, 2095349] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17715,16374,15901,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17660,16503,15867,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17855,16509,15684,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17703,16572,15827,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok834330624p1 : doneAt 834330625 24576 8 3682304 := by
  have h : cert 834330625 480 860 24576 49941 155 8 3682304 [379224, 534549, 720609, 742941, 820554, 1228426, 2133705, 2244009, 2247486, 2390457, 2467836, 2489409, 2784141, 3129456] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17645,16302,16062,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18007,16407,15555,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17709,16659,15641,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17897,16443,15657,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17488,17058,15465,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17624,16601,15830,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18075,16099,15897,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17877,16567,15645,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17646,16800,15659,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17751,16643,15717,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17556,16869,15700,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17793,16655,15663,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17715,16889,15519,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17858,16587,15702,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win834330624 : region 834330624 841695232 :=
  patched (base:=620756992) (k:=834330624) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok834330624p0 ok834330624p1
end Micic.Center
