import Patches
namespace Micic.Center
theorem ok819601408p0 : doneAt 819601408 24576 5 3682304 := by
  have h : cert 819601408 480 860 24576 49498 156 5 3682304 [1262691, 2418507, 2627017, 3131925] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17829,15882,15875,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17595,16226,15861,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17564,16075,16061,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17637,16308,15775,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok819601408p1 : doneAt 819601409 24576 8 3682304 := by
  have h : cert 819601409 480 860 24576 49497 156 8 3682304 [238294, 333082, 634429, 877249, 1317637, 1637809, 1695029, 2076557, 2350069, 2818174, 3030782] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17404,16485,15666,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17278,16785,15492,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17575,16551,15429,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17561,16485,15531,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17523,16623,15455,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17529,16565,15531,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17693,16463,15457,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17513,16705,15427,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17535,16861,15249,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17502,16723,15468,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17354,16771,15596,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win819601408 : region 819601408 826966016 :=
  patched (base:=620756992) (k:=819601408) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok819601408p0 ok819601408p1
end Micic.Center
