import Patches
namespace Micic.Center
theorem ok900612096p0 : doneAt 900612096 24576 5 3682304 := by
  have h : cert 900612096 480 860 24576 51894 149 5 3682304 [1077911, 1263351, 1453607, 1670681, 1878233, 2615603, 2723481, 3619013] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18423,17030,16533,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18425,16882,16693,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18354,17037,16625,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18395,17253,16368,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18275,17304,16461,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18153,17538,16393,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18476,17129,16471,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18372,17123,16647,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok900612096p1 : doneAt 900612097 24576 8 3682304 := by
  have h : cert 900612097 480 860 24576 51895 149 8 3682304 [47145, 226650, 290445, 471393, 603873, 826845, 936693, 1335105, 1892325, 2123193, 2371833, 2743818, 3071505, 3438705, 3580033, 3677493] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18771,16661,16455,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18330,17089,16524,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18447,17137,16347,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18099,17931,15889,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18057,17915,15963,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18651,16865,16431,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18633,17195,16113,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18147,17793,16043,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18315,17451,16261,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18417,17287,16335,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18519,17311,16209,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18558,16812,16705,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18687,17223,16153,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18405,17521,16179,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18595,16793,16733,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18353,17655,16107,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win900612096 : region 900612096 907976704 :=
  patched (base:=620756992) (k:=900612096) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok900612096p0 ok900612096p1
end Micic.Center
