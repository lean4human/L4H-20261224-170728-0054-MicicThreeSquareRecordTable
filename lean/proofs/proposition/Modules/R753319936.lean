import Patches
namespace Micic.Center
theorem ok753319936p0 : doneAt 753319936 24576 5 3682304 := by
  have h : cert 753319936 480 860 24576 47446 163 5 3682304 [173343, 1508391, 3511911] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16569,16110,14819,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16773,15945,14858,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17115,15538,15033,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok753319936p1 : doneAt 753319937 24576 8 3682304 := by
  have h : cert 753319937 480 860 24576 47447 162 8 3682304 [112033, 202210, 330525, 364165, 453553, 736405, 779458, 887818, 961573, 1185505, 2611225, 3016333, 3395545] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16785,16107,14573,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16376,16266,14865,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16429,16405,14661,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17105,15531,14841,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17007,15835,14637,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17277,15323,14883,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16838,15753,14940,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16856,15834,14841,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16839,16179,14489,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16583,16377,14577,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16819,16335,14451,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17071,15681,14901,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17025,15849,14801,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win753319936 : region 753319936 760684544 :=
  patched (base:=620756992) (k:=753319936) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok753319936p0 ok753319936p1
end Micic.Center
