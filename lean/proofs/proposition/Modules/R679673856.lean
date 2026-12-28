import Patches
namespace Micic.Center
theorem ok679673856p0 : doneAt 679673856 24576 5 3682304 := by
  have h : cert 679673856 480 860 24576 45058 171 5 3682304 [416141, 2674001] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15756,15569,13779,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16132,14847,14295,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok679673856p1 : doneAt 679673857 24576 8 3682304 := by
  have h : cert 679673857 480 860 24576 45059 171 8 3682304 [752169, 1035105, 1376505, 1387245, 1570065, 1942305, 3361833] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15771,15623,13725,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16155,15159,13819,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15957,15507,13687,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16221,15075,13859,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16191,14909,14085,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16095,15071,14049,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15775,15717,13803,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win679673856 : region 679673856 687038464 :=
  patched (base:=620756992) (k:=679673856) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok679673856p0 ok679673856p1
end Micic.Center
