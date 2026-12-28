import Patches
namespace Micic.Center
theorem ok760684544p0 : doneAt 760684544 24576 5 3682304 := by
  have h : cert 760684544 480 860 24576 47678 162 5 3682304 [1323229, 2563423, 3008329, 3240637, 3649519] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17104,15465,15219,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16958,15675,15249,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17169,15496,15225,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16940,15573,15417,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16695,16269,14986,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok760684544p1 : doneAt 760684545 24576 8 3682304 := by
  have h : cert 760684545 480 860 24576 47679 162 8 3682304 [386741, 700445, 868910, 2071289, 2618009, 2670096, 3447869] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16911,16009,14805,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16985,15939,14817,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16962,15645,15164,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17205,15417,15203,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17001,16141,14709,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17038,15893,14938,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16935,16163,14817,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win760684544 : region 760684544 768049152 :=
  patched (base:=620756992) (k:=760684544) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok760684544p0 ok760684544p1
end Micic.Center
