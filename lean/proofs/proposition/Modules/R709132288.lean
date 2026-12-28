import Patches
namespace Micic.Center
theorem ok709132288p0 : doneAt 709132288 24576 5 3682304 := by
  have h : cert 709132288 480 860 24576 46028 168 5 3682304 [465495, 2006085, 2157747, 2496117] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16377,15318,14395,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15987,15825,14392,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16347,15458,14397,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16569,14856,14795,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok709132288p1 : doneAt 709132289 24576 8 3682304 := by
  have h : cert 709132289 480 860 24576 46029 167 8 3682304 [1268249, 3251642] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16381,15551,14195,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16246,15799,14216,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win709132288 : region 709132288 716496896 :=
  patched (base:=620756992) (k:=709132288) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok709132288p0 ok709132288p1
end Micic.Center
