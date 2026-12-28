import Patches
namespace Micic.Center
theorem ok841695232p0 : doneAt 841695232 24576 5 3682304 := by
  have h : cert 841695232 480 860 24576 50162 154 5 3682304 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok841695232p1 : doneAt 841695233 24576 8 3682304 := by
  have h : cert 841695233 480 860 24576 50163 154 8 3682304 [275185, 1116157, 1441465, 1713241, 2563405, 2770465, 3400285, 3423337, 3489057, 3520192] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17919,16591,15681,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17721,16965,15559,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17739,16991,15531,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18229,16257,15765,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18123,16425,15767,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17867,16785,15693,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17889,16671,15829,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17997,16647,15733,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17917,16737,15733,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17544,17145,15716,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win841695232 : region 841695232 849059840 :=
  patched (base:=620756992) (k:=841695232) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok841695232p0 ok841695232p1
end Micic.Center
