import Patches
namespace Micic.Center
theorem ok812236800p0 : doneAt 812236800 24576 5 3682304 := by
  have h : cert 812236800 480 860 24576 49274 157 5 3682304 [789441, 2845931, 3563201] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17444,16325,15589,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17217,16878,15383,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17508,16033,15993,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok812236800p1 : doneAt 812236801 24576 8 3682304 := by
  have h : cert 812236801 480 860 24576 49273 157 8 3682304 [172518, 339753, 376113, 512253, 1096353, 1708521, 2172441, 2193378, 2450601, 3010173, 3117196, 3407433, 3646653] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17421,16170,15736,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17765,16119,15411,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17461,16545,15309,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17593,16557,15153,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17715,15831,15811,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17779,16131,15471,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17355,16937,15117,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17586,16385,15456,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17079,17079,15289,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17735,15951,15789,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17014,16966,15529,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17555,16461,15489,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17627,16353,15537,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win812236800 : region 812236800 819601408 :=
  patched (base:=620756992) (k:=812236800) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok812236800p0 ok812236800p1
end Micic.Center
