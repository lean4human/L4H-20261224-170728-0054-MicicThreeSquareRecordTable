import Patches
namespace Micic.Center
theorem ok716496896p0 : doneAt 716496896 24576 5 3682304 := by
  have h : cert 716496896 480 860 24576 46268 167 5 3682304 [2515423] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16089,15875,14514,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok716496896p1 : doneAt 716496897 24576 8 3682304 := by
  have h : cert 716496897 480 860 24576 46267 167 8 3682304 [787460, 1413680, 1548713, 1700693, 2013818, 3591125] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16342,15537,14478,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16536,15081,14780,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16537,15615,14223,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16939,15069,14349,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16368,15495,14578,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16471,15645,14409,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win716496896 : region 716496896 723861504 :=
  patched (base:=620756992) (k:=716496896) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok716496896p0 ok716496896p1
end Micic.Center
