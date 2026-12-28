import Patches
namespace Micic.Center
theorem ok745955328p0 : doneAt 745955328 24576 5 3682304 := by
  have h : cert 745955328 480 860 24576 47214 163 5 3682304 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok745955328p1 : doneAt 745955329 24576 8 3682304 := by
  have h : cert 745955329 480 860 24576 47213 164 8 3682304 [901017, 1168989, 1645689, 3146229, 3254094] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17043,15167,15075,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16753,15807,14757,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17031,15265,15039,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16963,15897,14553,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16963,15348,15138,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win745955328 : region 745955328 753319936 :=
  patched (base:=620756992) (k:=745955328) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok745955328p0 ok745955328p1
end Micic.Center
