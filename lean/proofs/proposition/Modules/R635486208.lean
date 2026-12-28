import Patches
namespace Micic.Center
theorem ok635486208p0 : doneAt 635486208 24576 5 3682304 := by
  have h : cert 635486208 480 860 24576 43562 177 5 3682304 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok635486208p1 : doneAt 635486209 24576 8 3682304 := by
  have h : cert 635486209 480 860 24576 43563 177 8 3682304 [475269, 748137, 3114492] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15589,14601,13425,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15621,14591,13419,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15765,14192,13848,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win635486208 : region 635486208 642850816 :=
  patched (base:=620756992) (k:=635486208) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok635486208p0 ok635486208p1
end Micic.Center
