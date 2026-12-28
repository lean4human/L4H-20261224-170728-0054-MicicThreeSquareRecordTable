import Patches
namespace Micic.Center
theorem ok614282240p0 : doneAt 614282240 18432 5 3237376 := by
  have h : cert 614282240 480 860 18432 42826 165 5 3237376 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok614282240p1 : doneAt 614282241 18432 8 3237376 := by
  have h : cert 614282241 480 860 18432 42827 164 8 3237376 [287981, 1559573, 2024741, 2270393, 2581062] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15549,14091,13211,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15465,14291,13191,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14999,14901,13089,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15453,14203,13353,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15323,14044,13690,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win614282240 : region 614282240 620756992 :=
  patched (base:=545259520) (k:=614282240) (len:=3237376)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok614282240p0 ok614282240p1
end Micic.Center
