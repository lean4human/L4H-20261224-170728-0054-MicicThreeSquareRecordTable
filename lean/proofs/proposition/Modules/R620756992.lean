import Patches
namespace Micic.Center
theorem ok620756992p0 : doneAt 620756992 24576 5 3682304 := by
  have h : cert 620756992 480 860 24576 43052 179 5 3682304 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok620756992p1 : doneAt 620756993 24576 8 3682304 := by
  have h : cert 620756993 480 860 24576 43053 179 8 3682304 [419240, 666697, 922177, 2979430, 3580552] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14890,14882,13357,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15441,14295,13391,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15351,14661,13115,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15332,14565,13398,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15482,14163,13698,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win620756992 : region 620756992 628121600 :=
  patched (base:=620756992) (k:=620756992) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok620756992p0 ok620756992p1
end Micic.Center
