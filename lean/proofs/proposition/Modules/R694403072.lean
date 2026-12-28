import Patches
namespace Micic.Center
theorem ok694403072p0 : doneAt 694403072 24576 5 3682304 := by
  have h : cert 694403072 480 860 24576 45546 169 5 3682304 [2125943, 3469045] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16121,15349,14254,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15943,15708,14157,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok694403072p1 : doneAt 694403073 24576 8 3682304 := by
  have h : cert 694403073 480 860 24576 45545 170 8 3682304 [1240457, 1570620, 1922162, 2561885] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16399,14631,14625,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16142,15257,14290,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15906,15760,14031,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16511,14679,14541,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win694403072 : region 694403072 701767680 :=
  patched (base:=620756992) (k:=694403072) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok694403072p0 ok694403072p1
end Micic.Center
