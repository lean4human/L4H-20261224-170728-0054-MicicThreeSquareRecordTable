import Patches
namespace Micic.Center
theorem ok790142976p0 : doneAt 790142976 24576 5 3682304 := by
  have h : cert 790142976 480 860 24576 48596 159 5 3682304 [3208451, 3598133] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16791,16791,15254,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16956,16885,14991,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok790142976p1 : doneAt 790142977 24576 8 3682304 := by
  have h : cert 790142977 480 860 24576 48597 159 8 3682304 [77580, 703470, 1093365, 1118013, 1573845, 2157909, 2672430, 3145728, 3262878, 3330150, 3380238, 3629685] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17472,15677,15468,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17475,15854,15324,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17243,16263,15183,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17337,16153,15195,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17517,15927,15257,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17305,16257,15189,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17010,16509,15284,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16932,16600,15303,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17130,16413,15292,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16940,16614,15291,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17094,16491,15256,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17337,16197,15313,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win790142976 : region 790142976 797507584 :=
  patched (base:=620756992) (k:=790142976) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok790142976p0 ok790142976p1
end Micic.Center
