import Bridge
namespace Micic
theorem record {k : ℕ} (hk : k ≤ 445) : micicRecord k ↔ k ∈ records := by
  have eqn := beq_iff_eq.mp (List.all_eq_true.mp classify k (List.mem_range.mpr (by omega)))
  have iff : isRecord k = true ↔ k ∈ records := by rw [eqn,decide_eq_true_eq]
  rw [← iff]
  simp only [isRecord,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨p,d,h,f⟩
    obtain ⟨ok,rfl⟩ := unique hk h
    exact ⟨⟨p,ok⟩,fun j hj q t => f j _ q hj (realize (by omega) t)⟩
  · rintro ⟨⟨p,ok⟩,f⟩
    refine ⟨p,_,realize hk ok,?_⟩
    intro j e q hj h
    obtain ⟨t,rfl⟩ := unique (by omega) h
    exact f j hj q t
end Micic
