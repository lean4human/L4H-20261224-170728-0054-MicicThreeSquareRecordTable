import CoverCore
namespace Micic.Center
def cache (e c b : ℕ) := if e=0 then core 0 c b else core 1 c b

theorem cacheEq {e c b : ℕ} (h : e ≤ 1) : cache e c b = core e c b := by
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;> rfl
def row (k b c d s : ℕ) : ℕ :=
  let a := (s+1)/3
  let u := s-2*a
  let e := (u-a)+(a-u)
  let m := u^2+a^2+a^2
  if e ≤ 1 ∧ (u=a+e ∨ a=u+e) ∧ 2*b+c+1 ≤ a ∧ 2*(2*b+c+1) ≤ d ∧ m%2=k%2 then
    if m ≤ k then cache e c b >>> ((k-m)/2)
    else cache e c b <<< ((m-k)/2)
  else 0

theorem rowSound {k b c d s i : ℕ} (h : (row k b c d s).testBit i = true) :
    covered (k+2*i) d := by
  unfold row at h
  dsimp only at h
  split at h
  · rename_i a
    obtain ⟨he,a,l,r,t⟩ := a
    simp only [cacheEq he] at h
    split at h
    · rw [Nat.testBit_shiftRight] at h
      have eq := centerSound he a l r h
      convert eq using 1
      omega
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      have eq := centerSound he a l r h.2
      convert eq using 1
      omega
  · simp at h

def scan (k b c d s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scan k b c d s n ||| row k b c d (s+2*n)

theorem scanSound {k b c d s i n : ℕ} (h : (scan k b c d s n).testBit i = true) :
    covered (k+2*i) d := by
  induction n with
  | zero => simp [scan] at h
  | succ n ih =>
    rw [scan,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim ih rowSound
end Micic.Center
