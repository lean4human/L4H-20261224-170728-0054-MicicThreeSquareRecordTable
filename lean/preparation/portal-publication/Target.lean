import Mathlib.Data.Nat.Nth

def micicTriple (k x y z : ℕ) : Prop :=
  z ≤ y ∧ y ≤ x ∧ k = x^2 + y^2 + z^2

def micicSpread (k d : ℕ) : Prop :=
  (∃ x y z : ℕ, micicTriple k x y z ∧ x - z = d) ∧
  ∀ x y z : ℕ, micicTriple k x y z → d ≤ x - z

def micicRecord (k : ℕ) : Prop :=
  0 < k ∧ ∃ d : ℕ, micicSpread k d ∧
    ∀ j e : ℕ, 0 < j → j < k → micicSpread j e → e < d

noncomputable def micicIndex (n : ℕ) : ℕ :=
  Nat.nth micicRecord (n - 1)

def micicPrimitive (k : ℕ) : Prop :=
  micicRecord k ∧ ¬ ∃ m : ℕ, m < k ∧ micicRecord m ∧ k = 4*m

def micicValues : List ℕ :=
  [1,4,10,16,37,58,64,130,148,232,256,445,520,592,928,1024,1780,2080,
   2368,3712,4096,7120,8320,9472,14848,16384,28480,33280,37888,59392,
   65536,113920,133120,151552,237568,262144,455680,532480,606208,950272,1048576,1822720,2129920,2424832,3801088,4194304,
   7290880,8519680,9699328,15204352,16777216,29163520,34078720,
   38797312,60817408,67108864,116654080,136314880,155189248,
   243269632,268435456,466616320,545259520,620756992,973078528]

def wishpool_target_prop : Prop :=
  (List.range 65).map (fun i => micicIndex (i+1)) = micicValues ∧
  (∀ k : ℕ, k ≤ 445 → (micicPrimitive k ↔ k ∈ [1,10,37,58,130,445])) ∧
  micicSpread 1 1 ∧ micicSpread 10 3 ∧ micicSpread 37 6 ∧
  micicSpread 58 7 ∧ micicSpread 130 9 ∧ micicSpread 445 17 ∧
  micicTriple 445 20 6 3 ∧
  ∀ k : ℕ, k < 445 → micicRecord k →
    ∀ x y z : ℕ, micicTriple k x y z → z = 0
