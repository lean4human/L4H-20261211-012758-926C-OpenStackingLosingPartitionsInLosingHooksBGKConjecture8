import Mathlib

-- CRIM (note.tex, Section 1): a position is a partition, encoded as a list of
-- positive parts in nonincreasing order. A move deletes one row (a part) or one
-- column of the Young diagram and joins the remaining pieces.

-- Deletion of column `j` (1-indexed): every row of length at least `j` loses
-- one cell; rows that become empty are discarded.
def crimColDel (l : List ℕ) (j : ℕ) : List ℕ :=
  (l.map fun x => if j ≤ x then x - 1 else x).filter (fun x => x ≠ 0)

-- All followers: delete any row, or delete any column `1 ≤ j ≤ λ₁`.
def crimFollowers (l : List ℕ) : List (List ℕ) :=
  ((List.range l.length).map fun i => l.eraseIdx i) ++
  ((List.range' 1 (l.foldr max 0)).map fun j => crimColDel l j)

-- Normal-play losing positions; fuel `l.sum` (number of cells) suffices since
-- every move removes at least one cell.
def crimLosingAux : ℕ → List ℕ → Prop
  | 0, _ => True
  | n + 1, l => ∀ m ∈ crimFollowers l, ¬ crimLosingAux n m

def crimLosing (l : List ℕ) : Prop := crimLosingAux l.sum l

-- A partition: positive parts in nonincreasing order.
def IsPartitionList (l : List ℕ) : Prop :=
  l.Pairwise (fun x y => y ≤ x) ∧ ∀ x ∈ l, 0 < x

-- The hook [c, 1^{r-1}] (r ≥ 1 rows, first row of length c ≥ 1).
def hookList (c r : ℕ) : List ℕ := c :: List.replicate (r - 1) 1

-- The stack of μ = [μ₁,…,μ_k] inside the hook [c,1^{r-1}] (proof of Cor. 6):
-- [c, 1+μ₁, …, 1+μ_k, 1^{r-k-1}], defined when k ≤ r-1 and μ₁+1 ≤ c.
def stackList (c r : ℕ) (μ : List ℕ) : List ℕ :=
  c :: (μ.map (fun x => x + 1) ++ List.replicate (r - 1 - μ.length) 1)

-- Open (Conjecture 8 of BGK in general, without the four-row/column bound):
-- stacking a losing partition inside a losing hook gives a losing partition.
def wishpool_target_prop : Prop :=
  ∀ c r : ℕ, ∀ μ : List ℕ, 1 ≤ c → 1 ≤ r → IsPartitionList μ →
    μ.length + 1 ≤ r → (∀ x ∈ μ, x + 1 ≤ c) →
    crimLosing (hookList c r) → crimLosing μ →
    crimLosing (stackList c r μ)
