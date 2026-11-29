import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.ChainOfFn
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2794

abbrev Vertex (m : ℕ) := Fin m × Fin m
abbrev Input (m : ℕ) := Bool × Vertex m

def Adj {m : ℕ} (v t : Vertex m) : Prop :=
  (v.1=t.1 ∧ v.2.val+1=t.2.val) ∨ (v.2=t.2 ∧ v.1.val+1=t.1.val)

def Accept {m : ℕ} (x : Input m → Bool) : Prop :=
  ∃ bank : Bool, ∀ v t : Vertex m, Adj v t → x (bank,v)=true ∨ x (bank,t)=true

abbrev Op (X : Type) (N : ℕ) := Fin N → X ⊕ (Fin N × Fin N)

def Child {X : Type} {N : ℕ} (op : Op X N) (i j : Fin N) : Prop :=
  ∃ a b, op j=Sum.inr (a,b) ∧ (i=a ∨ i=b)

noncomputable def parents {X : Type} {N : ℕ} (op : Op X N) (i : Fin N) : Finset (Fin N) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun j => Child op i j)

noncomputable def leaves {X : Type} {N : ℕ} (op : Op X N) : Finset (Fin N) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun j => ∃ v, op j=Sum.inl v)

noncomputable def occurrences {X : Type} {N : ℕ} (op : Op X N) (v : X) : Finset (Fin N) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun j => op j=Sum.inl v)

def Forward {X : Type} {N : ℕ} (op : Op X N) : Prop :=
  ∀ j a b, op j=Sum.inr (a,b) → a.val<j.val ∧ b.val<j.val ∧ a≠b

def UsedOnce {X : Type} {N : ℕ} (op : Op X N) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ i, (parents op i).card = if i.val+1=N then 0 else 1

abbrev State (w : ℕ) := Fin (2^w)

def Evaluates {X : Type} {N w : ℕ} (op : Op X N)
    (leaf : Fin N → Bool → State w) (merge : Fin N → State w → State w → State w)
    (x : X → Bool) (value : Fin N → State w) : Prop :=
  ∀ j, value j = match op j with
    | Sum.inl v => leaf j (x v)
    | Sum.inr (a,b) => merge j (value a) (value b)

def Correct {X : Type} {N : ℕ} (accept : (X → Bool) → Prop) (op : Op X N) (w : ℕ) : Prop :=
  ∃ (leaf : Fin N → Bool → State w) (merge : Fin N → State w → State w → State w)
    (out : State w → Bool), ∀ x : X → Bool, ∃ value : Fin N → State w,
      Evaluates op leaf merge x value ∧
      ∀ j, j.val+1=N → (out (value j)=true ↔ accept x)

def Works (m K w repeats : ℕ) : Prop :=
  ∃ N : ℕ, 0<N ∧ ∃ op : Op (Input m) N,
    Forward op ∧ UsedOnce op ∧ (leaves op).card≤2*m^2+K ∧
      (∀ v : Input m, 1≤(occurrences op v).card ∧ (occurrences op v).card≤repeats) ∧
      Correct Accept op w

def Scale (m K : ℕ) : ℕ := 1+m^2/(m+K)

end PEqualNP.Outside.L_lib_2794

namespace PEqualNP.Outside.L_lib_2794

variable {X : Type} {N w : ℕ} {op : Op X N}

abbrev Below (op : Op X N) := Relation.ReflTransGen (Child op)

def root (positive : 0<N) : Fin N := ⟨N-1,by omega⟩

theorem root_index (positive : 0<N) : (root positive).val+1=N := by
  simp only [root]
  omega

theorem child_mem (i j : Fin N) : j ∈ parents op i ↔ Child op i j := by
  simp [parents]

theorem child_lt (forward : Forward op) {i j : Fin N} (h : Child op i j) :
    i.val<j.val := by
  obtain ⟨a,b,e,rfl|rfl⟩ := h
  · exact (forward _ _ _ e).1
  · exact (forward _ _ _ e).2.1

theorem child_unique (once : UsedOnce op) {i j k : Fin N}
    (a : Child op i j) (b : Child op i k) : j=k := by
  have bound : (parents op i).card≤1 := by
    have n := once i
    split at n <;> omega
  exact Finset.card_le_one.mp bound j ((child_mem _ _).mpr a) k ((child_mem _ _).mpr b)

theorem below_root (forward : Forward op) (once : UsedOnce op) (positive : 0<N) :
    ∀ i, Below op i (root positive) := by
  have aux (measure : Nat) : ∀ i : Fin N, N-i.val=measure → Below op i (root positive) := by
    induction measure using Nat.strong_induction_on with
    | ind measure inductionHypothesis =>
      intro i size
      by_cases last : i.val+1=N
      · have eq : i=root positive := by
          apply Fin.ext
          have standard := root_index positive
          omega
        exact eq ▸ .refl
      · have card := once i
        simp only [last,ite_false] at card
        obtain ⟨j,m⟩ := Finset.card_pos.mp (by omega : 0<(parents op i).card)
        have edge := (child_mem _ _).mp m
        have smaller := child_lt forward edge
        have jb := j.isLt
        exact (inductionHypothesis (N-j.val) (by omega) j rfl).head edge
  intro i
  exact aux (N-i.val) i rfl

theorem leaves_enter {i j : Fin N} {v : X} (read : op j=Sum.inl v) :
    Below op i j → i=j := by
  intro path
  rcases path.cases_tail with e|⟨k,_,a,b,h,_⟩
  · exact e.symm
  · rw [read] at h
    contradiction

theorem merge_from {i j a b : Fin N} (merge : op j=Sum.inr (a,b))
    (edge : Child op i j) : i=a ∨ i=b := by
  obtain ⟨a',b',h,p⟩ := edge
  have eq := Sum.inr.inj (merge.symm.trans h)
  cases eq
  exact p

theorem across (once : UsedOnce op) {a b cut : Fin N} (edge : Child op a b)
    (below : Below op a cut) (outside : ¬ Below op b cut) : a=cut := by
  rcases below.cases_head with e|⟨c,first,rest⟩
  · exact e
  · exact (outside ((child_unique once first edge) ▸ rest)).elim

theorem occurs_iff (op : Op X N) (j : Fin N) (v : X) :
    j ∈ occurrences op v ↔ op j=Sum.inl v := by
  simp [occurrences]

noncomputable def marks (op : Op X N) (marked : Finset X) (pivot : Fin N) : Finset X := by
  classical
  exact marked.filter fun x => ∃ j, op j=Sum.inl x ∧ Below op j pivot

theorem mark_mem {M : Finset X} {pivot : Fin N} {x : X} :
    x ∈ marks op M pivot ↔ x∈M ∧ ∃ j, op j=Sum.inl x ∧ Below op j pivot := by
  simp [marks]

theorem marks_subset {M : Finset X} {pivot : Fin N} : marks op M pivot ⊆ M :=
  fun _ h => (mark_mem.mp h).1

theorem marks_root (forward : Forward op) (once : UsedOnce op) (positive : 0<N)
    (M : Finset X) (present : ∀ v∈M, ∃ j, op j=Sum.inl v) :
    marks op M (root positive)=M := by
  ext v
  refine ⟨fun h => (mark_mem.mp h).1,?_⟩
  intro h
  obtain ⟨j,read⟩ := present v h
  exact mark_mem.mpr ⟨h,j,read,below_root forward once positive j⟩

theorem leaf_mass (M : Finset X) {i : Fin N} {v : X} (read : op i=Sum.inl v) :
    (marks op M i).card≤1 := by
  classical
  have subset : marks op M i ⊆ {v} := by
    intro x mem
    obtain ⟨_,j,atJ,below⟩ := mark_mem.mp mem
    have eq := leaves_enter read below
    subst j
    exact Finset.mem_singleton.mpr (Sum.inl.inj (atJ.symm.trans read))
  simpa using Finset.card_le_card subset

theorem branch_mass (M : Finset X) {j a b : Fin N} (merge : op j=Sum.inr (a,b)) :
    (marks op M j).card ≤ (marks op M a).card+(marks op M b).card := by
  classical
  have join : marks op M j ⊆ marks op M a ∪ marks op M b := by
    intro x mem
    obtain ⟨hm,i,atI,below⟩ := mark_mem.mp mem
    rcases below.cases_tail with eq|⟨child,path,edge⟩
    · subst i
      rw [merge] at atI
      contradiction
    · rcases merge_from merge edge with rfl|rfl
      · exact Finset.mem_union_left _ (mark_mem.mpr ⟨hm,i,atI,path⟩)
      · exact Finset.mem_union_right _ (mark_mem.mpr ⟨hm,i,atI,path⟩)
  exact (Finset.card_le_card join).trans (Finset.card_union_le _ _)

theorem balanced (forward : Forward op) (once : UsedOnce op) (positive : 0<N)
    (M : Finset X) (heavy : 2≤M.card) (present : ∀ v∈M, ∃ j, op j=Sum.inl v) :
    ∃ pivot, M.card≤3*(marks op M pivot).card ∧
      3*(marks op M pivot).card≤2*M.card := by
  classical
  let successful := Finset.univ.filter fun pivot : Fin N => M.card≤3*(marks op M pivot).card
  have nonempty : successful.Nonempty := by
    refine ⟨root positive,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [marks_root forward once positive M present]
    omega
  let pivot := successful.min' nonempty
  have big : M.card≤3*(marks op M pivot).card :=
    (Finset.mem_filter.mp (Finset.min'_mem successful nonempty)).2
  have small (i : Fin N) (smaller : i.val<pivot.val) : 3*(marks op M i).card<M.card := by
    by_contra! grows
    have mem : i∈successful := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grows⟩
    have le := Finset.min'_le successful i mem
    exact (Nat.not_le_of_lt smaller) le
  refine ⟨pivot,big,?_⟩
  cases e : op pivot with
  | inl x =>
    have le := leaf_mass M e
    omega
  | inr pair =>
    obtain ⟨a,b⟩ := pair
    have order := forward pivot a b e
    have lowA := small a order.1
    have lowB := small b order.2.1
    have bound := branch_mass M e
    omega

theorem eval_below {leaf : Fin N→ Bool→ State w} {merge : Fin N→ State w→ State w→ State w}
    {x y : X→ Bool} {v u : Fin N→ State w} {pivot : Fin N}
    (forward : Forward op) (first : Evaluates op leaf merge x v) (second : Evaluates op leaf merge y u)
    (agree : ∀ j a, op j=Sum.inl a → Below op j pivot → x a=y a) : v pivot=u pivot := by
  have aux (n : ℕ) : ∀ i : Fin N, i.val=n → Below op i pivot → v i=u i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i eq sub
      have l := first i
      have r := second i
      cases act : op i with
      | inl a =>
        rw [act] at l r
        rw [l,r]
        change leaf i (x a)=leaf i (y a)
        rw [agree i a act sub]
      | inr pair =>
        obtain ⟨a,b⟩ := pair
        rw [act] at l r
        have order := forward _ _ _ act
        have left : Child op a i := ⟨a,b,act,Or.inl rfl⟩
        have right : Child op b i := ⟨a,b,act,Or.inr rfl⟩
        have aEq := ih a.val (by omega) a rfl (sub.head left)
        have bEq := ih b.val (by omega) b rfl (sub.head right)
        rw [l,r]
        change merge i (v a) (v b)=merge i (u a) (u b)
        rw [aEq,bEq]
  exact aux pivot.val pivot rfl .refl

theorem eval_outside {leaf : Fin N→ Bool→ State w} {merge : Fin N→ State w→ State w→ State w}
    {x y : X→ Bool} {v u : Fin N→ State w} {pivot : Fin N}
    (forward : Forward op) (once : UsedOnce op)
    (first : Evaluates op leaf merge x v) (second : Evaluates op leaf merge y u)
    (eqPivot : v pivot=u pivot)
    (agree : ∀ j a, op j=Sum.inl a → ¬ Below op j pivot → x a=y a) :
    ∀ j, ¬ Below op j pivot → v j=u j := by
  have aux (n : ℕ) : ∀ i : Fin N, i.val=n → ¬ Below op i pivot → v i=u i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i eq outside
      have l := first i
      have r := second i
      cases act : op i with
      | inl a =>
        rw [act] at l r
        rw [l,r]
        change leaf i (x a)=leaf i (y a)
        rw [agree i a act outside]
      | inr pair =>
        obtain ⟨a,b⟩ := pair
        rw [act] at l r
        have order := forward _ _ _ act
        have prove (j : Fin N) (step : j.val<n) (edge : Child op j i) : v j=u j := by
          by_cases sub : Below op j pivot
          · exact (across once edge sub outside).symm ▸ eqPivot
          · exact ih j.val step j rfl sub
        have aEq := prove a (by omega) ⟨a,b,act,Or.inl rfl⟩
        have bEq := prove b (by omega) ⟨a,b,act,Or.inr rfl⟩
        rw [l,r]
        change merge i (v a) (v b)=merge i (u a) (u b)
        rw [aEq,bEq]
  intro j
  exact aux j.val j rfl

theorem below_le {a b : Fin N} (forward : Forward op) (path : Below op a b) :
    a.val≤b.val := by
  induction path with
  | refl => exact le_rfl
  | tail _ edge ih => exact ih.trans (child_lt forward edge).le

theorem root_summary {leaf : Fin N→ Bool→ State w} {merge : Fin N→ State w→ State w→ State w}
    {x y : X→ Bool} {v u : Fin N→ State w} {pivot : Fin N}
    (forward : Forward op) (once : UsedOnce op) (positive : 0<N)
    (first : Evaluates op leaf merge x v) (second : Evaluates op leaf merge y u)
    (eqPivot : v pivot=u pivot)
    (agree : ∀ j a, op j=Sum.inl a → ¬ Below op j pivot → x a=y a) :
    v (root positive)=u (root positive) := by
  by_cases eq : root positive=pivot
  · rwa [eq]
  · apply eval_outside forward once first second eqPivot agree
    intro path
    apply eq
    apply Fin.ext
    have lr := below_le forward path
    have rn := root_index positive
    have pn := pivot.isLt
    omega

end PEqualNP.Outside.L_lib_2794

namespace PEqualNP.Outside.L_lib_2794

variable {X : Type} {N m K : ℕ}

noncomputable def extras [Fintype X] (op : Op X N) : Finset X := by
  classical
  exact Finset.univ.filter fun x => 1<(occurrences op x).card

theorem extras_mem [Fintype X] (op : Op X N) (v : X) :
    v ∈ extras op ↔ 1<(occurrences op v).card := by
  simp [extras]

theorem leaf_sum [Fintype X] (op : Op X N) :
    (∑ x : X, (occurrences op x).card)=(leaves op).card := by
  classical
  simp only [occurrences,leaves,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases op i <;> simp [eq_comm]

theorem enough_extras [Fintype X] (op : Op X N)
    (all : ∀ x, 1≤(occurrences op x).card) :
    Fintype.card X+(extras op).card ≤ (leaves op).card := by
  classical
  calc
    _ = ∑ x : X, (1 + if x∈extras op then 1 else 0) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      congr 1
      symm
      simp [extras]
    _ ≤ ∑ x : X, (occurrences op x).card := by
      apply Finset.sum_le_sum
      intro x _
      by_cases h : x∈extras op
      · have many := (extras_mem _ _).mp h
        simp only [h,ite_true]
        omega
      · simpa only [h,ite_false,add_zero] using all x
    _ = _ := leaf_sum op

noncomputable def bad (op : Op (Input m) N) : Finset (Vertex m) := by
  classical
  exact Finset.univ.filter fun v => 1<(occurrences op (false,v)).card

def firstBank (m : ℕ) : Vertex m ↪ Input m :=
  ⟨fun v => (false,v),fun _ _ h => congrArg Prod.snd h⟩

theorem bad_card (op : Op (Input m) N) (all : ∀ x, 1≤(occurrences op x).card)
    (budget : (leaves op).card≤2*m^2+K) : (bad op).card≤K := by
  classical
  have more := enough_extras op all
  have card : Fintype.card (Input m) = 2*m^2 := by
    simp [Input,Vertex,pow_two]
  rw [card] at more
  have into : (bad op).map (firstBank m) ⊆ extras op := by
    intro x mem
    obtain ⟨v,inBad,rfl⟩ := Finset.mem_map.mp mem
    apply (extras_mem op _).mpr
    change 1 < (occurrences op (false,v)).card
    simpa [bad] using inBad
  have le := Finset.card_le_card into
  rw [Finset.card_map] at le
  omega

theorem unique_good (op : Op (Input m) N) (all : ∀ x, 1≤(occurrences op x).card)
    {v : Vertex m} (fresh : v∉bad op) :
    ∃! i, op i=Sum.inl (false,v) := by
  have no : ¬1<(occurrences op (false,v)).card := by simpa [bad] using fresh
  have some := all (false,v)
  have count : (occurrences op (false,v)).card=1 := by omega
  simpa only [occurs_iff] using Finset.card_eq_one_iff_existsUnique.mp count

noncomputable def chosenSide (op : Op (Input m) N) (pivot : Fin N) (v : Vertex m) : Bool := by
  classical
  exact decide (∃ j, op j=Sum.inl (false,v) ∧ Below op j pivot)

theorem side_true {op : Op (Input m) N} {pivot : Fin N} {v : Vertex m} :
    chosenSide op pivot v=true ↔ ∃ j, op j=Sum.inl (false,v) ∧ Below op j pivot := by
  simp [chosenSide]

theorem side_false {op : Op (Input m) N} {pivot : Fin N} {v : Vertex m} :
    chosenSide op pivot v=false ↔ ∀ j, op j=Sum.inl (false,v) → ¬ Below op j pivot := by
  simp [chosenSide]

theorem side_true_unique {op : Op (Input m) N} {pivot : Fin N} {v : Vertex m}
    (unique : ∃! i, op i=Sum.inl (false,v))
    (side : chosenSide op pivot v=true) :
    ∀ j, op j=Sum.inl (false,v) → Below op j pivot := by
  obtain ⟨i,atI,uniq⟩ := unique
  obtain ⟨p,atP,below⟩ := side_true.mp side
  intro j read
  have eq := (uniq j read).trans (uniq p atP).symm
  exact eq ▸ below

theorem balanced_bank {op : Op (Input m) N} (forward : Forward op) (once : UsedOnce op)
    (positive : 0<N) (all : ∀ x, 1≤(occurrences op x).card)
    (M : Finset (Vertex m)) (heavy : 2≤M.card) :
    ∃ pivot : Fin N,
      M.card≤3*(M.filter (fun v => chosenSide op pivot v=false)).card ∧
      M.card≤3*(M.filter (fun v => chosenSide op pivot v=true)).card := by
  classical
  let emb := firstBank m
  have present (v : Input m) (_ : v∈M.map emb) : ∃ i, op i=Sum.inl v := by
    obtain ⟨i,mem⟩ := Finset.card_pos.mp (all v)
    exact ⟨i,(occurs_iff _ _ _).mp mem⟩
  have big : 2≤(M.map emb).card := by simpa using heavy
  obtain ⟨pivot,first,second⟩ := balanced forward once positive (M.map emb) big present
  let T := M.filter (fun v => chosenSide op pivot v=true)
  have partition : T.map emb=marks op (M.map emb) pivot := by
    ext x
    constructor
    · intro h
      obtain ⟨v, mem, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨inM, yes⟩ := Finset.mem_filter.mp mem
      exact mark_mem.mpr ⟨Finset.mem_map.mpr ⟨v,inM,rfl⟩,side_true.mp yes⟩
    · intro h
      obtain ⟨hx,below⟩ := mark_mem.mp h
      obtain ⟨v,inM,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨inM,side_true.mpr below⟩,rfl⟩
  have equal := congrArg Finset.card partition
  rw [Finset.card_map] at equal first second
  have lower : M.card ≤ 3*T.card := by rw [equal]; exact first
  have upper : 3*T.card ≤ 2*M.card := by rw [equal]; exact second
  have compl : M.filter (fun v => chosenSide op pivot v=false)=M\T := by
    ext x
    cases e : chosenSide op pivot x <;> simp [T,e]
  refine ⟨pivot,?_,lower⟩
  rw [compl,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have le : T.card ≤ M.card := Finset.card_le_card (Finset.filter_subset _ _)
  change M.card ≤ 3*(M.card-T.card)
  omega

theorem reject_zero {m : ℕ} (hm : 2 ≤ m) : ¬Accept (m:=m) (fun _ => false) := by
  rintro ⟨b,property⟩
  let z : Fin m := ⟨0,by omega⟩
  let o : Fin m := ⟨1,by omega⟩
  have edge : Adj (z,z) (z,o) := Or.inl ⟨rfl,rfl⟩
  have nowhere := property _ _ edge
  simp at nowhere

theorem positive_width {m N w : ℕ} {op : Op (Input m) N} (hm : 2 ≤ m) (positive : 0<N)
    (correct : Correct Accept op w) : 1≤w := by
  obtain ⟨leaf,merge,out,code⟩ := correct
  obtain ⟨yes,_,yesSpec⟩ := code (fun _ => true)
  obtain ⟨no,_,noSpec⟩ := code (fun _ => false)
  by_contra! small
  have zero : w=0 := by omega
  subst w
  have yesOut := (yesSpec (root positive) (root_index positive)).mpr ⟨false,fun _ _ _ => Or.inl rfl⟩
  have atRoot : yes (root positive)=no (root positive) := by
    apply Fin.ext
    have a := (yes (root positive)).isLt
    have b := (no (root positive)).isLt
    change _ < 1 at a b
    omega
  rw [atRoot] at yesOut
  exact reject_zero hm ((noSpec (root positive) (root_index positive)).mp yesOut)

end PEqualNP.Outside.L_lib_2794

namespace PEqualNP.Outside.L_lib_2794.GridLower

open scoped BigOperators

abbrev V (m : ℕ) := Fin m × Fin m

def Adj {m : ℕ} (a b : V m) : Prop :=
  (a.1=b.1 ∧ a.2.val+1=b.2.val) ∨ (a.2=b.2 ∧ a.1.val+1=b.1.val)

structure Patch (m k : ℕ) where
  row : ℕ
  col : ℕ
  rowFit : row+k≤m
  colFit : col+k≤m

variable {m k K : ℕ}

def Patch.point (P : Patch m k) (i j : Fin k) : V m :=
  (⟨P.row+i.val,by have := i.isLt; have := P.rowFit; omega⟩,
    ⟨P.col+j.val,by have := j.isLt; have := P.colFit; omega⟩)

def Patch.emb (P : Patch m k) : V k ↪ V m := by
  refine ⟨fun z => P.point z.1 z.2,?_⟩
  intro a b eq
  apply Prod.ext
  · apply Fin.ext
    have e := congrArg (fun z : V m => z.1.val) eq
    change P.row+a.1.val=P.row+b.1.val at e
    omega
  · apply Fin.ext
    have e := congrArg (fun z : V m => z.2.val) eq
    change P.col+a.2.val=P.col+b.2.val at e
    omega

def dirty (P : Patch m k) (bad : Finset (V m)) : Finset (V k) :=
  Finset.univ.filter (fun z => P.emb z ∈ bad)

def cleanRows (P : Patch m k) (bad : Finset (V m)) : Finset (Fin k) :=
  Finset.univ \ (dirty P bad).image Prod.fst

def cleanCols (P : Patch m k) (bad : Finset (V m)) : Finset (Fin k) :=
  Finset.univ \ (dirty P bad).image Prod.snd

theorem clean_row (P : Patch m k) (bad : Finset (V m)) {i : Fin k}
    (hi : i ∈ cleanRows P bad) (j : Fin k) : P.point i j ∉ bad := by
  intro h
  exact (Finset.mem_sdiff.mp hi).2
    (Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)

theorem clean_col (P : Patch m k) (bad : Finset (V m)) {j : Fin k}
    (hj : j ∈ cleanCols P bad) (i : Fin k) : P.point i j ∉ bad := by
  intro h
  exact (Finset.mem_sdiff.mp hj).2
    (Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)

def marked (P : Patch m k) (bad : Finset (V m)) : Finset (V m) :=
  ((cleanRows P bad) ×ˢ (cleanCols P bad)).map P.emb

theorem marked_card (P : Patch m k) (bad : Finset (V m)) :
    (marked P bad).card = (cleanRows P bad).card * (cleanCols P bad).card := by
  simp [marked]

theorem marked_clean (P : Patch m k) (bad : Finset (V m)) {z : V m}
    (hz : z ∈ marked P bad) : z ∉ bad := by
  obtain ⟨⟨i,j⟩,h,rfl⟩ := Finset.mem_map.mp hz
  exact clean_row P bad (Finset.mem_product.mp h).1 j

private def fullPatch (m k : ℕ) (b : V (m/k)) : Patch m k where
  row := b.1.val*k
  col := b.2.val*k
  rowFit := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right k b.1.isLt).trans (Nat.div_mul_le_self m k)
  colFit := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right k b.2.isLt).trans (Nat.div_mul_le_self m k)

private theorem point_block (hk : 0<k) (b : V (m/k)) (z : V k) :
    ((fullPatch m k b).emb z).1.val/k = b.1.val ∧
      ((fullPatch m k b).emb z).2.val/k = b.2.val := by
  constructor
  · change (b.1.val*k+z.1.val)/k=b.1.val
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt z.1.isLt,Nat.zero_add]
  · change (b.2.val*k+z.2.val)/k=b.2.val
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt z.2.isLt,Nat.zero_add]

private theorem block_budget (hm : 0<m) (hk : 0<k) (budget : 4*k*(m+K)≤m^2) :
    k≤m ∧ 2*K ≤ k*((m/k)*(m/k)) := by
  have small : 4*k≤m := by
    apply Nat.le_of_mul_le_mul_right (c := m) _ hm
    calc
      (4*k)*m ≤ (4*k)*(m+K) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ m^2 := budget
      _ = m*m := by ring
  refine ⟨by omega,?_⟩
  have cover : 3*m ≤ 4*((m/k)*k) := by
    have e := Nat.mod_add_div' m k
    have r := Nat.mod_lt m hk
    omega
  have squared : 9*m^2 ≤ 16*((m/k)*k)^2 := by
    calc
      9*m^2 = (3*m)^2 := by ring
      _ ≤ (4*((m/k)*k))^2 := Nat.pow_le_pow_left cover 2
      _ = 16*((m/k)*k)^2 := by ring
  have enough : m^2 ≤ 2*((m/k)*k)^2 := by omega
  apply Nat.le_of_mul_le_mul_right (c := 2*k) _ (by omega)
  calc
    (2*K)*(2*k) = 4*k*K := by ring
    _ ≤ 4*k*(m+K) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ m^2 := budget
    _ ≤ 2*((m/k)*k)^2 := enough
    _ = k*((m/k)*(m/k))*(2*k) := by ring

theorem clean_patch (hm : 0<m) (bad : Finset (V m)) (badCount : bad.card≤K)
    (hk : 0<k) (budget : 4*k*(m+K)≤m^2) :
    ∃ P : Patch m k, k ≤ 2*(cleanRows P bad).card ∧ k ≤ 2*(cleanCols P bad).card := by
  classical
  let d := m/k
  have bounds := block_budget hm hk budget
  have hd : 0<d := Nat.div_pos bounds.1 hk
  let D (b : V d) := (dirty (fullPatch m k b) bad).map (fullPatch m k b).emb
  have sums : (∑ b : V d, (dirty (fullPatch m k b) bad).card) ≤ K := by
    have distinct : ((Finset.univ : Finset (V d)) : Set (V d)).PairwiseDisjoint D := by
      intro a _ b _ ne
      apply Finset.disjoint_left.mpr
      intro z za zb
      obtain ⟨x,_,ea⟩ := Finset.mem_map.mp za
      obtain ⟨y,_,eb⟩ := Finset.mem_map.mp zb
      have ha := point_block hk a x
      have hb := point_block hk b y
      rw [ea] at ha
      rw [eb] at hb
      exact ne (Prod.ext (Fin.ext (ha.1.symm.trans hb.1)) (Fin.ext (ha.2.symm.trans hb.2)))
    have sub : (Finset.univ.biUnion D) ⊆ bad := by
      intro z hz
      obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hb
      exact (Finset.mem_filter.mp hx).2
    have cardSum := (Finset.card_le_card sub).trans badCount
    rw [Finset.card_biUnion distinct] at cardSum
    simpa [D] using cardSum
  have good : ∃ b : V d, 2*(dirty (fullPatch m k b) bad).card ≤ k := by
    by_contra no
    have lt (b : V d) : k < 2*(dirty (fullPatch m k b) bad).card :=
      Nat.lt_of_not_ge (fun h => no ⟨b,h⟩)
    have ne : (Finset.univ : Finset (V d)).Nonempty :=
      ⟨(⟨0,hd⟩,⟨0,hd⟩),Finset.mem_univ _⟩
    have sumLt := Finset.sum_lt_sum_of_nonempty ne (fun b _ => lt b)
    rw [← Finset.mul_sum] at sumLt
    have cardLeft : (∑ _ : V d, k) = k*(d*d) := by simp [Nat.mul_comm]
    rw [cardLeft] at sumLt
    exact (Nat.not_lt_of_ge (bounds.2.trans' (Nat.mul_le_mul_left 2 sums))) sumLt
  obtain ⟨b,cap⟩ := good
  let P := fullPatch m k b
  have rows := Finset.card_sdiff_add_card_eq_card (s := (dirty P bad).image Prod.fst)
    (Finset.subset_univ _)
  have cols := Finset.card_sdiff_add_card_eq_card (s := (dirty P bad).image Prod.snd)
    (Finset.subset_univ _)
  have bR : ((dirty P bad).image Prod.fst).card ≤ (dirty P bad).card := Finset.card_image_le
  have bC : ((dirty P bad).image Prod.snd).card ≤ (dirty P bad).card := Finset.card_image_le
  change (cleanRows P bad).card + _ = _ at rows
  change (cleanCols P bad).card + _ = _ at cols
  rw [Finset.card_univ,Fintype.card_fin] at rows cols
  change 2*(dirty P bad).card ≤ k at cap
  exact ⟨P,by omega,by omega⟩

def IsSeparated (J : Finset (V m × V m)) : Prop :=
  ∀ e ∈ J, ∀ f ∈ J, e≠f → ∀ a b, (a=e.1 ∨ a=e.2) → (b=f.1 ∨ b=f.2) →
    a≠b ∧ ¬Adj a b ∧ ¬Adj b a

private theorem transition (f : Fin k → Bool) {u v : Fin k} (different : f u ≠ f v) :
    ∃ e : V k, e.1.val+1=e.2.val ∧ f e.1≠f e.2 := by
  classical
  by_contra none
  cases k with
  | zero => exact Fin.elim0 u
  | succ k =>
    have all : ∀ i : Fin (k+1), f i = f 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ j hj =>
        have e : f j.castSucc = f j.succ := by
          by_contra no
          exact none ⟨(j.castSucc,j.succ),rfl,no⟩
        exact e.symm.trans hj
    exact different ((all u).trans (all v).symm)

private theorem parity_lines (T : Finset (Fin k)) :
    ∃ S ⊆ T, T.card≤2*S.card ∧ ∀ i∈S, ∀ j∈S, i.val % 2=j.val % 2 := by
  let even := T.filter (fun i => i.val % 2 = 0)
  let odd := T.filter (fun i => ¬ i.val % 2 = 0)
  have total : even.card+odd.card=T.card :=
    Finset.card_filter_add_card_filter_not (fun i : Fin k => i.val % 2 = 0)
  by_cases h : odd.card≤even.card
  · refine ⟨even,Finset.filter_subset _ _,by omega,?_⟩
    intro i hi j hj
    exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  · refine ⟨odd,Finset.filter_subset _ _,by omega,?_⟩
    intro i hi j hj
    have a := (Finset.mem_filter.mp hi).2
    have b := (Finset.mem_filter.mp hj).2
    omega

private def along (P : Patch m k) (isRow : Bool) (i j : Fin k) : V m :=
  if isRow then P.point i j else P.point j i

private theorem along_adj (P : Patch m k) (isRow : Bool) (i : Fin k) {a b : Fin k}
    (step : a.val+1=b.val) : Adj (along P isRow i a) (along P isRow i b) := by
  cases isRow
  · exact Or.inr ⟨rfl,by change P.row+a.val+1=P.row+b.val; omega⟩
  · exact Or.inl ⟨rfl,by change P.col+a.val+1=P.col+b.val; omega⟩

private theorem far_lines (P : Patch m k) (isRow : Bool) {i j : Fin k} (different : i≠j)
    (sameParity : i.val % 2=j.val % 2) (a b : Fin k) :
    along P isRow i a ≠ along P isRow j b ∧
      ¬Adj (along P isRow i a) (along P isRow j b) ∧
      ¬Adj (along P isRow j b) (along P isRow i a) := by
  have ne : i.val≠j.val := fun e => different (Fin.ext e)
  cases isRow <;> simp [along,Adj,Patch.point,Fin.ext_iff] <;> omega

private theorem line_matching (P : Patch m k) (bad : Finset (V m)) (side : V m → Bool)
    (isRow : Bool) (T : Finset (Fin k))
    (clean : ∀ i∈T, ∀ j, along P isRow i j ∉ bad)
    (cross : ∀ i∈T, ∃ e : V k, e.1.val+1=e.2.val ∧
      side (along P isRow i e.1) ≠ side (along P isRow i e.2)) :
    ∃ J : Finset (V m × V m), T.card ≤ 2*J.card ∧
      (∀ e∈J, Adj e.1 e.2 ∧ e.1∉bad ∧ e.2∉bad ∧ side e.1≠side e.2) ∧ IsSeparated J := by
  classical
  obtain ⟨S,sub,cap,parity⟩ := parity_lines T
  let localPair (i : S) : V k := Classical.choose (cross i.val (sub i.property))
  have localSpec (i : S) : (localPair i).1.val+1=(localPair i).2.val ∧
      side (along P isRow i.val (localPair i).1) ≠ side (along P isRow i.val (localPair i).2) :=
    Classical.choose_spec (cross i.val (sub i.property))
  let pick (i : S) : V m × V m :=
    (along P isRow i.val (localPair i).1,along P isRow i.val (localPair i).2)
  have separated (i j : S) (different : i.val≠j.val) (a b : Fin k) :=
    far_lines P isRow different (parity i.val i.property j.val j.property) a b
  have injective : Function.Injective pick := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    exact (separated i j ne (localPair i).1 (localPair j).1).1 (congrArg Prod.fst eq)
  let J := (Finset.univ : Finset ↥S).map ⟨pick,injective⟩
  have size : J.card = S.card := by simp [J]
  refine ⟨J,by rw [size]; exact cap,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact ⟨along_adj P isRow i.val (localSpec i).1,
      clean i.val (sub i.property) _,clean i.val (sub i.property) _,(localSpec i).2⟩
  · intro e he f hf ne a b aEnd bEnd
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hf
    have different : i.val≠j.val := fun eq => ne (congrArg pick (Subtype.ext eq))
    rcases aEnd with rfl | rfl <;> rcases bEnd with rfl | rfl <;> exact separated i j different _ _

theorem induced_cut (P : Patch m k) (bad : Finset (V m))
    (hRows : k ≤ 2*(cleanRows P bad).card) (hCols : k ≤ 2*(cleanCols P bad).card)
    (side : V m → Bool)
    (balanceFalse : (marked P bad).card ≤ 3*((marked P bad).filter (fun z => side z=false)).card)
    (balanceTrue : (marked P bad).card ≤ 3*((marked P bad).filter (fun z => side z=true)).card) :
    ∃ J : Finset (V m × V m), k ≤ 12*J.card ∧
      (∀ e∈J, Adj e.1 e.2 ∧ e.1∉bad ∧ e.2∉bad ∧ side e.1≠side e.2) ∧ IsSeparated J := by
  classical
  let R := cleanRows P bad
  let C := cleanCols P bad
  let mix (i : Fin k) := (∃ j∈C, side (P.point i j)=false) ∧ (∃ j∈C, side (P.point i j)=true)
  let T := R.filter mix
  have markedSize : (marked P bad).card = R.card*C.card := marked_card P bad
  change k≤2*R.card at hRows
  change k≤2*C.card at hCols
  by_cases many : R.card≤3*T.card
  · have clean : ∀ i∈T, ∀ j, along P true i j ∉ bad :=
      fun i hi j => clean_row P bad (Finset.mem_filter.mp hi).1 j
    have cross : ∀ i∈T, ∃ e : V k, e.1.val+1=e.2.val ∧
        side (along P true i e.1) ≠ side (along P true i e.2) := by
      intro i hi
      obtain ⟨⟨a,_,ha⟩,⟨b,_,hb⟩⟩ := (Finset.mem_filter.mp hi).2
      exact transition (fun j => side (P.point i j))
        (fun h => Bool.false_ne_true (ha.symm.trans (h.trans hb)))
    obtain ⟨J,bound,edges,sep⟩ := line_matching P bad side true T clean cross
    exact ⟨J,by omega,edges,sep⟩
  · have colsPos : 0<C.card := by
      have r : R.card≤k := by simpa using Finset.card_le_univ R
      omega
    have pure (c : Bool)
        (bal : (marked P bad).card ≤ 3*((marked P bad).filter (fun z => side z=c)).card) :
        ∃ i∈R, ∀ j∈C, side (P.point i j)=c := by
      by_contra none
      have contrary (i : Fin k) (hi : i∈R) : ∃ j∈C, side (P.point i j)≠c := by
        by_contra no
        apply none
        refine ⟨i,hi,fun j hj => ?_⟩
        by_contra diff
        exact no ⟨j,hj,diff⟩
      have sub : (marked P bad).filter (fun z => side z=c) ⊆ (T ×ˢ C).map P.emb := by
        intro z hz
        obtain ⟨orig,hit⟩ := Finset.mem_filter.mp hz
        obtain ⟨⟨i,j⟩,member,rfl⟩ := Finset.mem_map.mp orig
        obtain ⟨hi,hj⟩ := Finset.mem_product.mp member
        obtain ⟨b,hb,opp⟩ := contrary i hi
        refine Finset.mem_map.mpr ⟨(i,j),Finset.mem_product.mpr ⟨?_,hj⟩,rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨hi,?_⟩
        change side (P.point i j)=c at hit
        change (∃ t∈C, side (P.point i t)=false) ∧ (∃ t∈C, side (P.point i t)=true)
        cases c
        · refine ⟨⟨j,hj,hit⟩,b,hb,?_⟩
          cases he : side (P.point i b) with
          | false => exact (opp he).elim
          | true => rfl
        · refine ⟨⟨b,hb,?_⟩,j,hj,hit⟩
          cases he : side (P.point i b) with
          | false => rfl
          | true => exact (opp he).elim
      have hc := Finset.card_le_card sub
      rw [Finset.card_map,Finset.card_product] at hc
      rw [markedSize] at bal
      have small : R.card*C.card ≤ (3*T.card)*C.card := by
        rw [Nat.mul_assoc]
        exact bal.trans (Nat.mul_le_mul_left 3 hc)
      exact many (Nat.le_of_mul_le_mul_right small colsPos)
    obtain ⟨a,_,ha⟩ := pure false balanceFalse
    obtain ⟨b,_,hb⟩ := pure true balanceTrue
    have clean : ∀ i∈C, ∀ j, along P false i j ∉ bad :=
      fun i hi j => clean_col P bad hi j
    have cross : ∀ i∈C, ∃ e : V k, e.1.val+1=e.2.val ∧
        side (along P false i e.1) ≠ side (along P false i e.2) := by
      intro i hi
      exact transition (fun j => side (P.point j i))
        (fun h => Bool.false_ne_true ((ha i hi).symm.trans (h.trans (hb i hi))))
    obtain ⟨J,bound,edges,sep⟩ := line_matching P bad side false C clean cross
    exact ⟨J,by omega,edges,sep⟩

end PEqualNP.Outside.L_lib_2794.GridLower

namespace PEqualNP.Outside.L_lib_2794

variable {m N w : ℕ}

private def insideEnd (side : Vertex m → Bool) (e : Vertex m × Vertex m) : Vertex m :=
  if side e.1 then e.1 else e.2

private def outsideEnd (side : Vertex m → Bool) (e : Vertex m × Vertex m) : Vertex m :=
  if side e.1 then e.2 else e.1

private theorem orientation (side : Vertex m → Bool) (e : Vertex m × Vertex m) :
    (insideEnd side e = e.1 ∧ outsideEnd side e = e.2) ∨
    (insideEnd side e = e.2 ∧ outsideEnd side e = e.1) := by
  cases h : side e.1 <;> simp [insideEnd,outsideEnd,h]

private theorem end_sides (side : Vertex m → Bool) (e : Vertex m × Vertex m)
    (cross : side e.1 ≠ side e.2) :
    side (insideEnd side e)=true ∧ side (outsideEnd side e)=false := by
  cases a : side e.1 <;> cases b : side e.2 <;> simp [a,b,insideEnd,outsideEnd] at cross ⊢

private theorem no_loop (v : Vertex m) : ¬ Adj v v := by
  intro edge
  rcases edge with ⟨_,e⟩ | ⟨_,e⟩ <;> omega

private theorem bools_eq {a b : Bool} (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b <;> simp_all

private noncomputable def assignment {J : Type} (inside outside : J → Vertex m)
    (left right : J → Bool) (x : Input m) : Bool := by
  classical
  exact if x.1 then false else
    decide ((∀ e, x.2=inside e → left e=true) ∧ (∀ e, x.2=outside e → right e=true))

private theorem active {J : Type} (inside outside : J → Vertex m)
    (left right : J → Bool) (v : Vertex m) :
    assignment inside outside left right (false,v)=true ↔
      (∀ e, v=inside e → left e=true) ∧ (∀ e, v=outside e → right e=true) := by
  simp [assignment]

private theorem inactive {J : Type} (inside outside : J → Vertex m)
    (left right : J → Bool) (v : Vertex m) :
    assignment inside outside left right (true,v)=false := by
  simp [assignment]

private theorem assignment_congr {J : Type} {inside outside : J → Vertex m}
    {left nextLeft right nextRight : J → Bool} (v : Vertex m)
    (l : ∀ e, v=inside e → left e=nextLeft e) (r : ∀ e, v=outside e → right e=nextRight e) :
    assignment inside outside left right (false,v) =
      assignment inside outside nextLeft nextRight (false,v) := by
  apply bools_eq
  rw [active,active]
  exact and_congr (forall_congr' fun e => by
    constructor
    · intro h eq
      exact (l e eq).symm.trans (h eq)
    · intro h eq
      exact (l e eq).trans (h eq))
    (forall_congr' fun e => by
      constructor
      · intro h eq
        exact (r e eq).symm.trans (h eq)
      · intro h eq
        exact (r e eq).trans (h eq))

private theorem assigned_inside {J : Type} {inside outside : J → Vertex m}
    (inj : Function.Injective inside) (sep : ∀ i j, inside i ≠ outside j)
    (left right : J → Bool) (i : J) :
    assignment inside outside left right (false,inside i)=left i := by
  apply bools_eq
  rw [active]
  exact ⟨fun h => h.1 _ rfl,fun h => ⟨fun j e => (inj e) ▸ h,
    fun j e => (sep i j e).elim⟩⟩

private theorem assigned_outside {J : Type} {inside outside : J → Vertex m}
    (inj : Function.Injective outside) (sep : ∀ i j, inside i ≠ outside j)
    (left right : J → Bool) (i : J) :
    assignment inside outside left right (false,outside i)=right i := by
  apply bools_eq
  rw [active]
  exact ⟨fun h => h.2 _ rfl,fun h => ⟨fun j e => (sep j i e.symm).elim,
    fun j e => (inj e) ▸ h⟩⟩

theorem matching_width {op : Op (Input m) N} (hm : 2 ≤ m) (positive : 0 < N)
    (forward : Forward op) (once : UsedOnce op) (all : ∀ x, 1 ≤ (occurrences op x).card)
    (correct : Correct Accept op w) (pivot : Fin N) (J : Finset (Vertex m × Vertex m))
    (edges : ∀ e∈J, Adj e.1 e.2 ∧ e.1∉bad op ∧ e.2∉bad op ∧
      chosenSide op pivot e.1 ≠ chosenSide op pivot e.2)
    (separated : GridLower.IsSeparated J) : J.card ≤ w := by
  classical
  let s := chosenSide op pivot
  let inside (e : J) := insideEnd s e
  let outside (e : J) := outsideEnd s e
  have orient (e : J) :
      (inside e=e.val.1 ∧ outside e=e.val.2) ∨
      (inside e=e.val.2 ∧ outside e=e.val.1) := orientation s e
  have sides (e : J) : s (inside e)=true ∧ s (outside e)=false :=
    end_sides s e ((edges _ e.prop).2.2.2)
  have leftClean (e : J) : inside e∉bad op := by
    rcases orient e with ⟨a,_⟩|⟨a,_⟩
    · rw [a]; exact (edges _ e.prop).2.1
    · rw [a]; exact (edges _ e.prop).2.2.1
  have distinct (e f : J) (ne : e≠f) (v t : Vertex m)
      (vEnd : v=inside e ∨ v=outside e) (tEnd : t=inside f ∨ t=outside f) :
      v≠t ∧ ¬ Adj v t := by
    have which (i : J) (a : Vertex m) (endpt : a=inside i ∨ a=outside i) :
        a=i.val.1 ∨ a=i.val.2 := by
      rcases orient i with ⟨l,r⟩|⟨l,r⟩ <;> rcases endpt with rfl|rfl
      · exact Or.inl l
      · exact Or.inr r
      · exact Or.inr l
      · exact Or.inl r
    have apart := separated _ e.prop _ f.prop (fun eq => ne (Subtype.ext eq)) v t
      (which e v vEnd) (which f t tEnd)
    exact ⟨apart.1,apart.2.1⟩
  have leftInj : Function.Injective inside := by
    intro e f eq
    by_contra ne
    exact (distinct e f ne _ _ (Or.inl rfl) (Or.inl rfl)).1 eq
  have rightInj : Function.Injective outside := by
    intro e f eq
    by_contra ne
    exact (distinct e f ne _ _ (Or.inr rfl) (Or.inr rfl)).1 eq
  have opposite (e f : J) : inside e≠outside f := by
    intro eq
    have disagree := (sides e).1.symm.trans ((congrArg s eq).trans (sides f).2)
    contradiction
  let input := assignment inside outside
  have leftEval (a b : J → Bool) (e : J) : input a b (false,inside e)=a e :=
    assigned_inside leftInj opposite a b e
  have rightEval (a b : J → Bool) (e : J) : input a b (false,outside e)=b e :=
    assigned_outside rightInj opposite a b e
  have spec (a b : J → Bool) : Accept (input a b) ↔ ∀ e, a e=true ∨ b e=true := by
    constructor
    · rintro ⟨bank,allEdges⟩
      cases bank with
      | true =>
        exfalso
        apply reject_zero hm
        exact ⟨true,fun v t adj => by simpa only [input,inactive] using allEdges v t adj⟩
      | false =>
        intro e
        have cover := allEdges e.val.1 e.val.2 (edges _ e.prop).1
        rcases orient e with ⟨l,r⟩|⟨l,r⟩
        · rw [← l,← r,leftEval,rightEval] at cover
          exact cover
        · rw [← l,← r,leftEval,rightEval] at cover
          exact cover.symm
    · intro cover
      refine ⟨false,?_⟩
      intro v t adj
      by_contra! no
      have endpoint (v : Vertex m) (no : input a b (false,v)≠true) :
          ∃ e : J, v=inside e ∨ v=outside e := by
        by_contra missing
        apply no
        apply (active _ _ _ _ _).mpr
        exact ⟨fun e eq => (missing ⟨e,Or.inl eq⟩).elim,
          fun e eq => (missing ⟨e,Or.inr eq⟩).elim⟩
      obtain ⟨e,left⟩ := endpoint v no.1
      obtain ⟨f,right⟩ := endpoint t no.2
      have same : e=f := by
        by_contra ne
        exact (distinct e f ne v t left right).2 adj
      subst f
      rcases left with rfl|rfl <;> rcases right with rfl|rfl
      · exact no_loop _ adj
      · exact (cover e).elim (fun h => no.1 ((leftEval _ _ _).trans h))
          (fun h => no.2 ((rightEval _ _ _).trans h))
      · exact (cover e).elim (fun h => no.2 ((leftEval _ _ _).trans h))
          (fun h => no.1 ((rightEval _ _ _).trans h))
      · exact no_loop _ adj
  obtain ⟨leaf,merge,out,haveVal⟩ := correct
  choose value recurrence answer using haveVal
  let summary (a : J → Bool) := value (input a (fun _ => true)) pivot
  have stable (a b : J → Bool) : value (input a b) pivot=summary a := by
    apply eval_below forward (recurrence _) (recurrence _)
    rintro j ⟨bank,v⟩ read below
    cases bank with
    | true => simp only [input,inactive]
    | false =>
      apply assignment_congr v (fun _ _ => rfl)
      intro e eq
      subst v
      exact ((side_false.mp (sides e).2) j read below).elim
  have injective : Function.Injective summary := by
    intro a a' eq
    funext e
    let probe (i : J) : Bool := decide (i≠e)
    have atPivot : value (input a probe) pivot=value (input a' probe) pivot :=
      (stable a probe).trans (eq.trans (stable a' probe).symm)
    have agree : ∀ j x, op j=Sum.inl x → ¬ Below op j pivot →
        input a probe x=input a' probe x := by
      rintro j ⟨bank,v⟩ read outsideTree
      cases bank with
      | true => simp only [input,inactive]
      | false =>
        apply assignment_congr v _ (fun _ _ => rfl)
        intro i endpt
        subst v
        have unique := unique_good op all (leftClean i)
        exact (outsideTree (side_true_unique unique (sides i).1 j read)).elim
    have atRoot := root_summary forward once positive (recurrence _) (recurrence _) atPivot agree
    have testEq : Accept (input a probe) ↔ Accept (input a' probe) := by
      rw [← answer _ (root positive) (root_index positive),
        ← answer _ (root positive) (root_index positive),atRoot]
    rw [spec,spec] at testEq
    have reads (d : J → Bool) : (∀ i, d i=true ∨ probe i=true) ↔ d e=true := by
      refine ⟨fun h => (h e).resolve_right (by simp [probe]),?_⟩
      intro good i
      by_cases atE : i=e
      · exact Or.inl (atE.symm ▸ good)
      · exact Or.inr (by simp [probe,atE])
    exact bools_eq ((reads a).symm.trans (testEq.trans (reads a')))
  have bound := Fintype.card_le_of_injective summary injective
  have powers : (2:ℕ)^J.card ≤ 2^w := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin] using bound
  exact (Nat.pow_le_pow_iff_right (by decide : 2 ≤ 2)).mp powers

end PEqualNP.Outside.L_lib_2794

namespace PEqualNP.Outside.L_lib_2794

theorem grid_width_lower (m K : ℕ) (hm : 2 ≤ m) (w : ℕ)
    (works : Works m K w (2*m^2+K)) : Scale m K ≤ 104*w := by
  classical
  obtain ⟨N,positive,op,forward,once,budget,read,correct⟩ := works
  have all : ∀ x, 1 ≤ (occurrences op x).card := fun x => (read x).1
  have one := positive_width hm positive correct
  let d := m^2/(m+K)
  let k := d/4
  have dUpper : d < 4*(k+1) := by
    have rem := Nat.mod_lt d (by decide : 0 < 4)
    have q := Nat.div_add_mod d 4
    change 4*k + d % 4=d at q
    omega
  change 1+d ≤ 104*w
  by_cases enough : 4 ≤ k
  · have dFit : d*(m+K) ≤ m^2 := Nat.div_mul_le_self _ _
    have kFit : 4*k ≤ d := by
      rw [Nat.mul_comm 4 k]
      exact Nat.div_mul_le_self _ _
    have fit : 4*k*(m+K) ≤ m^2 := (Nat.mul_le_mul_right _ kFit).trans dFit
    obtain ⟨patch,rows,cols⟩ := GridLower.clean_patch (by omega : 0 < m) (bad op)
      (bad_card op all budget) (by omega : 0 < k) fit
    have rowMany : 2 ≤ (GridLower.cleanRows patch (bad op)).card := by omega
    have colMany : 2 ≤ (GridLower.cleanCols patch (bad op)).card := by omega
    have markedMany : 2 ≤ (GridLower.marked patch (bad op)).card := by
      rw [GridLower.marked_card]
      have prod := Nat.mul_le_mul rowMany colMany
      omega
    obtain ⟨pivot,balanceFalse,balanceTrue⟩ :=
      balanced_bank forward once positive all (GridLower.marked patch (bad op)) markedMany
    obtain ⟨J,large,edges,separated⟩ :=
      GridLower.induced_cut patch (bad op) rows cols (chosenSide op pivot) balanceFalse balanceTrue
    have width := matching_width hm positive forward once all correct pivot J edges separated
    omega
  · omega

end PEqualNP.Outside.L_lib_2794

namespace PEqualNP.Outside.L_lib_2794

theorem assemble
    (lower : ∀ m K : Nat, 2 ≤ m → ∀ w, Works m K w (2*m^2+K) → Scale m K ≤ 104*w)
    (upper : ∀ m K : Nat, 2 ≤ m → Works m K (6*Scale m K) 2)
    (full : ∀ m K : Nat, 2 ≤ m → 2*m^2 ≤ K → Works m K 2 2) :
(letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m K : Nat, 2 ≤ m →
  let V := Fin m × Fin m
  let X := Bool × V
  let adj := fun (v t : V) =>
    (v.1=t.1 ∧ v.2.val+1=t.2.val) ∨ (v.2=t.2 ∧ v.1.val+1=t.1.val)
  let accept := fun (x : X → Bool) =>
    ∃ b : Bool, ∀ v t : V, adj v t → x (b,v)=true ∨ x (b,t)=true
  let works := fun (w repeats : Nat) =>
    let Z := Fin (2^w)
    ∃ N : Nat, 0 < N ∧ ∃ op : Fin N → X ⊕ (Fin N × Fin N),
      (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
        (if i.val+1=N then 0 else 1)) ∧
      (Finset.univ.filter (fun j => ∃ v, op j = Sum.inl v)).card ≤ 2*m^2+K ∧
      (∀ v : X, let count := (Finset.univ.filter (fun j => op j = Sum.inl v)).card
                1 ≤ count ∧ count ≤ repeats) ∧
      ∃ (leaf : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ x : X → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = match op j with
            | Sum.inl v => leaf j (x v)
            | Sum.inr (a,b) => merge j (val a) (val b)) ∧
          ∀ j, j.val+1=N → (out (val j)=true ↔ accept x)
  let scale := 1+m^2/(m+K)
  (∀ w, works w (2*m^2+K) → scale ≤ 104*w) ∧
    works (6*scale) 2 ∧ (2*m^2 ≤ K → works 2 2)) := by
  dsimp only
  intro m K hm
  change (∀ w, Works m K w (2*m^2+K) → Scale m K ≤ 104*w) ∧
    Works m K (6*Scale m K) 2 ∧ (2*m^2 ≤ K → Works m K 2 2)
  exact ⟨lower m K hm,upper m K hm,full m K hm⟩

end PEqualNP.Outside.L_lib_2794

namespace PEqualNP.Outside.L_lib_2794.UpperTree

inductive Tree (X Z : Type)
  | leaf (label : X) (value : Bool → Z)
  | fork (left right : Tree X Z) (combine : Z → Z → Z)

namespace Tree

variable {X Z : Type}

abbrev LocalOp (X A : Type) := X ⊕ (A × A)

def nodes : Tree X Z → ℕ
  | .leaf _ _ => 1
  | .fork l r _ => nodes l+nodes r+1

abbrev Node : Tree X Z → Type
  | .leaf _ _ => Unit
  | .fork l r _ => (Node l ⊕ Node r) ⊕ Unit

def root : (t : Tree X Z) → Node t
  | .leaf _ _ => Unit.unit
  | .fork _ _ _ => .inr Unit.unit

private def unitPos : Unit ≃ Fin 1 where
  toFun := fun _ => 0
  invFun := fun _ => Unit.unit
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => Subsingleton.elim _ _

def pos : (t : Tree X Z) → Node t ≃ Fin (nodes t)
  | .leaf _ _ => unitPos
  | .fork l r _ =>
    (Equiv.sumCongr ((Equiv.sumCongr (pos l) (pos r)).trans finSumFinEquiv)
      unitPos).trans finSumFinEquiv

noncomputable abbrev nodeFintype : (t : Tree X Z) → Fintype (Node t)
  | .leaf _ _ => inferInstanceAs (Fintype Unit)
  | .fork l r _ =>
    letI := nodeFintype l
    letI := nodeFintype r
    inferInstanceAs (Fintype ((Node l ⊕ Node r) ⊕ Unit))

theorem pos_left (l r : Tree X Z) (f : Z→Z→Z) (i : Node l) :
    (pos (.fork l r f) (.inl (.inl i))).val = (pos l i).val := rfl

theorem pos_right (l r : Tree X Z) (f : Z→Z→Z) (i : Node r) :
    (pos (.fork l r f) (.inl (.inr i))).val = nodes l+(pos r i).val := rfl

theorem root_pos (t : Tree X Z) : (pos t (root t)).val+1=nodes t := by
  cases t <;> rfl

def relabel {A B : Type} (tag : A→B) : LocalOp X A→LocalOp X B
  | .inl x => .inl x
  | .inr (a,b) => .inr (tag a,tag b)

def op : (t : Tree X Z) → Node t → LocalOp X (Node t)
  | .leaf x _, _ => .inl x
  | .fork l _ _, .inl (.inl i) => relabel (fun j => .inl (.inl j)) (op l i)
  | .fork _ r _, .inl (.inr i) => relabel (fun j => .inl (.inr j)) (op r i)
  | .fork l r _, .inr _ => .inr (.inl (.inl (root l)),.inl (.inr (root r)))

theorem wellOrdered (t : Tree X Z) :
    ∀ i a b, op t i = .inr (a,b) →
      (pos t a).val < (pos t i).val ∧ (pos t b).val < (pos t i).val ∧ a≠b := by
  induction t with
  | leaf x f => intro i a b h; simp [op] at h
  | fork l r f hl hr =>
    rintro ((i|i)|i) a b h
    · cases e : op l i with
      | inl x => simp [op,e,relabel] at h
      | inr pair =>
        obtain ⟨c,d⟩ := pair
        simp only [op,e,relabel,Sum.inr.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨first,second,ne⟩ := hl i c d e
        exact ⟨first,second,
          fun h => ne (Sum.inl.inj (Sum.inl.inj h))⟩
    · cases e : op r i with
      | inl x => simp [op,e,relabel] at h
      | inr pair =>
        obtain ⟨c,d⟩ := pair
        simp only [op,e,relabel,Sum.inr.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨first,second,ne⟩ := hr i c d e
        exact ⟨Nat.add_lt_add_left first (nodes l),Nat.add_lt_add_left second (nodes l),
          fun h => ne (Sum.inr.inj (Sum.inl.inj h))⟩
    · cases i
      simp only [op,Sum.inr.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have first := (pos l (root l)).isLt
      have second := (pos r (root r)).isLt
      refine ⟨?_,?_,by simp⟩
      · change (pos l (root l)).val < nodes l + nodes r
        omega
      · change nodes l + (pos r (root r)).val < nodes l + nodes r
        omega

def child {A : Type} (o : LocalOp X A) (a : A) : Prop :=
  match o with
  | .inl _ => False
  | .inr (l,r) => a=l ∨ a=r

theorem child_iff {A : Type} (o : LocalOp X A) (a : A) :
    child o a ↔ ∃ l r, o=.inr (l,r) ∧ (a=l ∨ a=r) := by
  rcases o with _|⟨_,_⟩ <;> simp [child]

private theorem child_map {A B : Type} {tag : A→B} (one : Function.Injective tag)
    (o : LocalOp X A) (a : A) : child (relabel tag o) (tag a) ↔ child o a := by
  cases o <;> simp [child,relabel,one.eq_iff]

private theorem child_disjoint {A B : Type} (tag : A→B) (o : LocalOp X A) (b : B)
    (off : ∀ a, b≠tag a) : ¬ child (relabel tag o) b := by
  cases o <;> simp [child,relabel,off]

def parent : (t : Tree X Z) → Node t → Option (Node t)
  | .leaf _ _, _ => none
  | .fork l _ _, .inl (.inl i) =>
    some ((parent l i).elim (.inr Unit.unit) (fun j => .inl (.inl j)))
  | .fork _ r _, .inl (.inr i) =>
    some ((parent r i).elim (.inr Unit.unit) (fun j => .inl (.inr j)))
  | .fork _ _ _, .inr _ => none

theorem parent_none (t : Tree X Z) (i : Node t) : parent t i=none ↔ i=root t := by
  cases t with
  | leaf => cases i; simp [parent,root]
  | fork =>
    rcases i with (i|i)|i
    · simp [parent,root]
    · simp [parent,root]
    · cases i; simp [parent,root]

theorem parent_spec (t : Tree X Z) :
    ∀ i j, child (op t j) i ↔ parent t i=some j := by
  induction t with
  | leaf x f => intro i j; simp [op,child,parent]
  | fork l r f hl hr =>
    rintro ((i|i)|i) ((j|j)|j)
    · rw [op,child_map (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)),hl]
      cases eq : parent l i <;> simp [parent,eq]
    · have no : ¬ child (op (.fork l r f) (.inl (.inr j))) (.inl (.inl i)) :=
        child_disjoint (fun v => Sum.inl (Sum.inr v)) (op r j) _ (by simp)
      rw [iff_false_intro no]
      cases eq : parent l i <;> simp [parent,eq]
    · cases j
      simp only [op,child,Sum.inl.injEq,reduceCtorEq,or_false,parent,Option.some.injEq]
      rw [← parent_none]
      cases parent l i <;> simp
    · have no : ¬ child (op (.fork l r f) (.inl (.inl j))) (.inl (.inr i)) :=
        child_disjoint (fun v => Sum.inl (Sum.inl v)) (op l j) _ (by simp)
      rw [iff_false_intro no]
      cases eq : parent r i <;> simp [parent,eq]
    · rw [op,child_map (fun _ _ h => Sum.inr.inj (Sum.inl.inj h)),hr]
      cases eq : parent r i <;> simp [parent,eq]
    · cases j
      simp only [op,child,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_or,parent,Option.some.injEq]
      rw [← parent_none]
      cases parent r i <;> simp
    · have no : ¬ child (op (.fork l r f) (.inl (.inl j))) (.inr i) :=
        child_disjoint (fun v => Sum.inl (Sum.inl v)) (op l j) _ (by simp)
      simp [no,parent]
    · have no : ¬ child (op (.fork l r f) (.inl (.inr j))) (.inr i) :=
        child_disjoint (fun v => Sum.inl (Sum.inr v)) (op r j) _ (by simp)
      simp [no,parent]
    · simp [op,child,parent]

def leafRule [Inhabited Z] : (t : Tree X Z) → Node t → Bool → Z
  | .leaf _ f, _ => f
  | .fork l _ _, .inl (.inl i) => leafRule l i
  | .fork _ r _, .inl (.inr i) => leafRule r i
  | .fork _ _ _, .inr _ => fun _ => default

def mergeRule [Inhabited Z] : (t : Tree X Z) → Node t → Z → Z → Z
  | .leaf _ _, _ => fun _ _ => default
  | .fork l _ _, .inl (.inl i) => mergeRule l i
  | .fork _ r _, .inl (.inr i) => mergeRule r i
  | .fork _ _ f, .inr _ => f

def values : (t : Tree X Z) → (X→Bool) → Node t → Z
  | .leaf x f, a, _ => f (a x)
  | .fork l _ _, a, .inl (.inl i) => values l a i
  | .fork _ r _, a, .inl (.inr i) => values r a i
  | .fork l r f, a, .inr _ => f (values l a (root l)) (values r a (root r))

def eval (t : Tree X Z) (x : X→Bool) : Z := values t x (root t)

@[simp] theorem eval_leaf (x : X→Bool) (a : X) (f : Bool→Z) :
    eval (.leaf a f) x = f (x a) := rfl

@[simp] theorem eval_fork (x : X→Bool) (l r : Tree X Z) (f : Z→Z→Z) :
    eval (.fork l r f) x = f (eval l x) (eval r x) := rfl

theorem eval_rule [Inhabited Z] (t : Tree X Z) (x : X→Bool) :
    ∀ i, values t x i = match op t i with
      | .inl j => leafRule t i (x j)
      | .inr (l,r) => mergeRule t i (values t x l) (values t x r) := by
  induction t with
  | leaf j f => intro i; rfl
  | fork l r f hl hr =>
    rintro ((i|i)|i)
    · have localRule := hl i
      cases h : op l i <;> simpa [op,relabel,leafRule,mergeRule,values,h] using localRule
    · have localRule := hr i
      cases h : op r i <;> simpa [op,relabel,leafRule,mergeRule,values,h] using localRule
    · rfl

noncomputable def leaves (P : X→Prop) : Tree X Z→ℕ
  | .leaf x _ => @ite ℕ (P x) (Classical.propDecidable _) 1 0
  | .fork l r _ => leaves P l + leaves P r

@[simp] theorem leaves_fork (P : X→Prop) (l r : Tree X Z) (f : Z→Z→Z) :
    leaves P (.fork l r f)=leaves P l+leaves P r := rfl

theorem leaves_leaf (P : X→Prop) [DecidablePred P] (x : X) (f : Bool→Z) :
    leaves P (.leaf x f)=(if P x then 1 else 0) := by
  by_cases h : P x <;> simp [leaves,h]

end Tree
end PEqualNP.Outside.L_lib_2794.UpperTree

namespace PEqualNP.Outside.L_lib_2794.UpperTree

variable {X : Type}

abbrev ScanState (D : ℕ) := Bool × (Fin D→Bool)

def push {D : ℕ} (v : Bool) (old : Fin D→Bool) (i : Fin D) : Bool :=
  if hz : i.val=0 then v else old ⟨i.val-1,by omega⟩

def recent (D : ℕ) (input : ℕ→Bool) (k : ℕ) (i : Fin D) : Bool :=
  if i.val≤k then input (k-i.val) else false

def scan (D : ℕ) (L : ℕ→X) (test : ℕ→(Fin D→Bool)→Bool→Bool) : ℕ → Tree X (ScanState D)
  | 0 => .leaf (L 0) (fun b => (true,push b (fun _ => false)))
  | k+1 => .fork (scan D L test k) (.leaf (L (k+1)) (fun b => (b,fun _ => false)))
      (fun a b => (a.1 && test (k+1) a.2 b.1,push b.1 a.2))

theorem scan_recent (D : ℕ) (L : ℕ→X) (test : ℕ→(Fin D→Bool)→Bool→Bool) (x : X→Bool) (k : ℕ) :
    ((scan D L test k).eval x).2 = recent D (x ∘ L) k := by
  induction k with
  | zero =>
    change push (x (L 0)) (fun _ => false) = _
    funext i
    by_cases z : i.val=0 <;> simp [push,recent,z]
  | succ k ih =>
    change push (x (L (k+1))) ((scan D L test k).eval x).2 = _
    rw [ih]
    funext i
    by_cases z : i.val=0
    · simp [push,z,recent]
    · have condition : i.val-1≤k ↔ i.val≤k+1 := by omega
      have index : k-(i.val-1)=k+1-i.val := by omega
      simp [push,z,recent,condition,index]

theorem scan_pass (D : ℕ) (L : ℕ→X) (test : ℕ→(Fin D→Bool)→Bool→Bool) (x : X→Bool) (k : ℕ) :
    ((scan D L test k).eval x).1=true ↔
      ∀ j<k, test (j+1) (recent D (x ∘ L) j) (x (L (j+1)))=true := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    change (((scan D L test k).eval x).1 &&
      test (k+1) ((scan D L test k).eval x).2 (x (L (k+1))))=true ↔ _
    rw [Bool.and_eq_true,ih,scan_recent]
    constructor
    · rintro ⟨prev,last⟩ j hj
      by_cases same : j=k
      · simpa only [same] using last
      · exact prev j (by omega)
    · intro all
      exact ⟨fun j hj => all j (by omega),all k (by omega)⟩

theorem scan_count (D : ℕ) (L : ℕ→X) (test : ℕ→(Fin D→Bool)→Bool→Bool) (P : X→Prop)
    [DecidablePred P] (k : ℕ) :
    Tree.leaves P (scan D L test k) = ∑ i ∈ Finset.range (k+1), (if P (L i) then 1 else 0) := by
  induction k with
  | zero => simp only [scan,Tree.leaves_leaf,Nat.zero_add,Finset.sum_range_one]
  | succ k ih =>
    simp only [scan,Tree.leaves_fork,Tree.leaves_leaf,Finset.sum_range_succ,ih]

noncomputable def probe (D : ℕ) (L : ℕ→X) (R : X→X→Prop)
    (k : ℕ) (old : Fin D→Bool) (new : Bool) : Bool := by
  classical
  exact decide (∀ i : Fin D, i.val<k → R (L (k-1-i.val)) (L k) → old i=true ∨ new=true)

theorem probe_iff (D : ℕ) (L : ℕ→X) (R : X→X→Prop) (x : X→Bool) (k : ℕ) :
    probe D L R (k+1) (recent D (x ∘ L) k) (x (L (k+1)))=true ↔
      ∀ i : Fin D, i.val≤k → R (L (k-i.val)) (L (k+1)) →
        x (L (k-i.val))=true ∨ x (L (k+1))=true := by
  classical
  unfold probe
  rw [decide_eq_true_eq]
  constructor
  · intro h i hi
    simpa [recent,hi,Function.comp_def] using h i (by omega)
  · intro h i hi
    have le : i.val≤k := by omega
    simpa [recent,le,Function.comp_def] using h i le

theorem scan_relation (D : ℕ) (L : ℕ→X) (R : X→X→Prop)
    (k : ℕ) (later : ∀ a b, a≤k → b≤k → R (L a) (L b) → a<b ∧ b-a≤D) (x : X→Bool) :
    ((scan D L (probe D L R) k).eval x).1=true ↔
      ∀ a b, a≤k → b≤k → R (L a) (L b) → x (L a)=true ∨ x (L b)=true := by
  rw [scan_pass]
  constructor
  · intro pass a b ha hb edge
    obtain ⟨order,short⟩ := later a b ha hb edge
    let i : Fin D := ⟨b-1-a,by omega⟩
    have left : b-1-i.val=a := by dsimp [i]; omega
    have right : b-1+1=b := by omega
    have proof := (probe_iff D L R x (b-1)).mp (pass (b-1) (by omega))
    specialize proof i (by dsimp [i]; omega)
    rw [left,right] at proof
    exact proof edge
  · intro all j hj
    apply (probe_iff D L R x j).mpr
    intro i hi edge
    exact all _ _ (by omega) (by omega) edge

end PEqualNP.Outside.L_lib_2794.UpperTree

namespace PEqualNP.Outside.L_lib_2794.UpperTree

abbrev Slot (m c : ℕ) := Fin m × Fin c

def placed {m start c : ℕ} (fits : start+c≤ m) (p : Slot m c) : Vertex m :=
  (p.1,⟨start+p.2.val,by have h := p.2.isLt; omega⟩)

def bandLabel {m start c : ℕ} (fits : start+c≤ m) (b : Bool) (first : Slot m c)
    (t : ℕ) : Input m :=
  if h : t< m*c then (b,placed fits (finProdFinEquiv.symm ⟨t,h⟩)) else (b,placed fits first)

theorem label_pos {m start c : ℕ} (fits : start+c≤ m) (b : Bool) (first p : Slot m c) :
    bandLabel fits b first (finProdFinEquiv p).val=(b,placed fits p) := by
  unfold bandLabel
  rw [dite_eq_left (finProdFinEquiv p).isLt]
  change (b,placed fits (finProdFinEquiv.symm (finProdFinEquiv p))) = _
  rw [Equiv.symm_apply_apply]

def bandAdj {m : ℕ} (x y : Input m) : Prop := Adj x.2 y.2

theorem rank_gap {m start c : ℕ} (fits : start+c≤ m) {a b : Slot m c}
    (e : Adj (placed fits a) (placed fits b)) :
    (finProdFinEquiv a).val<(finProdFinEquiv b).val ∧
      (finProdFinEquiv b).val-(finProdFinEquiv a).val≤c := by
  change a.2.val+c*a.1.val<b.2.val+c*b.1.val ∧
    b.2.val+c*b.1.val-(a.2.val+c*a.1.val)≤c
  obtain ⟨same,step⟩ | ⟨same,step⟩ := e
  · change a.1=b.1 at same
    change start+a.2.val+1=start+b.2.val at step
    have pos := a.2.isLt
    rw [same]
    omega
  · have eq := congrArg Fin.val same
    change start+a.2.val=start+b.2.val at eq
    change a.1.val+1=b.1.val at step
    rw [← step,Nat.mul_succ]
    omega

noncomputable def band {m start c : ℕ} (fits : start+c≤ m) (b : Bool) (first : Slot m c) (D : ℕ) :
    Tree (Input m) (ScanState D) :=
  scan D (bandLabel fits b first) (probe D (bandLabel fits b first) bandAdj) (m*c-1)

theorem band_eval {m start c : ℕ} (fits : start+c≤ m) (b : Bool) (first : Slot m c)
    {D : ℕ} (wide : c≤D) (x : Input m→Bool) :
    ((band fits b first D).eval x).1=true ↔
      ∀ a t : Vertex m, start≤a.2.val → a.2.val<start+c → start≤t.2.val → t.2.val<start+c →
        Adj a t → x (b,a)=true ∨ x (b,t)=true := by
  have pos : 0< m*c := Nat.mul_pos (Nat.zero_lt_of_lt first.1.isLt) (Nat.zero_lt_of_lt first.2.isLt)
  let L := bandLabel fits b first
  let n := m*c-1
  have parse (i : ℕ) (hi : i≤n) : ∃ a : Slot m c, (finProdFinEquiv a).val=i ∧ L i=(b,placed fits a) := by
    let fi : Fin (m*c) := ⟨i,by dsimp [n] at hi; omega⟩
    let a := finProdFinEquiv.symm fi
    have rank : (finProdFinEquiv a).val=i := congrArg Fin.val (finProdFinEquiv.apply_symm_apply fi)
    exact ⟨a,rank,by rw [←rank]; exact label_pos fits b first a⟩
  have later (i j : ℕ) (hi : i≤n) (hj : j≤n) (edge : bandAdj (L i) (L j)) :
      i<j ∧ j-i≤D := by
    obtain ⟨a,ar,ae⟩ := parse i hi
    obtain ⟨t,tr,te⟩ := parse j hj
    rw [ae,te] at edge
    have g := rank_gap fits edge
    rw [ar,tr] at g
    exact ⟨g.1,g.2.trans wide⟩
  have position (v : Vertex m) (lo : start≤v.2.val) (hi : v.2.val<start+c) :
      ∃ j≤n, L j=(b,v) := by
    let p : Slot m c := (v.1,⟨v.2.val-start,by omega⟩)
    have e : placed fits p=v := by
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change start+(v.2.val-start)=v.2.val
        omega
    refine ⟨(finProdFinEquiv p).val,?_,?_⟩
    · dsimp [n]
      have g := (finProdFinEquiv p).isLt
      omega
    · dsimp only [L]
      rw [label_pos fits b first p,e]
  have inside (a : Slot m c) : start≤(placed fits a).2.val ∧ (placed fits a).2.val<start+c := by
    change start ≤ start+a.2.val ∧ start+a.2.val < start+c
    have e := a.2.isLt
    omega
  change ((scan D L (probe D L bandAdj) n).eval x).1=true ↔ _
  rw [scan_relation D L bandAdj n later x]
  constructor
  · intro all a t al ah tl th e
    obtain ⟨i,hi,ri⟩ := position a al ah
    obtain ⟨j,hj,rj⟩ := position t tl th
    have h : bandAdj (L i) (L j) := by rw [ri,rj]; exact e
    simpa only [ri,rj] using all i j hi hj h
  · intro prop i j hi hj e
    obtain ⟨a,_,ra⟩ := parse i hi
    obtain ⟨t,_,rt⟩ := parse j hj
    rw [ra,rt] at e ⊢
    exact prop _ _ (inside a).1 (inside a).2 (inside t).1 (inside t).2 e

theorem band_count {m start c : ℕ} (fits : start+c≤ m) (b : Bool) (first : Slot m c) (D : ℕ)
    (P : Input m→Prop) [DecidablePred P] :
    (band fits b first D).leaves P =
      ∑ p : Slot m c, if P (b,placed fits p) then 1 else 0 := by
  have pos : 0< m*c := Nat.mul_pos (Nat.zero_lt_of_lt first.1.isLt) (Nat.zero_lt_of_lt first.2.isLt)
  rw [band,scan_count,show m*c-1+1=m*c by omega]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if P (bandLabel fits b first i) then (1:ℕ) else 0)]
  symm
  apply Fintype.sum_equiv finProdFinEquiv
  intro p
  rw [label_pos]

end PEqualNP.Outside.L_lib_2794.UpperTree

namespace PEqualNP.Outside.L_lib_2794.Strips

def stride (m K : ℕ) := 3*Scale m K

def bands (m d : ℕ) := (m-2)/d+1

def start (d k : ℕ) := k*d

def width (m d k : ℕ) := min (d+1) (m-start d k)

def Covers (m d k i : ℕ) := start d k ≤ i ∧ i < start d k + width m d k

variable {m d K i : ℕ}

theorem stride_pos (m K : ℕ) : 0 < stride m K := by
  unfold stride Scale
  positivity

theorem width_le (m d k : ℕ) : width m d k ≤ d+1 := min_le_left _ _

theorem start_le (k : Fin (bands m d)) : start d k.val ≤ m-2 := by
  have fit := k.isLt
  unfold bands at fit
  have q : k.val ≤ (m-2)/d := by omega
  exact (Nat.mul_le_mul_right d q).trans (Nat.div_mul_le_self _ _)

theorem start_lt (hm : 2 ≤ m) (k : Fin (bands m d)) : start d k.val < m := by
  have le := start_le k
  omega

theorem width_pos (hm : 2 ≤ m) (_hd : 0 < d) (k : Fin (bands m d)) : 0 < width m d k.val := by
  have le := start_lt hm k
  exact lt_min (by omega) (by omega)

theorem width_end (hm : 2 ≤ m) (k : Fin (bands m d)) :
    start d k.val + width m d k.val ≤ m := by
  have s := start_lt hm k
  have le := min_le_right (d+1) (m-start d k.val)
  unfold width
  omega

theorem covers_iff {k : ℕ} :
    Covers m d k i ↔ start d k ≤ i ∧ i ≤ start d k+d ∧ i < m := by
  unfold Covers width
  by_cases s : start d k ≤ i
  · simp only [s,true_and]
    by_cases fit : d+1 ≤ m-start d k
    · rw [min_eq_left fit]
      omega
    · rw [min_eq_right (by omega)]
      omega
  · simp [s]

theorem pair_covered (hd : 0 < d) (next : i+1 < m) :
    ∃ k : Fin (bands m d), Covers m d k.val i ∧ Covers m d k.val (i+1) := by
  let k : Fin (bands m d) := ⟨i/d, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i ≤ m-2))⟩
  have lo : start d k.val ≤ i := Nat.div_mul_le_self _ _
  have relation := Nat.div_add_mod i d
  rw [Nat.mul_comm d] at relation
  change start d k.val + i % d = i at relation
  have rem := Nat.mod_lt i hd
  exact ⟨k,covers_iff.mpr ⟨lo,by omega,by omega⟩,covers_iff.mpr ⟨by omega,by omega,next⟩⟩

theorem covered (hm : 2 ≤ m) (hd : 0 < d) (lt : i < m) :
    ∃ k : Fin (bands m d), Covers m d k.val i := by
  by_cases next : i+1 < m
  · obtain ⟨k,lo,_⟩ := pair_covered hd next
    exact ⟨k,lo⟩
  · have previous : (i-1)+1 < m := by omega
    obtain ⟨k,_,hi⟩ := pair_covered hd previous
    have eq : (i-1)+1=i := by omega
    rw [eq] at hi
    exact ⟨k,hi⟩

theorem cover_mult (hm : 2 ≤ m) (hd : 0 < d) (lt : i < m) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let S := Finset.univ.filter (fun k : Fin (bands m d) => Covers m d k.val i)
    1 ≤ S.card ∧ S.card ≤ 2 := by
  classical
  dsimp only
  let S := Finset.univ.filter (fun k : Fin (bands m d) => Covers m d k.val i)
  change 1 ≤ S.card ∧ S.card ≤ 2
  obtain ⟨k,inside⟩ := covered hm hd lt
  have has : S.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩⟩
  refine ⟨Finset.card_pos.mpr has,?_⟩
  have included : S.image Fin.val ⊆ ({i/d, i/d-1} : Finset ℕ) := by
    intro z mem
    obtain ⟨k,member,rfl⟩ := Finset.mem_image.mp mem
    have bound := covers_iff.mp (Finset.mem_filter.mp member).2
    have first : k.val ≤ i/d := (Nat.le_div_iff_mul_le hd).mpr bound.1
    have second : i/d < k.val+2 := (Nat.div_lt_iff_lt_mul hd).mpr (by
      calc
        i < k.val*d + d+d := by
          have cap : i ≤ k.val*d+d := bound.2.1
          omega
        _ = (k.val+2)*d := by ring)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have le := Finset.card_le_card included
  rw [Finset.card_image_of_injective _ Fin.val_injective] at le
  exact le.trans (by
    simpa using Finset.card_insert_le (i/d) ({i/d-1} : Finset ℕ))

theorem untruncated (hm : 2 ≤ m) (k : Fin (bands m d)) (earlier : k.val+1 < bands m d) :
    width m d k.val = d+1 := by
  let next : Fin (bands m d) := ⟨k.val+1,earlier⟩
  have fit := start_le next
  have has : (k.val+1)*d ≤ m-2 := fit
  rw [Nat.add_mul,one_mul] at has
  unfold width start
  exact min_eq_left (by omega)

theorem last_width (hm : 2 ≤ m) (hd : 0 < d) :
    width m d ((m-2)/d) = m-((m-2)/d)*d := by
  unfold width start
  apply min_eq_right
  have bound := Nat.div_add_mod (m-2) d
  rw [Nat.mul_comm d] at bound
  have size := Nat.mod_lt (m-2) hd
  omega

theorem sum_width (hm : 2 ≤ m) (hd : 0 < d) :
    (∑ k : Fin (bands m d), width m d k.val) = m+(bands m d-1) := by
  let n := (m-2)/d
  change (∑ k : Fin (n+1), width m d k.val) = m+(n+1-1)
  rw [Fin.sum_univ_castSucc]
  have before : (∑ k : Fin n, width m d k.castSucc.val) = n*(d+1) := by
    calc
      _ = (∑ _ : Fin n, (d+1)) := by
        apply Finset.sum_congr rfl
        intro k _
        exact untruncated hm k.castSucc (by
          change k.val+1 < n+1
          have fit := k.isLt
          omega)
      _ = _ := by simp
  rw [before,Fin.val_last,last_width hm hd]
  have fit : n*d ≤ m-2 := Nat.div_mul_le_self _ _
  have exactM : n*d+(m-n*d)=m := Nat.add_sub_of_le (fit.trans (Nat.sub_le _ _))
  change n*(d+1)+(m-n*d)=m+(n+1-1)
  calc
    _ = n*d+(m-n*d)+n := by rw [Nat.mul_add,mul_one]; ac_rfl
    _ = _ := by rw [exactM]; simp

theorem budget (hm : 2 ≤ m) : 2*m*(bands m (stride m K)-1) ≤ K := by
  let B := K/(2*m)+1
  have P : 0 < 2*m := by omega
  have q := Nat.div_add_mod K (2*m)
  have rem := Nat.mod_lt K P
  have cost : K < 2*m*B := by
    change K < 2*m*(K/(2*m)+1)
    rw [Nat.mul_add,mul_one]
    omega
  have first : m ≤ m*B := by
    have one : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
    simpa only [mul_one] using Nat.mul_le_mul_left m one
  have expenses : m+K ≤ 3*m*B := by
    calc
      _ ≤ m*B+2*m*B := Nat.add_le_add first (Nat.le_of_lt cost)
      _ = _ := by ring
  have pos : 0 < m+K := by omega
  have sq := Nat.div_add_mod (m^2) (m+K)
  have residue := Nat.mod_lt (m^2) pos
  have scale : m^2 < Scale m K*(m+K) := by
    calc
      _ < (m+K)*(m^2/(m+K))+(m+K) := by omega
      _ = _ := by unfold Scale; ring
  have next : m^2 < m*(stride m K*B) := by
    calc
      _ < Scale m K*(m+K) := scale
      _ ≤ Scale m K*(3*m*B) := Nat.mul_le_mul_left _ expenses
      _ = _ := by unfold stride; ring
  have fits : m < stride m K*B := by
    by_contra! fail
    have reverse := Nat.mul_le_mul_left m fail
    rw [pow_two] at next
    omega
  have quotient : (m-2)/stride m K < B := (Nat.div_lt_iff_lt_mul (stride_pos m K)).mpr (by
    rw [Nat.mul_comm B]
    omega)
  have cuts : (m-2)/stride m K ≤ K/(2*m) := by omega
  have endCost : (2*m)*(K/(2*m)) ≤ K := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  unfold bands
  rw [Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_left _ cuts).trans endCost

theorem size_budget (hm : 2 ≤ m) :
    2*m*(∑ k : Fin (bands m (stride m K)), width m (stride m K) k.val) ≤ 2*m^2+K := by
  rw [sum_width hm (stride_pos m K),Nat.mul_add]
  have square : 2*m*m=2*m^2 := by ring
  rw [square]
  exact Nat.add_le_add_left (budget (K:=K) hm) _

theorem state_budget (m K : ℕ) :
    Fintype.card (Bool × (Fin (stride m K+1) → Bool)) ≤ 2^(6*Scale m K) := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have one : 1 ≤ Scale m K := Nat.le_add_right _ _
  have triple : 3 ≤ 3*Scale m K := by
    simpa only [mul_one] using Nat.mul_le_mul_left 3 one
  calc
    _ = 3*Scale m K+2 := by rw [stride,Nat.add_assoc]
    _ ≤ 3*Scale m K+3*Scale m K :=
      Nat.add_le_add_left ((by decide : 2 ≤ 3).trans triple) _
    _ = _ := by ring

end PEqualNP.Outside.L_lib_2794.Strips

namespace PEqualNP.Outside.L_lib_2794.UpperTree.Tree

variable {X Z : Type}

def labelSatisfies {A : Type} (P : X→Prop) (o : LocalOp X A) : Prop :=
  match o with
  | .inl x => P x
  | .inr _ => False

@[simp] theorem label_map {A B : Type} (P : X→Prop) (f : A→B) (o : LocalOp X A) :
    labelSatisfies P (relabel f o) ↔ labelSatisfies P o := by
  cases o <;> simp [relabel,labelSatisfies]

noncomputable def weight {A : Type} (P : X→Prop) (o : LocalOp X A) : ℕ :=
  @ite ℕ (labelSatisfies P o) (Classical.propDecidable _) 1 0

@[simp] theorem weight_map {A B : Type} (P : X→Prop) (f : A→B) (o : LocalOp X A) :
    weight P (relabel f o)=weight P o := by
  cases o <;> rfl

@[simp] theorem weight_internal {A : Type} (P : X→Prop) (a b : A) :
    weight P (.inr (a,b))=0 := by
  simp [weight,labelSatisfies]

noncomputable def countSum (t : Tree X Z) (P : X→Prop) : ℕ := by
  classical
  letI := nodeFintype t
  exact ∑ i : Node t, weight P (op t i)

theorem countSum_eq (t : Tree X Z) (P : X→Prop) : countSum t P = leaves P t := by
  classical
  induction t with
  | leaf label f =>
    change (∑ i : Unit, weight P (Sum.inl label : LocalOp X Unit)) = _
    by_cases h : P label <;> simp [weight,labelSatisfies,leaves_leaf,h]
  | fork l r f hl hr =>
    letI := nodeFintype l
    letI := nodeFintype r
    change (∑ i : (Node l ⊕ Node r) ⊕ Unit, weight P (op (.fork l r f) i)) = _
    rw [leaves_fork,← hl,← hr]
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [op,weight_map,weight_internal,Finset.sum_const_zero,Nat.add_zero]
    rfl

def exportOp (t : Tree X Z) : Op X (nodes t) :=
  fun j => relabel (pos t) (op t ((pos t).symm j))

@[simp] theorem export_at (t : Tree X Z) (j : Node t) :
    exportOp t (pos t j)=relabel (pos t) (op t j) := by simp [exportOp]

theorem export_forward (t : Tree X Z) : Forward (exportOp t) := by
  intro j a b e
  obtain ⟨i,rfl⟩ := (pos t).surjective j
  cases h : op t i with
  | inl v => simp [export_at,h,relabel] at e
  | inr pair =>
    obtain ⟨l,r⟩ := pair
    simp only [export_at,h,relabel,Sum.inr.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨one,two,ne⟩ := wellOrdered t i l r h
    exact ⟨one,two,fun e => ne ((pos t).injective e)⟩

theorem export_child (t : Tree X Z) (i j : Node t) :
    Child (exportOp t) (pos t i) (pos t j) ↔ parent t i = some j := by
  unfold Child
  rw [← child_iff,export_at,← parent_spec t i j]
  cases h : op t j with
  | inl => rfl
  | inr pair =>
    obtain ⟨l,r⟩ := pair
    simp [relabel,child,(pos t).injective.eq_iff]

theorem is_last (t : Tree X Z) (i : Node t) :
    (pos t i).val+1=nodes t ↔ i=root t := by
  constructor
  · intro e
    apply (pos t).injective
    apply Fin.ext
    have last := root_pos t
    omega
  · rintro rfl
    exact root_pos t

theorem export_used (t : Tree X Z) : UsedOnce (exportOp t) := by
  classical
  intro index
  obtain ⟨i,rfl⟩ := (pos t).surjective index
  cases h : parent t i with
  | none =>
    have e : parents (exportOp t) (pos t i)=∅ := by
      ext j
      obtain ⟨v,rfl⟩ := (pos t).surjective j
      simp [parents,export_child,h]
    have rootHere := (is_last t i).mpr ((parent_none t i).mp h)
    simp [e,rootHere]
  | some p =>
    have e : parents (exportOp t) (pos t i)={pos t p} := by
      ext j
      obtain ⟨v,rfl⟩ := (pos t).surjective j
      simp [parents,export_child,h,(pos t).injective.eq_iff,eq_comm]
    have notRoot : (pos t i).val+1≠nodes t := by
      intro atEnd
      have h' := (parent_none t i).mpr ((is_last t i).mp atEnd)
      rw [h] at h'
      contradiction
    simp [e,notRoot]

theorem export_count (t : Tree X Z) (P : X→Prop) [DecidablePred (fun i => labelSatisfies P (exportOp t i))] :
    ((Finset.univ : Finset (Fin (nodes t))).filter (fun i => labelSatisfies P (exportOp t i))).card =
      leaves P t := by
  classical
  letI := nodeFintype t
  rw [← countSum_eq t P]
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  change _ = ∑ j : Node t, weight P (op t j)
  symm
  apply Fintype.sum_equiv (pos t)
  intro j
  simp only [export_at,label_map]
  by_cases h : labelSatisfies P (op t j) <;> simp [weight,h]

theorem export_leaves (t : Tree X Z) :
    (PEqualNP.Outside.L_lib_2794.leaves (exportOp t)).card = leaves (fun _ => True) t := by
  classical
  have e : PEqualNP.Outside.L_lib_2794.leaves (exportOp t) =
      Finset.univ.filter (fun i => labelSatisfies (fun _ => True) (exportOp t i)) := by
    ext i
    simp only [PEqualNP.Outside.L_lib_2794.leaves,Finset.mem_filter,Finset.mem_univ,true_and]
    cases h : exportOp t i <;> simp [h,labelSatisfies]
  rw [e]
  exact export_count t _

theorem export_occurrences (t : Tree X Z) (v : X) :
    (occurrences (exportOp t) v).card = leaves (fun u => u=v) t := by
  classical
  have e : occurrences (exportOp t) v =
      Finset.univ.filter (fun i => labelSatisfies (fun u => u=v) (exportOp t i)) := by
    ext i
    simp only [occurrences,Finset.mem_filter,Finset.mem_univ,true_and]
    cases h : exportOp t i <;> simp [h,labelSatisfies]
  rw [e]
  exact export_count t _

theorem export_correct [Fintype Z] [Inhabited Z] (t : Tree X Z) (w : ℕ)
    (limit : Fintype.card Z≤2^w) {accept : (X→Bool)→Prop}
    (result : Z→Bool) (correct : ∀ x, result (t.eval x)=true ↔ accept x) :
    Correct accept (exportOp t) w := by
  classical
  let code (z : Z) : State w := Fin.castLE limit (Fintype.equivFin Z z)
  let read := Function.invFun code
  have inject : Function.Injective code :=
    (Fin.castLE_injective _).comp (Fintype.equivFin Z).injective
  have restore : Function.LeftInverse read code := Function.leftInverse_invFun inject
  have again (z : Z) : read (code z)=z := restore z
  let pre (j : Fin (nodes t)) := (pos t).symm j
  refine ⟨fun j b => code (leafRule t (pre j) b),
    fun j a b => code (mergeRule t (pre j) (read a) (read b)),
    fun j => result (read j),?_⟩
  intro x
  refine ⟨fun j => code (values t x (pre j)),?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := (pos t).surjective j
    have rule := eval_rule t x i
    cases h : op t i <;> simp [pre,relabel,h,export_at,again,rule]
  · intro j atEnd
    obtain ⟨i,rfl⟩ := (pos t).surjective j
    obtain rfl := (is_last t i).mp atEnd
    simpa only [pre,Equiv.symm_apply_apply,again,eval] using correct x

theorem treeWorks {m K w repeats : ℕ} [Fintype Z] [Inhabited Z] (t : Tree (Input m) Z)
    (limit : Fintype.card Z≤2^w) (size : leaves (fun _ => True) t≤2*m^2+K)
    (uses : ∀ v, 1≤leaves (fun u => u=v) t ∧ leaves (fun u => u=v) t≤repeats)
    (result : Z→Bool) (correct : ∀ x, result (t.eval x)=true ↔ Accept x) :
    Works m K w repeats := by
  refine ⟨nodes t,?_,exportOp t,export_forward t,export_used t,?_,?_,export_correct t w limit result correct⟩
  · have e := root_pos t
    omega
  · exact (export_leaves t).trans_le size
  · intro v
    simpa only [export_occurrences] using uses v

end PEqualNP.Outside.L_lib_2794.UpperTree.Tree

namespace PEqualNP.Outside.L_lib_2794.LargeUpper

open UpperTree
open scoped BigOperators

abbrev Bits := Bool × Bool

private def read {X : Type} (a : X) : Tree X Bits := .leaf a (fun x => (x,true))

private def addBit (a b : Bits) : Bits := (b.1,a.2 && (a.1 || b.1))

private def both (a b : Bits) : Bits := (false,a.2 && b.2)

private def either (a b : Bits) : Bits := (false,a.2 || b.2)

private def foldTrees {X : Type} (combine : Bits → Bits → Bits)
    (t : Tree X Bits) : List (Tree X Bits) → Tree X Bits
  | [] => t
  | u::l => foldTrees combine (.fork t u combine) l

private theorem fold_leaves {X : Type} (P : X → Prop) (combine : Bits → Bits → Bits)
    (t : Tree X Bits) (l : List (Tree X Bits)) :
    (foldTrees combine t l).leaves P = t.leaves P + (l.map (fun u => u.leaves P)).sum := by
  induction l generalizing t with
  | nil => simp [foldTrees]
  | cons u l ih => simp [foldTrees,ih,Nat.add_assoc]

private theorem fold_scan {X : Type} (x : X → Bool) (t : Tree X Bits) (l : List X) :
    ((foldTrees addBit t (l.map read)).eval x).2 = true ↔
      (t.eval x).2 = true ∧ ((t.eval x).1 :: l.map x).IsChain (fun a b => a=true ∨ b=true) := by
  induction l generalizing t with
  | nil => simp [foldTrees]
  | cons j l ih =>
    simp [foldTrees,ih,read,addBit,List.isChain_cons_cons,and_assoc]

private theorem fold_and {X : Type} (x : X → Bool) (t : Tree X Bits)
    (l : List (Tree X Bits)) :
    ((foldTrees both t l).eval x).2=true ↔ (t.eval x).2=true ∧
      ∀ u∈l, (u.eval x).2=true := by
  induction l generalizing t with
  | nil => simp [foldTrees]
  | cons u l ih => simp [foldTrees,ih,both,and_assoc]

private def line {X : Type} {n : ℕ} (a : Fin (n+1) → X) : Tree X Bits :=
  foldTrees addBit (read (a 0)) (List.ofFn fun j : Fin n => read (a j.succ))

private theorem line_eval {X : Type} {n : ℕ} (a : Fin (n+1) → X) (x : X → Bool) :
    ((line a).eval x).2=true ↔ ∀ j : Fin n,
      x (a j.castSucc)=true ∨ x (a j.succ)=true := by
  have foldMap : (List.ofFn fun j : Fin n => read (a j.succ)) =
      (List.ofFn fun j : Fin n => a j.succ).map read := by
    simpa only [Function.comp_def] using (List.map_ofFn (f := fun j : Fin n => a j.succ)
      (g := read)).symm
  rw [line,foldMap,fold_scan]
  simp only [read,Tree.eval_leaf,true_and,List.map_ofFn]
  change (x (a 0) :: List.ofFn (fun j : Fin n => x (a j.succ))).IsChain _ ↔ _
  rw [← List.ofFn_succ (f := fun j => x (a j)),List.isChain_ofFn]
  constructor
  · intro h j
    exact h j.val (by have := j.isLt; omega)
  · intro h j hj
    exact h ⟨j,by omega⟩

private theorem line_count {X : Type} {n : ℕ} (P : X → Prop) [DecidablePred P]
    (a : Fin (n+1) → X) :
    (line a).leaves P = ∑ j, if P (a j) then 1 else 0 := by
  rw [line,fold_leaves,List.map_ofFn,List.sum_ofFn,Fin.sum_univ_succ]
  simp only [read,Function.comp_def,Tree.leaves_leaf]

private def slot {n : ℕ} (b dir : Bool) (i j : Fin n) : Input n :=
  if dir then (b,(i,j)) else (b,(j,i))

private def plane (n : ℕ) (b dir : Bool) : Tree (Input (n+1)) Bits :=
  foldTrees both (line (slot b dir 0))
    (List.ofFn fun i : Fin n => line (slot b dir i.succ))

private theorem plane_eval (n : ℕ) (b dir : Bool) (x : Input (n+1) → Bool) :
    ((plane n b dir).eval x).2=true ↔
      ∀ i : Fin (n+1), ∀ j : Fin n,
        x (slot b dir i j.castSucc)=true ∨ x (slot b dir i j.succ)=true := by
  rw [plane,fold_and]
  constructor
  · rintro ⟨first,rest⟩ i
    induction i using Fin.cases with
    | zero => exact (line_eval _ _).mp first
    | succ j => exact (line_eval _ _).mp (rest _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  · intro h
    refine ⟨(line_eval _ _).mpr (h 0),?_⟩
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact (line_eval _ _).mpr (h i.succ)

private theorem plane_count (n : ℕ) (b dir : Bool)
    (P : Input (n+1) → Prop) [DecidablePred P] :
    (plane n b dir).leaves P = ∑ i : Fin (n+1), ∑ j : Fin (n+1), if P (slot b dir i j) then 1 else 0 := by
  rw [plane,fold_leaves,List.map_ofFn,List.sum_ofFn,Fin.sum_univ_succ]
  simp only [line_count,Function.comp_def]

private theorem plane_count_ordered (n : ℕ) (b dir : Bool)
    (P : Input (n+1) → Prop) [DecidablePred P] :
    (plane n b dir).leaves P = ∑ i : Fin (n+1), ∑ j : Fin (n+1), if P (b,(i,j)) then 1 else 0 := by
  rw [plane_count]
  cases dir
  · exact Finset.sum_comm
  · rfl

private def bankTree (n : ℕ) (b : Bool) : Tree (Input (n+1)) Bits :=
  .fork (plane n b true) (plane n b false) both

private theorem bank_eval (n : ℕ) (b : Bool) (x : Input (n+1) → Bool) :
    ((bankTree n b).eval x).2=true ↔
      ∀ u v : Vertex (n+1), Adj u v → x (b,u)=true ∨ x (b,v)=true := by
  simp only [bankTree,Tree.eval_fork,both,Bool.and_eq_true,plane_eval]
  constructor
  · rintro ⟨rows,cols⟩ ⟨i,j⟩ ⟨a,c⟩ (⟨same,next⟩ | ⟨same,next⟩)
    · change i=a at same
      subst a
      have step : j.val+1=c.val := next
      let k : Fin n := ⟨j.val,by have := c.isLt; omega⟩
      have here : k.castSucc=j := Fin.ext rfl
      have after : k.succ=c := Fin.ext step
      simpa [slot,here,after] using rows i k
    · change j=c at same
      subst c
      have step : i.val+1=a.val := next
      let k : Fin n := ⟨i.val,by have := a.isLt; omega⟩
      have here : k.castSucc=i := Fin.ext rfl
      have after : k.succ=a := Fin.ext step
      simpa [slot,here,after] using cols j k
  · intro ok
    exact ⟨fun i j => ok (i,j.castSucc) (i,j.succ) (Or.inl ⟨rfl,rfl⟩),
      fun i j => ok (j.castSucc,i) (j.succ,i) (Or.inr ⟨rfl,rfl⟩)⟩

private def fullTree (n : ℕ) : Tree (Input (n+1)) Bits :=
  .fork (bankTree n false) (bankTree n true) either

private theorem full_eval (n : ℕ) (x : Input (n+1) → Bool) :
    ((fullTree n).eval x).2=true ↔ Accept x := by
  simp only [fullTree,Tree.eval_fork,either,Bool.or_eq_true,bank_eval,Accept]
  constructor
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h

private theorem full_count (n : ℕ) :
    (fullTree n).leaves (fun _ => True) = 4*(n+1)^2 := by
  simp [fullTree,bankTree,plane_count_ordered]
  ring

private theorem sum_one (n : ℕ) (bank b : Bool) (a c : Fin (n+1)) :
    (∑ i : Fin (n+1), ∑ j : Fin (n+1), if (bank,(i,j))=(b,(a,c)) then 1 else 0) =
      (if bank=b then 1 else 0) := by
  by_cases e : bank=b
  · subst bank
    simp [Prod.mk.injEq,ite_and,Finset.sum_ite_irrel]
  · simp [Prod.mk.injEq,e]

private theorem full_once (n : ℕ) (v : Input (n+1)) :
    (fullTree n).leaves (fun x => x=v)=2 := by
  rcases v with ⟨b,a,c⟩
  simp only [fullTree,bankTree,Tree.leaves_fork,plane_count_ordered,sum_one]
  cases b <;> decide

theorem large_upper {m : ℕ} (hm : 2 ≤ m) :
    ∃ t : Tree (Input m) (Bool×Bool),
      (∀ x, (t.eval x).2=true ↔ Accept x) ∧
      t.leaves (fun _ => True)=4*m^2 ∧ ∀ v, t.leaves (fun y => y=v)=2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  exact ⟨fullTree n,full_eval n,full_count n,full_once n⟩

end PEqualNP.Outside.L_lib_2794.LargeUpper

namespace PEqualNP.Outside.L_lib_2794.UpperTree

open Strips

variable {m d : ℕ}

private def conjunction {D : ℕ} (a b : ScanState D) : ScanState D :=
  (a.1 && b.1,fun _ => false)

private def disjunction {D : ℕ} (a b : ScanState D) : ScanState D :=
  (a.1 || b.1,fun _ => false)

private def foldBands {X : Type} {D : ℕ} (t : Tree X (ScanState D)) :
    List (Tree X (ScanState D))→Tree X (ScanState D)
  | [] => t
  | s::l => foldBands (.fork t s conjunction) l

private theorem fold_pass {X : Type} {D : ℕ} (x : X→Bool) (t : Tree X (ScanState D))
    (l : List (Tree X (ScanState D))) :
    ((foldBands t l).eval x).1=true ↔ (t.eval x).1=true ∧ ∀ s∈l, (s.eval x).1=true := by
  induction l generalizing t with
  | nil => simp [foldBands]
  | cons s l ih => simp [foldBands,ih,conjunction,and_assoc]

private theorem fold_count {X : Type} {D : ℕ} (P : X→Prop) (t : Tree X (ScanState D))
    (l : List (Tree X (ScanState D))) :
    (foldBands t l).leaves P=t.leaves P+(l.map (fun s => s.leaves P)).sum := by
  induction l generalizing t with
  | nil => simp [foldBands]
  | cons s l ih => simp [foldBands,ih,Nat.add_assoc]

private def firstSlot (hm : 2≤ m) (hd : 0<d) (k : Fin (bands m d)) : Slot m (width m d k.val) :=
  (⟨0,by omega⟩,⟨0,width_pos hm hd k⟩)

private noncomputable def strip (hm : 2≤ m) (hd : 0<d) (b : Bool) (k : Fin (bands m d)) :
    Tree (Input m) (ScanState (d+1)) :=
  band (width_end hm k) b (firstSlot hm hd k) (d+1)

private theorem strip_pass (hm : 2≤ m) (hd : 0<d) (b : Bool)
    (k : Fin (bands m d)) (x : Input m→Bool) :
    ((strip hm hd b k).eval x).1=true ↔
      ∀ a t : Vertex m, Covers m d k.val a.2.val → Covers m d k.val t.2.val →
        Adj a t → x (b,a)=true ∨ x (b,t)=true := by
  rw [strip,band_eval (width_end hm k) b (firstSlot hm hd k) (width_le m d k.val)]
  simp only [Covers,and_imp]

private noncomputable def bankTree (hm : 2≤ m) (hd : 0<d) (b : Bool) :
    Tree (Input m) (ScanState (d+1)) :=
  foldBands (strip hm hd b (⟨0,Nat.zero_lt_succ _⟩ : Fin (bands m d)))
    (List.ofFn (fun k : Fin ((m-2)/d) => strip hm hd b k.succ))

private theorem bank_pass (hm : 2≤ m) (hd : 0<d) (b : Bool) (x : Input m→Bool) :
    ((bankTree hm hd b).eval x).1=true ↔
      ∀ a t : Vertex m, Adj a t → x (b,a)=true ∨ x (b,t)=true := by
  rw [bankTree,fold_pass]
  constructor
  · rintro ⟨head,tail⟩ a t e
    have all (k : Fin (bands m d)) : ((strip hm hd b k).eval x).1=true :=
      Fin.cases head (fun j => tail _ (List.mem_ofFn.mpr ⟨j,rfl⟩)) k
    have inBand : ∃ k : Fin (bands m d), Covers m d k.val a.2.val ∧ Covers m d k.val t.2.val := by
      rcases e with ⟨_,step⟩|⟨same,_⟩
      · have lt : a.2.val+1< m := step ▸ t.2.isLt
        obtain ⟨k,ha,ht⟩ := pair_covered hd lt
        exact ⟨k,ha,by simpa only [step] using ht⟩
      · obtain ⟨k,inside⟩ := covered hm hd a.2.isLt
        exact ⟨k,inside,by simpa only [same] using inside⟩
    obtain ⟨k,ha,ht⟩ := inBand
    exact (strip_pass hm hd b k x).mp (all k) a t ha ht e
  · intro all
    have pass (k : Fin (bands m d)) : ((strip hm hd b k).eval x).1=true :=
      (strip_pass hm hd b k x).mpr fun a t _ _ e => all a t e
    refine ⟨pass ⟨0,Nat.zero_lt_succ _⟩,?_⟩
    intro f member
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp member
    exact pass k.succ

private theorem bank_count (hm : 2≤ m) (hd : 0<d) (b : Bool) (P : Input m→Prop) :
    (bankTree hm hd b).leaves P=∑ k : Fin (bands m d), (strip hm hd b k).leaves P := by
  rw [bankTree,fold_count,List.map_ofFn,List.sum_ofFn]
  exact (Fin.sum_univ_succ (f:=fun k : Fin (bands m d) => (strip hm hd b k).leaves P)).symm

private theorem placed_inj {start c : ℕ} (fits : start+c≤ m) : Function.Injective (placed fits) := by
  intro a t e
  apply Prod.ext
  · exact congrArg (fun v : Vertex m => v.1) e
  · apply Fin.ext
    have h := congrArg (fun p : Vertex m => p.2.val) e
    change start+a.2.val=start+t.2.val at h
    omega

private theorem strip_count_all (hm : 2≤ m) (hd : 0<d) (b : Bool) (k : Fin (bands m d)) :
    (strip hm hd b k).leaves (fun _ => True)=m*width m d k.val := by
  rw [strip,band_count]
  simp [Slot]

private theorem strip_count_one (hm : 2≤ m) (hd : 0<d) (b : Bool)
    (k : Fin (bands m d)) (v : Input m) :
    (strip hm hd b k).leaves (fun p => p=v) =
      @ite ℕ (b=v.1 ∧ Covers m d k.val v.2.2.val) (Classical.propDecidable _) 1 0 := by
  classical
  rw [strip,band_count]
  let fits := width_end hm k
  by_cases hit : b=v.1 ∧ Covers m d k.val v.2.2.val
  · rw [ite_eq_left hit]
    let target : Slot m (width m d k.val) := (v.2.1,⟨v.2.2.val-start d k.val,by
      have lo := hit.2.1; have hi := hit.2.2; omega⟩)
    have here : (b,placed fits target)=v := by
      apply Prod.ext
      · exact hit.1
      · apply Prod.ext
        · rfl
        · apply Fin.ext
          change start d k.val+(v.2.2.val-start d k.val)=v.2.2.val
          have lo := hit.2.1
          omega
    have unique (p : Slot m (width m d k.val)) : (b,placed fits p)=v ↔ p=target := by
      rw [← here]
      simp [(placed_inj fits).eq_iff]
    simp only [unique]
    simp
  · rw [ite_eq_right hit]
    apply Finset.sum_eq_zero
    intro p _
    have no : (b,placed fits p)≠v := by
      intro h
      have col := congrArg (fun i : Input m => i.2.2.val) h
      change start d k.val+p.2.val=v.2.2.val at col
      apply hit
      refine ⟨congrArg Prod.fst h,?_⟩
      have within := p.2.isLt
      change start d k.val≤v.2.2.val ∧ v.2.2.val<start d k.val+width m d k.val
      omega
    exact ite_eq_right no

private theorem bank_count_all (hm : 2≤ m) (hd : 0<d) (b : Bool) :
    (bankTree hm hd b).leaves (fun _ => True)=m*∑ k : Fin (bands m d),width m d k.val := by
  rw [bank_count,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => strip_count_all hm hd b k)

private theorem bank_count_one (hm : 2≤ m) (hd : 0<d) (b : Bool) (v : Input m) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (bankTree hm hd b).leaves (fun p => p=v) =
      if b=v.1 then (Finset.univ.filter (fun k : Fin (bands m d) => Covers m d k.val v.2.2.val)).card else 0 := by
  classical
  rw [bank_count]
  by_cases matchBank : b=v.1
  · rw [ite_eq_left matchBank,Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [strip_count_one]
    by_cases h : Covers m d k.val v.2.2.val <;> simp [matchBank,h]
  · rw [ite_eq_right matchBank]
    apply Finset.sum_eq_zero
    intro k _
    rw [strip_count_one]
    simp [matchBank]

theorem normal_upper (m K : ℕ) (hm : 2≤ m) : Works m K (6*Scale m K) 2 := by
  classical
  let d := stride m K
  have hd : 0<d := stride_pos m K
  let t : Tree (Input m) (ScanState (d+1)) :=
    .fork (bankTree hm hd false) (bankTree hm hd true) disjunction
  refine t.treeWorks (state_budget m K) ?_ ?_ Prod.fst ?_
  · have same :  m*(∑ k : Fin (bands m d),width m d k.val) +
        m*(∑ k : Fin (bands m d),width m d k.val) =
        2*m*(∑ k : Fin (bands m d),width m d k.val) := by ring
    simpa only [t,Tree.leaves_fork,bank_count_all,same] using size_budget (K:=K) hm
  · intro v
    have bounds := cover_mult (m:=m) (d:=d) hm hd v.2.2.isLt
    cases h : v.1 <;> simpa [t,bank_count_one,h] using bounds
  · intro x
    simp only [t,Tree.eval_fork,disjunction,Bool.or_eq_true,bank_pass]
    unfold Accept
    constructor
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    · rintro ⟨b,h⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h

theorem large_works (m K : ℕ) (hm : 2≤ m) (budget : 2*m^2≤K) : Works m K 2 2 := by
  obtain ⟨t,sem,size,count⟩ := LargeUpper.large_upper hm
  refine t.treeWorks (by decide) ?_ (fun v => by rw [count]; decide) Prod.snd sem
  rw [size]
  omega

end PEqualNP.Outside.L_lib_2794.UpperTree

theorem PEqualNP.Outside.L_lib_2794 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m K : Nat, 2 ≤ m →
  let V := Fin m × Fin m
  let X := Bool × V
  let adj := fun (v t : V) =>
    (v.1=t.1 ∧ v.2.val+1=t.2.val) ∨ (v.2=t.2 ∧ v.1.val+1=t.1.val)
  let accept := fun (x : X → Bool) =>
    ∃ b : Bool, ∀ v t : V, adj v t → x (b,v)=true ∨ x (b,t)=true
  let works := fun (w repeats : Nat) =>
    let Z := Fin (2^w)
    ∃ N : Nat, 0 < N ∧ ∃ op : Fin N → X ⊕ (Fin N × Fin N),
      (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
        (if i.val+1=N then 0 else 1)) ∧
      (Finset.univ.filter (fun j => ∃ v, op j = Sum.inl v)).card ≤ 2*m^2+K ∧
      (∀ v : X, let count := (Finset.univ.filter (fun j => op j = Sum.inl v)).card
                1 ≤ count ∧ count ≤ repeats) ∧
      ∃ (leaf : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ x : X → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = match op j with
            | Sum.inl v => leaf j (x v)
            | Sum.inr (a,b) => merge j (val a) (val b)) ∧
          ∀ j, j.val+1=N → (out (val j)=true ↔ accept x)
  let scale := 1+m^2/(m+K)
  (∀ w, works w (2*m^2+K) → scale ≤ 104*w) ∧
    works (6*scale) 2 ∧ (2*m^2 ≤ K → works 2 2)) := by
  exact PEqualNP.Outside.L_lib_2794.assemble
    PEqualNP.Outside.L_lib_2794.grid_width_lower
    PEqualNP.Outside.L_lib_2794.UpperTree.normal_upper
    PEqualNP.Outside.L_lib_2794.UpperTree.large_works
