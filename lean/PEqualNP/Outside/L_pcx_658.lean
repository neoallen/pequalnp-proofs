import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_658.Core

abbrev V (n : ℕ) := Fin n × Fin n

def Grid {n : ℕ} (x y : V n) : Prop :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1

instance {n : ℕ} (x y : V n) : Decidable (Grid x y) := by unfold Grid; infer_instance

noncomputable def E (n : ℕ) : Finset (Finset (V n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Finset (V n))).filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ Grid x y)

noncomputable def count {n : ℕ} (A : Finset (V n)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((E n).filter (fun e => e ⊆ A)).card

noncomputable def price {n : ℕ} (A : Finset (V n)) : ℕ :=
  1 + A.card + count A

def Hierarchy {n : ℕ} (cuts : Finset (Finset (V n))) : Prop :=
  Finset.univ ∈ cuts ∧ (∀ S ∈ cuts, S.Nonempty) ∧
  (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
  ∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S

def Fits {n : ℕ} (Q : Finset (V n) → ℕ → Prop)
    (cuts : Finset (Finset (V n))) (allBudgets : Bool) (B : ℕ) : Prop :=
  ∃ (encode : Finset (V n) → Finset (V n) → Fin B)
    (readout : Finset (V n) → Fin B → Finset (V n) → ℕ → Prop),
    ∀ S ∈ cuts, ∀ X Y : Finset (V n), X ⊆ S → Disjoint S Y →
      ∀ b, (allBudgets = true ∨ b = 3) →
        (Q (X ∪ Y) b ↔ readout S (encode S X) Y b)

theorem grid_symm {n : ℕ} {x y : V n} : Grid x y ↔ Grid y x := by
  simp only [Grid, Nat.dist_comm y.1.val x.1.val, Nat.dist_comm y.2.val x.2.val]

theorem grid_irrefl {n : ℕ} (x : V n) : ¬ Grid x x := by
  simp [Grid]

end PEqualNP.Outside.L_pcx_658.Core

namespace PEqualNP.Outside.L_pcx_658.Core

open Finset

private theorem mem_edges {n : ℕ} {e : Finset (V n)} :
    e ∈ E n ↔ e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ Grid x y := by
  simp only [E, mem_filter, mem_univ, true_and]

private noncomputable def insidePairs {n : ℕ} (A : Finset (V n)) : Finset (Finset (V n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (E n).filter (fun e => e ⊆ A)

private theorem mem_inside {n : ℕ} {A e : Finset (V n)} :
    e ∈ insidePairs A ↔ e ∈ E n ∧ e ⊆ A := by
  simp only [insidePairs, mem_filter]

private theorem pair_subset_aux {n : ℕ} {x y : V n} {A : Finset (V n)}
    (hx : x ∈ A) (hy : y ∈ A) : ({x, y} : Finset (V n)) ⊆ A :=
  insert_subset hx (singleton_subset_iff.mpr hy)

private theorem pair_mem_E {n : ℕ} {x y : V n} (hne : x ≠ y)
    (hxy : ¬ Grid x y) : ({x, y} : Finset (V n)) ∈ E n := by
  classical
  refine mem_edges.mpr ⟨card_eq_two.mpr ⟨x, y, hne, rfl⟩, ?_⟩
  intro a ha b hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact grid_irrefl _
  · exact hxy
  · exact fun h => hxy (grid_symm.mp h)
  · exact grid_irrefl _

theorem count_union {n : ℕ} {X Y : Finset (V n)} (hXY : Disjoint X Y) :
    count (X ∪ Y) = count X + count Y +
      ((X ×ˢ Y).filter (fun p => ¬ Grid p.1 p.2)).card := by
  classical
  let L := insidePairs X
  let R := insidePairs Y
  let Z := (X ×ˢ Y).filter (fun p => ¬ Grid p.1 p.2)
  let pair : V n × V n → Finset (V n) := fun p => {p.1, p.2}
  have apart {z : V n} (hx : z ∈ X) (hy : z ∈ Y) : False :=
    disjoint_left.mp hXY hx hy
  have split : insidePairs (X ∪ Y) = L ∪ R ∪ Z.image pair := by
    ext e
    simp only [L, R, mem_inside, mem_union, mem_image]
    constructor
    · rintro ⟨he, hs⟩
      have he' := mem_edges.mp he
      obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp he'.1
      have hx := mem_union.mp (hs (show x ∈ ({x, y} : Finset _) by simp))
      have hy := mem_union.mp (hs (show y ∈ ({x, y} : Finset _) by simp))
      have hg := he'.2 x (by simp) y (by simp)
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl (Or.inl ⟨he, pair_subset_aux hx hy⟩)
      · exact Or.inr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hg⟩, rfl⟩
      · refine Or.inr ⟨(y, x), mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, ?_⟩, ?_⟩
        · exact fun h => hg (grid_symm.mp h)
        · exact pair_comm _ _
      · exact Or.inl (Or.inr ⟨he, pair_subset_aux hx hy⟩)
    · rintro ((⟨he, h⟩ | ⟨he, h⟩) | ⟨⟨x, y⟩, hxy, rfl⟩)
      · exact ⟨he, h.trans subset_union_left⟩
      · exact ⟨he, h.trans subset_union_right⟩
      · obtain ⟨hprod, hn⟩ := mem_filter.mp hxy
        obtain ⟨hx, hy⟩ := mem_product.mp hprod
        have ne : x ≠ y := fun h => apart hx (h ▸ hy)
        change ({x, y} : Finset (V n)) ∈ E n ∧ {x, y} ⊆ X ∪ Y
        exact ⟨pair_mem_E ne hn, pair_subset_aux (mem_union_left _ hx) (mem_union_right _ hy)⟩
  have LR : Disjoint L R := by
    apply disjoint_left.mpr
    intro e hl hr
    obtain ⟨he, hx⟩ := mem_inside.mp hl
    obtain ⟨_, hy⟩ := mem_inside.mp hr
    have cardE : e.card = 2 := (mem_edges.mp he).1
    obtain ⟨x, hxE⟩ := card_pos.mp (by omega : 0 < e.card)
    exact apart (hx hxE) (hy hxE)
  have cross : Disjoint (L ∪ R) (Z.image pair) := by
    apply disjoint_left.mpr
    intro e he hz
    obtain ⟨⟨x, y⟩, hpair, rfl⟩ := mem_image.mp hz
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hpair).1
    rcases mem_union.mp he with hl | hr
    · exact apart ((mem_inside.mp hl).2 (by simp [pair])) hy
    · exact apart hx ((mem_inside.mp hr).2 (by simp [pair]))
  have injection : Set.InjOn pair (↑Z : Set (V n × V n)) := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq he
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1
    obtain ⟨hx', hy'⟩ := mem_product.mp (mem_filter.mp (mem_coe.mp hq)).1
    change ({x, y} : Finset (V n)) = {x', y'} at he
    have hxmem : x ∈ ({x', y'} : Finset (V n)) := by
      rw [← he]
      simp
    have hymem : y ∈ ({x', y'} : Finset (V n)) := by
      rw [← he]
      simp
    simp only [mem_insert, mem_singleton] at hxmem hymem
    rcases hxmem with ex | ex
    · rcases hymem with ey | ey
      · exact False.elim (apart (ey ▸ hx') hy)
      · exact Prod.ext ex ey
    · exact False.elim (apart hx (ex ▸ hy'))
  change (insidePairs (X ∪ Y)).card = L.card + R.card + Z.card
  rw [split, card_union_of_disjoint cross, card_union_of_disjoint LR, card_image_of_injOn injection]

theorem count_le_choose {n : ℕ} (A : Finset (V n)) : count A ≤ A.card.choose 2 := by
  classical
  rw [← card_powersetCard]
  change (insidePairs A).card ≤ _
  apply card_le_card
  intro e he
  obtain ⟨he, hs⟩ := mem_inside.mp he
  exact mem_powersetCard.mpr ⟨hs, (mem_edges.mp he).1⟩

@[simp] theorem count_empty {n : ℕ} : count (∅ : Finset (V n)) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using count_le_choose (∅ : Finset (V n)))

@[simp] theorem count_singleton {n : ℕ} (x : V n) : count ({x} : Finset (V n)) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using count_le_choose ({x} : Finset (V n)))

theorem count_insert {n : ℕ} {X : Finset (V n)} {y : V n} (hy : y ∉ X) :
    count (insert y X) = count X + (X.filter (fun x => ¬ Grid x y)).card := by
  classical
  have hd : Disjoint X ({y} : Finset (V n)) := disjoint_left.mpr (by simpa using hy)
  have hu : insert y X = X ∪ {y} := by ext z; simp
  let embed : V n ↪ V n × V n := ⟨fun x => (x, y), fun _ _ h => congrArg Prod.fst h⟩
  have hf : ((X ×ˢ ({y} : Finset (V n))).filter (fun p => ¬ Grid p.1 p.2)) =
      (X.filter (fun x => ¬ Grid x y)).map embed := by
    ext ⟨a, b⟩
    rw [mem_filter, mem_product, mem_map]
    constructor
    · rintro ⟨⟨ha, hb⟩, hg⟩
      have hb' : b = y := mem_singleton.mp hb
      subst b
      exact ⟨a, mem_filter.mpr ⟨ha, hg⟩, rfl⟩
    · rintro ⟨a', hp, he⟩
      obtain ⟨ha, hg⟩ := mem_filter.mp hp
      change (a', y) = (a, b) at he
      cases he
      exact ⟨⟨ha, mem_singleton_self _⟩, hg⟩
  rw [hu, count_union hd, count_singleton, Nat.add_zero, hf, card_map]

theorem count_independent {n : ℕ} {X : Finset (V n)}
    (h : ∀ x ∈ X, ∀ y ∈ X, ¬ Grid x y) : count X = X.card.choose 2 := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x X hx ih =>
    have hX : ∀ a ∈ X, ∀ b ∈ X, ¬ Grid a b :=
      fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    have he : X.filter (fun a => ¬ Grid a x) = X := filter_true_of_mem
      (fun a ha => h a (mem_insert_of_mem ha) x (mem_insert_self _ _))
    rw [count_insert hx, ih hX, he, card_insert_of_notMem hx]
    simp [Nat.choose_succ_succ, Nat.add_comm]

theorem price_split {n : ℕ} {X Y : Finset (V n)} (hXY : Disjoint X Y) :
    price (X ∪ Y) = 1 + X.card + Y.card + (count X + count Y +
      (X.card * Y.card - ((X ×ˢ Y).filter (fun p => Grid p.1 p.2)).card)) := by
  classical
  have h := card_filter_add_card_filter_not (s := X ×ˢ Y) (fun p => Grid p.1 p.2)
  rw [card_product] at h
  rw [price, card_union_of_disjoint hXY, count_union hXY]
  omega

theorem count_mono {n : ℕ} {X Y : Finset (V n)} (h : X ⊆ Y) : count X ≤ count Y := by
  change (insidePairs X).card ≤ (insidePairs Y).card
  exact card_le_card (fun _ he => mem_inside.mpr
    ⟨(mem_inside.mp he).1, (mem_inside.mp he).2.trans h⟩)

theorem price_mono {n : ℕ} {X Y : Finset (V n)} (h : X ⊆ Y) : price X ≤ price Y := by
  exact Nat.add_le_add (Nat.add_le_add_left (card_le_card h) 1) (count_mono h)

theorem budget3_pair {n : ℕ} {x y : V n} (hne : x ≠ y) :
    price ({x, y} : Finset (V n)) ≤ 3 ↔ Grid x y := by
  classical
  have hm : x ∉ ({y} : Finset (V n)) := by simp [hne]
  change price (insert x ({y} : Finset (V n))) ≤ 3 ↔ _
  rw [price, card_insert_of_notMem hm, card_singleton, count_insert hm, count_singleton]
  simp [grid_symm (x := y) (y := x)]

theorem budget3_many {n : ℕ} {X Y : Finset (V n)} (hd : Disjoint X Y)
    (hx : 2 ≤ X.card) (valid : price X ≤ 3) :
    price (X ∪ Y) ≤ 3 ↔ Y = ∅ := by
  constructor
  · intro h
    have sz := card_union_of_disjoint hd
    unfold price at h
    exact card_eq_zero.mp (by omega)
  · rintro rfl
    simpa using valid

theorem budget3_lonely {n : ℕ} {x : V n} {Y : Finset (V n)}
    (hd : x ∉ Y) (neighbors : ∀ y ∈ Y, ¬ Grid x y) :
    price (({x} : Finset (V n)) ∪ Y) ≤ 3 ↔ Y = ∅ := by
  constructor
  · intro h
    by_contra hY
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hY
    have sub : ({x, y} : Finset (V n)) ⊆ {x} ∪ Y :=
      pair_subset_aux (mem_union_left _ (mem_singleton_self _)) (mem_union_right _ hy)
    have ne : x ≠ y := by
      rintro rfl
      exact hd hy
    exact neighbors y hy ((budget3_pair ne).mp ((price_mono sub).trans h))
  · rintro rfl
    simp [price]

end PEqualNP.Outside.L_pcx_658.Core

namespace PEqualNP.Outside.L_pcx_658.Core

open scoped BigOperators

structure Crossing {n : ℕ} (S : Finset (V n)) (k : ℕ) where
  left : Fin k → V n
  right : Fin k → V n
  left_in : ∀ i, left i ∈ S
  right_out : ∀ i, right i ∉ S
  pair_grid : ∀ i, Grid (left i) (right i)
  left_inj : Function.Injective left
  left_quiet : ∀ i j, i ≠ j → ¬ Grid (left i) (left j)
  cross_quiet : ∀ i j, i ≠ j → ¬ Grid (left i) (right j)

private theorem transition {n : ℕ} (f : Fin n → Bool) {u v : Fin n}
    (different : f u ≠ f v) :
    ∃ a b : Fin n, a.val + 1 = b.val ∧ f a ≠ f b := by
  classical
  by_contra none
  cases n with
  | zero => exact Fin.elim0 u
  | succ n =>
    have all : ∀ i : Fin (n+1), f i = f 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ j hj =>
        have same : f j.castSucc = f j.succ := by
          by_contra no
          exact none ⟨j.castSucc, j.succ, rfl, no⟩
        exact same.symm.trans hj
    exact different ((all u).trans (all v).symm)

private theorem parity_lines {n : ℕ} (T : Finset (Fin n)) :
    ∃ S ⊆ T, T.card ≤ 2*S.card ∧ ∀ i∈S, ∀ j∈S, i.val % 2 = j.val % 2 := by
  let even := T.filter (fun i => i.val % 2 = 0)
  let odd := T.filter (fun i => ¬ i.val % 2 = 0)
  have total : even.card + odd.card = T.card :=
    Finset.card_filter_add_card_filter_not (fun i : Fin n => i.val % 2 = 0)
  by_cases h : odd.card ≤ even.card
  · refine ⟨even, Finset.filter_subset _ _, by omega, ?_⟩
    intro i hi j hj
    exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  · refine ⟨odd, Finset.filter_subset _ _, by omega, ?_⟩
    intro i hi j hj
    have a := (Finset.mem_filter.mp hi).2
    have b := (Finset.mem_filter.mp hj).2
    omega

private def along {n : ℕ} (row : Bool) (i j : Fin n) : V n :=
  if row then (i,j) else (j,i)

private theorem along_grid {n : ℕ} (row : Bool) (i : Fin n) {a b : Fin n}
    (steps : a.val+1=b.val) : Grid (along row i a) (along row i b) := by
  have d : Nat.dist a.val b.val = 1 := by
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  cases row <;> simp [Grid, along, d]

private theorem far_lines {n : ℕ} (row : Bool) {i j : Fin n} (different : i ≠ j)
    (parity : i.val % 2 = j.val % 2) (a b : Fin n) :
    along row i a ≠ along row j b ∧ ¬Grid (along row i a) (along row j b) := by
  have ne : i.val ≠ j.val := fun e => different (Fin.ext e)
  have dist_large : 2 ≤ Nat.dist i.val j.val := by unfold Nat.dist; omega
  cases row <;> simp [along, Grid, different] <;> omega

private theorem matching_lines {n : ℕ} (S : Finset (V n)) (row : Bool) (T : Finset (Fin n))
    (enough : n ≤ 3*T.card)
    (cross : ∀ i∈T, ∃ a b : Fin n, a.val+1=b.val ∧
      (decide (along row i a ∈ S) : Bool) ≠ decide (along row i b ∈ S)) :
    Nonempty (Crossing S ((n+5)/6)) := by
  classical
  obtain ⟨F, sub, cap, parity⟩ := parity_lines T
  have nx : (n+5)/6 ≤ F.card := by omega
  let fin : F ≃ Fin F.card := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  let pick : Fin ((n+5)/6) ↪ F := (Fin.castLEEmb nx).trans fin.symm.toEmbedding
  choose a b step opposites using (fun i : Fin ((n+5)/6) => cross (pick i).val (sub (pick i).property))
  let f (i : Fin ((n+5)/6)) := along row (pick i).val (a i)
  let g (i : Fin ((n+5)/6)) := along row (pick i).val (b i)
  let x (i : Fin ((n+5)/6)) := if f i ∈ S then f i else g i
  let y (i : Fin ((n+5)/6)) := if f i ∈ S then g i else f i
  have other (i : Fin ((n+5)/6)) : (f i ∈ S ↔ g i ∉ S) := by
    classical
    have h := opposites i
    change (decide (f i ∈ S) : Bool) ≠ decide (g i ∈ S) at h
    by_cases left : f i ∈ S <;> by_cases right : g i ∈ S <;> simp_all
  have from_x (i : Fin ((n+5)/6)) : ∃ j : Fin n, x i = along row (pick i).val j := by
    by_cases h : f i ∈ S
    · exact ⟨a i, by simp [x, h, f]⟩
    · exact ⟨b i, by simp [x, h, g]⟩
  have from_y (i : Fin ((n+5)/6)) : ∃ j : Fin n, y i = along row (pick i).val j := by
    by_cases h : f i ∈ S
    · exact ⟨b i, by simp [y, h, g]⟩
    · exact ⟨a i, by simp [y, h, f]⟩
  have separated {i j : Fin ((n+5)/6)} (different : i ≠ j) (u v : Fin n) :=
    far_lines row (fun eq => different (pick.injective (Subtype.ext eq)))
      (parity (pick i).val (pick i).property (pick j).val (pick j).property) u v
  refine ⟨⟨x, y, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    by_cases h : f i ∈ S
    · simp [x, h]
    · have gIn : g i ∈ S := by simpa [h] using (other i).symm
      simpa [x, h] using gIn
  · intro i
    by_cases h : f i ∈ S
    · simpa [y,h] using (other i).mp h
    · simp [y,h]
  · intro i
    have near : Grid (f i) (g i) := along_grid row (pick i).val (step i)
    by_cases h : f i ∈ S
    · simpa [x,y,h] using near
    · simpa [x,y,h] using grid_symm.mp near
  · intro i j eq
    by_contra different
    obtain ⟨u, hu⟩ := from_x i
    obtain ⟨v, hv⟩ := from_x j
    exact (separated different u v).1 (hu.symm.trans (eq.trans hv))
  · intro i j different
    obtain ⟨u, hu⟩ := from_x i
    obtain ⟨v, hv⟩ := from_x j
    rw [hu, hv]
    exact (separated different u v).2
  · intro i j different
    obtain ⟨u, hu⟩ := from_x i
    obtain ⟨v, hv⟩ := from_y j
    rw [hu, hv]
    exact (separated different u v).2

theorem balanced_cut {n : ℕ} (hn : 2 ≤ n) (cuts : Finset (Finset (V n)))
    (tree : Hierarchy cuts) :
    ∃ S ∈ cuts, n*n ≤ 3*S.card ∧ 3*S.card ≤ 2*(n*n) := by
  classical
  let heavy := cuts.filter fun S => 2*(n*n) < 3*S.card
  have npos : 0 < n*n := Nat.mul_pos (by omega) (by omega)
  have top : (Finset.univ : Finset (V n)) ∈ heavy := by
    refine Finset.mem_filter.mpr ⟨tree.1, ?_⟩
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨S, hS, least⟩ := Finset.exists_min_image heavy Finset.card ⟨_,top⟩
  obtain ⟨inTree,weight⟩ := Finset.mem_filter.mp hS
  have sq : 2 ≤ n*n := hn.trans (by simpa using Nat.mul_le_mul_left n (show 1 ≤ n by omega))
  obtain ⟨L, lin, R, rin, separate, eq⟩ := tree.2.2.2 S inTree (by omega)
  have wgt : S.card = L.card+R.card := by rw [← eq, Finset.card_union_of_disjoint separate]
  have leftLarge : 0 < L.card := Finset.card_pos.mpr (tree.2.1 L lin)
  have rightLarge : 0 < R.card := Finset.card_pos.mpr (tree.2.1 R rin)
  have leftCap : 3*L.card ≤ 2*(n*n) := by
    by_contra! lt
    have h := least L (Finset.mem_filter.mpr ⟨lin,lt⟩)
    omega
  have rightCap : 3*R.card ≤ 2*(n*n) := by
    by_contra! lt
    have h := least R (Finset.mem_filter.mpr ⟨rin,lt⟩)
    omega
  by_cases side : n*n ≤ 3*L.card
  · exact ⟨L,lin,side,leftCap⟩
  · exact ⟨R,rin,by omega,rightCap⟩

theorem grid_crossing {n : ℕ} (hn : 2 ≤ n) (S : Finset (V n))
    (left : n*n ≤ 3*S.card) (right : 3*S.card ≤ 2*(n*n)) :
    Nonempty (Crossing S ((n+5)/6)) := by
  classical
  let side (z : V n) : Bool := decide (z ∈ S)
  let mix (i : Fin n) := (∃ j, side (i,j) = false) ∧ (∃ j, side (i,j) = true)
  let T := Finset.univ.filter mix
  have bal (c : Bool) : n*n ≤ 3*((Finset.univ.filter (fun z => side z = c)).card) := by
    cases c
    · have eq : Finset.univ.filter (fun z => side z = false) = Finset.univ \ S := by
        ext x
        simp [side]
      rw [eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have sCap : S.card ≤ n*n := by simpa using Finset.card_le_univ S
      omega
    · have eq : Finset.univ.filter (fun z => side z = true) = S := by
        ext x
        simp [side]
      rwa [eq]
  by_cases rows : n ≤ 3*T.card
  · apply matching_lines S true T rows
    intro i h
    obtain ⟨⟨a, ha⟩,⟨b, hb⟩⟩ := (Finset.mem_filter.mp h).2
    exact transition (fun j => side (i,j)) (fun e => Bool.false_ne_true (ha.symm.trans (e.trans hb)))
  · have pure (c : Bool) : ∃ i : Fin n, ∀ j : Fin n, side (i,j)=c := by
      by_contra none
      have other (i : Fin n) : ∃ j : Fin n, side (i,j) ≠ c := by
        by_contra h
        apply none
        refine ⟨i, fun j => ?_⟩
        by_contra no
        exact h ⟨j,no⟩
      have sub : (Finset.univ.filter (fun z => side z = c)) ⊆
          T ×ˢ (Finset.univ : Finset (Fin n)) := by
        rintro ⟨i,j⟩ hk
        have hit := (Finset.mem_filter.mp hk).2
        obtain ⟨z, hz⟩ := other i
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        change (∃ j, side (i,j)=false) ∧ (∃ j, side (i,j)=true)
        cases c
        · exact ⟨⟨j,hit⟩,⟨z,Bool.eq_true_of_not_eq_false hz⟩⟩
        · exact ⟨⟨z,Bool.eq_false_of_not_eq_true hz⟩,⟨j,hit⟩⟩
      have fewer := Finset.card_le_card sub
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at fewer
      have bound : n*n ≤ (3*T.card)*n := by
        rw [Nat.mul_assoc]
        exact (bal c).trans (Nat.mul_le_mul_left 3 fewer)
      exact rows (Nat.le_of_mul_le_mul_right bound (by omega))
    obtain ⟨a, ha⟩ := pure false
    obtain ⟨b, hb⟩ := pure true
    apply matching_lines S false Finset.univ (by simp; omega)
    intro i _
    exact transition (fun j => side (j,i)) (fun e => Bool.false_ne_true ((ha i).symm.trans (e.trans (hb i))))

end PEqualNP.Outside.L_pcx_658.Core

namespace PEqualNP.Outside.L_pcx_658.Core

open Finset

private theorem singleton_union {α : Type} [DecidableEq α] (A : Finset α) (y : α) :
    A ∪ {y} = insert y A := by
  ext x
  simp

private theorem outside_disjoint {n : ℕ} {S : Finset (V n)} {y : V n} (h : y ∉ S) :
    Disjoint S {y} := by
  simpa [disjoint_left] using h

private theorem singleton_price {n k : ℕ} {S : Finset (V n)} (M : Crossing S k) (i j : Fin k) :
    price ({M.left i} ∪ {M.right j}) ≤ 3 ↔ i = j := by
  classical
  have both : M.right j ≠ M.left i := fun h => M.right_out j (h ▸ M.left_in i)
  have outside : M.right j ∉ ({M.left i} : Finset (V n)) := by simpa using both
  rw [singleton_union, price, card_insert_of_notMem outside, card_singleton,
    count_insert outside, count_singleton]
  by_cases equal : i = j
  · subst j
    simp [M.pair_grid]
  · simp [M.cross_quiet i j equal, equal]

theorem lower_fixed_on_cut {n k B : ℕ} {Q : Finset (V n) → ℕ → Prop}
    (correct : ∀ A b, Q A b ↔ price A ≤ b)
    {cuts : Finset (Finset (V n))} {S : Finset (V n)}
    (hS : S ∈ cuts) (M : Crossing S k) (fits : Fits Q cuts false B) : k ≤ B := by
  classical
  obtain ⟨encode, readout, run⟩ := fits
  let states : Fin k → Fin B := fun i => encode S {M.left i}
  have injection : Function.Injective states := by
    intro i j eq
    have inside (i : Fin k) : ({M.left i} : Finset (V n)) ⊆ S :=
      singleton_subset_iff.mpr (M.left_in i)
    have away : Disjoint S {M.right i} := outside_disjoint (M.right_out i)
    have accepts : Q ({M.left i} ∪ {M.right i}) 3 :=
      (correct _ _).mpr ((singleton_price M i i).mpr rfl)
    have mem : readout S (encode S {M.left i}) {M.right i} 3 :=
      (run S hS _ _ (inside i) away 3 (Or.inr rfl)).mp accepts
    change encode S {M.left i} = encode S {M.left j} at eq
    rw [eq] at mem
    have hit : Q ({M.left j} ∪ {M.right i}) 3 :=
      (run S hS _ _ (inside j) away 3 (Or.inr rfl)).mpr mem
    exact ((singleton_price M j i).mp ((correct _ _).mp hit)).symm
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective states injection

private noncomputable def leftImage {n k : ℕ} {S : Finset (V n)} (M : Crossing S k)
    (U : Finset (Fin k)) : Finset (V n) := U.image M.left

private theorem left_sub {n k : ℕ} {S : Finset (V n)} (M : Crossing S k)
    (U : Finset (Fin k)) : leftImage M U ⊆ S := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact M.left_in i

private theorem left_card {n k : ℕ} {S : Finset (V n)} (M : Crossing S k)
    (U : Finset (Fin k)) : (leftImage M U).card = U.card :=
  card_image_of_injective _ M.left_inj

private theorem left_quiet_set {n k : ℕ} {S : Finset (V n)} (M : Crossing S k)
    (U : Finset (Fin k)) : ∀ x ∈ leftImage M U, ∀ y ∈ leftImage M U, ¬ Grid x y := by
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  by_cases equal : i = j
  · subst j
    exact grid_irrefl _
  · exact M.left_quiet i j equal

private theorem cross_filter {n k : ℕ} {S : Finset (V n)} (M : Crossing S k)
    (U : Finset (Fin k)) (j : Fin k) :
    (leftImage M U).filter (fun x => ¬Grid x (M.right j)) = leftImage M (U.erase j) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨hi,hgrid⟩ := mem_filter.mp hv
    obtain ⟨i,inU,rfl⟩ := mem_image.mp hi
    have different : i ≠ j := fun eq => hgrid (eq.symm ▸ M.pair_grid j)
    exact mem_image.mpr ⟨i, mem_erase.mpr ⟨different,inU⟩, rfl⟩
  · intro hv
    obtain ⟨i,ink,rfl⟩ := mem_image.mp hv
    obtain ⟨different,inU⟩ := mem_erase.mp ink
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,inU,rfl⟩, M.cross_quiet i j different⟩

private theorem empty_price {n k : ℕ} {S : Finset (V n)} (M : Crossing S k)
    (U : Finset (Fin k)) : price (leftImage M U) = 1 + U.card + U.card.choose 2 := by
  rw [price, count_independent (left_quiet_set M U), left_card]

private theorem single_extension_price {n k : ℕ} {S : Finset (V n)} (M : Crossing S k)
    (U : Finset (Fin k)) (j : Fin k) :
    price (leftImage M U ∪ {M.right j}) = price (leftImage M U) + 1 + (U.erase j).card := by
  classical
  have hy : M.right j ∉ leftImage M U := fun h => M.right_out j (left_sub M U h)
  rw [singleton_union, price, card_insert_of_notMem hy, count_insert hy, cross_filter, price]
  simp only [left_card]
  omega

theorem lower_all_on_cut {n k B : ℕ} {Q : Finset (V n) → ℕ → Prop}
    (correct : ∀ A b, Q A b ↔ price A ≤ b)
    {cuts : Finset (Finset (V n))} {S : Finset (V n)}
    (hS : S ∈ cuts) (M : Crossing S k) (fits : Fits Q cuts true B) : 2^k ≤ B := by
  classical
  obtain ⟨encode, readout, run⟩ := fits
  let states : Finset (Fin k) → Fin B := fun U => encode S (leftImage M U)
  have injection : Function.Injective states := by
    intro U W eq
    change encode S (leftImage M U) = encode S (leftImage M W) at eq
    have same (Y : Finset (V n)) (away : Disjoint S Y) :
        price (leftImage M U ∪ Y) = price (leftImage M W ∪ Y) := by
      have test (b : ℕ) : price (leftImage M U ∪ Y) ≤ b ↔ price (leftImage M W ∪ Y) ≤ b := by
        rw [← correct, ← correct, run S hS _ Y (left_sub M U) away b (Or.inl rfl),
          run S hS _ Y (left_sub M W) away b (Or.inl rfl), eq]
      exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)
    have empty := same ∅ (by simp)
    simp only [union_empty] at empty
    have size : U.card = W.card := by
      have h := (empty_price M U).symm.trans (empty.trans (empty_price M W))
      by_contra difference
      rcases lt_or_gt_of_ne difference with small | large
      · have hc := Nat.choose_le_choose 2 small.le
        omega
      · have hc := Nat.choose_le_choose 2 large.le
        omega
    apply Finset.ext
    intro j
    have h := same {M.right j} (outside_disjoint (M.right_out j))
    rw [single_extension_price, single_extension_price, empty] at h
    have erased : (U.erase j).card = (W.erase j).card := by omega
    constructor
    · intro uj
      by_contra wj
      rw [card_erase_of_mem uj, erase_eq_of_notMem wj, ← size] at erased
      have nonzero := card_pos.mpr ⟨j,uj⟩
      omega
    · intro wj
      by_contra uj
      rw [card_erase_of_mem wj, erase_eq_of_notMem uj, size] at erased
      have nonzero := card_pos.mpr ⟨j,wj⟩
      omega
  simpa only [Fintype.card_finset, Fintype.card_fin] using Fintype.card_le_of_injective states injection

theorem lower {n : ℕ} (hn : 2 ≤ n) (Q : Finset (V n) → ℕ → Prop)
    (correct : ∀ A b, Q A b ↔ price A ≤ b) :
    ∀ cuts, Hierarchy cuts → ∀ B,
      (Fits Q cuts false B → (n+5)/6 ≤ B) ∧ (Fits Q cuts true B → 2^((n+5)/6) ≤ B) := by
  intro cuts tree B
  obtain ⟨S, present, lo, hi⟩ := balanced_cut hn cuts tree
  obtain ⟨M⟩ := grid_crossing hn S lo hi
  exact ⟨lower_fixed_on_cut correct present M, lower_all_on_cut correct present M⟩

end PEqualNP.Outside.L_pcx_658.Core

namespace PEqualNP.Outside.L_pcx_658.Core

def UpperClaim : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ Q : Finset (V n) → ℕ → Prop,
    (∀ A b, Q A b ↔ price A ≤ b) →
    ∃ cuts, Hierarchy cuts ∧ Fits Q cuts false (2*n+3) ∧
      Fits Q cuts true ((n*n+1)*(n*n*(n*n)+1)*2^(2*n))

theorem assemble (upper : UpperClaim) :
    ∀ n : ℕ, 2 ≤ n → ∀ Q : Finset (V n) → ℕ → Prop,
      (∀ A b, Q A b ↔ price A ≤ b) →
      (∃ cuts, Hierarchy cuts ∧ Fits Q cuts false (2*n+3) ∧
        Fits Q cuts true ((n*n+1)*(n*n*(n*n)+1)*2^(2*n))) ∧
      ∀ cuts, Hierarchy cuts → ∀ B,
        (Fits Q cuts false B → (n+5)/6 ≤ B) ∧
        (Fits Q cuts true B → 2^((n+5)/6) ≤ B) := by
  intro n hn Q correct
  exact ⟨upper hn Q correct, lower hn Q correct⟩

end PEqualNP.Outside.L_pcx_658.Core

namespace PEqualNP.Outside.L_pcx_658.Upper

open PEqualNP.Outside.L_pcx_658.Core

private abbrev order (n : ℕ) : V n ≃ Fin (n*n) := finProdFinEquiv

private def initialSegment (n t : ℕ) : Finset (V n) :=
  Finset.univ.filter (fun x ↦ (order n x).val < t)

private theorem mem_prefix {n t : ℕ} {x : V n} :
    x ∈ initialSegment n t ↔ (order n x).val < t := by
  simp [initialSegment]

private theorem prefix_subset {n s t : ℕ} (h : s ≤ t) : initialSegment n s ⊆ initialSegment n t :=
  fun _ hx ↦ mem_prefix.mpr ((mem_prefix.mp hx).trans_le h)

private theorem prefix_card {n t : ℕ} (h : t ≤ n*n) : (initialSegment n t).card = t := by
  have description : initialSegment n t =
      (Finset.univ.filter (fun x : Fin (n*n) ↦ x.val < t)).map (order n).symm.toEmbedding := by
    ext x
    simp only [mem_prefix, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · intro rank
      exact ⟨order n x, rank, (order n).symm_apply_apply x⟩
    · rintro ⟨j, lt, rfl⟩
      simpa only [Equiv.apply_symm_apply] using lt
  rw [description, Finset.card_map, Fin.card_filter_val_lt, min_eq_right h]

private theorem prefix_univ (n : ℕ) : initialSegment n (n*n) = Finset.univ := by
  ext x
  simp only [mem_prefix, Finset.mem_univ, iff_true]
  exact (order n x).isLt

private theorem prefix_step {n t : ℕ} (ht : t < n*n) :
    initialSegment n t ∪ {(order n).symm ⟨t,ht⟩} = initialSegment n (t+1) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, mem_prefix]
  have position : x = (order n).symm ⟨t,ht⟩ ↔ (order n x).val = t := by
    constructor
    · rintro rfl
      exact congrArg Fin.val ((order n).apply_symm_apply ⟨t,ht⟩)
    · intro e
      apply (order n).injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext e
  rw [position]
  omega

private def comb (n : ℕ) : Finset (Finset (V n)) :=
  (Finset.univ.image (fun x : V n ↦ {x})) ∪ (Finset.Icc 1 (n*n)).image (initialSegment n)

private theorem member_comb {n : ℕ} {S : Finset (V n)} :
    S ∈ comb n ↔ (∃ x : V n, {x} = S) ∨ (∃ t : ℕ, 1 ≤ t ∧ t ≤ n*n ∧ initialSegment n t = S) := by
  simp only [comb, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc,
    and_assoc]

private theorem comb_hierarchy {n : ℕ} (hn : 2 ≤ n) : Hierarchy (comb n) := by
  have pos : 1 ≤ n*n := Nat.mul_pos (by omega : 0<n) (by omega : 0<n)
  refine ⟨member_comb.mpr (Or.inr ⟨n*n,pos,le_rfl,prefix_univ n⟩), ?_, ?_, ?_⟩
  · intro S hS
    rcases member_comb.mp hS with ⟨x,rfl⟩ | ⟨t,ht,hm,rfl⟩
    · exact Finset.singleton_nonempty x
    · exact Finset.card_pos.mp (by rw [prefix_card hm]; omega)
  · have isolated (x : V n) (T : Finset (V n)) : {x} ⊆ T ∨ Disjoint {x} T := by
      by_cases hx : x∈T
      · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
      · exact Or.inr (Finset.disjoint_singleton_left.mpr hx)
    intro S hS T hT
    rcases member_comb.mp hS with ⟨x,rfl⟩ | ⟨s,_,_,rfl⟩
    · exact (isolated x T).imp id Or.inr
    · rcases member_comb.mp hT with ⟨x,rfl⟩ | ⟨t,_,_,rfl⟩
      · exact Or.inr ((isolated x (initialSegment n s)).imp id (fun h ↦ h.symm))
      · rcases le_total s t with le | le
        · exact Or.inl (prefix_subset le)
        · exact Or.inr (Or.inl (prefix_subset le))
  · intro S hS large
    rcases member_comb.mp hS with ⟨x,rfl⟩ | ⟨t,_,ht,rfl⟩
    · simp at large
    · have two : 2≤t := by rwa [prefix_card ht] at large
      let k := t-1
      have km : k<n*n := by dsimp [k]; omega
      let x : V n := (order n).symm ⟨k,km⟩
      have kout : x ∉ initialSegment n k := by
        simp only [mem_prefix, x, Equiv.apply_symm_apply, lt_self_iff_false, not_false_eq_true]
      have split : initialSegment n k ∪ {x} = initialSegment n t := by
        have hk : k+1=t := by dsimp [k]; omega
        rw [prefix_step km, hk]
      exact ⟨initialSegment n k, member_comb.mpr (Or.inr ⟨k,by dsimp [k]; omega,km.le,rfl⟩),
        {x}, member_comb.mpr (Or.inl ⟨x,rfl⟩), Finset.disjoint_singleton_right.mpr kout, split⟩

private noncomputable def frontier {n : ℕ} (S : Finset (V n)) : Finset (V n) := by
  classical
  exact S.filter (fun x ↦ ∃ y : V n, y ∉ S ∧ Grid x y)

private theorem mem_frontier {n : ℕ} {S : Finset (V n)} {x : V n} :
    x ∈ frontier S ↔ x ∈ S ∧ ∃ y : V n, y ∉ S ∧ Grid x y := by
  simp [frontier]

private theorem rank_near {n : ℕ} {x y : V n} (g : Grid x y) :
    (order n y).val ≤ (order n x).val + n := by
  change y.2.val + n*y.1.val ≤ x.2.val + n*x.1.val + n
  have yrange := y.1.isLt
  unfold Grid at g
  by_cases h : Nat.dist x.1.val y.1.val = 0
  · have row := Nat.eq_of_dist_eq_zero h
    have col := Nat.dist_tri_right x.2.val y.2.val
    rw [row]
    omega
  · have same := Nat.eq_of_dist_eq_zero (show Nat.dist x.2.val y.2.val=0 by omega)
    have dy : y.1.val ≤ x.1.val+1 := by
      have close := Nat.dist_tri_right x.1.val y.1.val
      omega
    have rows := Nat.mul_le_mul_left n dy
    rw [Nat.mul_add, Nat.mul_one] at rows
    rw [same]
    omega

private theorem frontier_card_prefix (n t : ℕ) : (frontier (initialSegment n t)).card ≤ n := by
  let pos (x : V n) := (order n x).val
  have pinj : Function.Injective pos := fun _ _ e ↦ (order n).injective (Fin.ext e)
  have sub : (frontier (initialSegment n t)).image pos ⊆ Finset.Ico (t-n) t := by
    intro i hi
    obtain ⟨x, hfront, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hinside, y, hout, hg⟩ := mem_frontier.mp hfront
    have down := mem_prefix.mp hinside
    have up : t ≤ (order n y).val := Nat.le_of_not_gt (fun h ↦ hout (mem_prefix.mpr h))
    have near := rank_near hg
    apply Finset.mem_Ico.mpr
    change t-n ≤ (order n x).val ∧ (order n x).val < t
    omega
  calc
    (frontier (initialSegment n t)).card = ((frontier (initialSegment n t)).image pos).card :=
      (Finset.card_image_of_injective _ pinj).symm
    _ ≤ (Finset.Ico (t-n) t).card := Finset.card_le_card sub
    _ ≤ n := by rw [Nat.card_Ico]; omega

private theorem comb_frontier {n : ℕ} (hn : 2 ≤ n) {S : Finset (V n)} (hS : S ∈ comb n) :
    (frontier S).card ≤ 2*n := by
  rcases member_comb.mp hS with ⟨x,rfl⟩ | ⟨t,_,_,rfl⟩
  · have sub : frontier ({x} : Finset (V n)) ⊆ {x} := fun _ hx ↦ (mem_frontier.mp hx).1
    have card := Finset.card_le_card sub
    rw [Finset.card_singleton] at card
    omega
  · have bound := frontier_card_prefix n t
    omega

private theorem fits_of_states {n B : ℕ} (positive : 0 < B) (Q : Finset (V n) → ℕ → Prop)
    (cuts : Finset (Finset (V n))) (all : Bool) (State : Finset (V n) → Type)
    [∀ S, Fintype (State S)] (summarize : ∀ S, Finset (V n) → State S)
    (answer : ∀ S, State S → Finset (V n) → ℕ → Prop)
    (cap : ∀ S ∈ cuts, Fintype.card (State S) ≤ B)
    (correct : ∀ S ∈ cuts, ∀ X Y, X ⊆ S → Disjoint S Y → ∀ b, (all=true ∨ b=3) →
      (Q (X∪Y) b ↔ answer S (summarize S X) Y b)) : Fits Q cuts all B := by
  classical
  let emb (S : Finset (V n)) (hS : S ∈ cuts) : State S ↪ Fin B :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using cap S hS))
  let encode (S X : Finset (V n)) : Fin B :=
    if hS : S∈cuts then emb S hS (summarize S X) else ⟨0,positive⟩
  let readout (S : Finset (V n)) (j : Fin B) (Y : Finset (V n)) (b : ℕ) : Prop :=
    if hS : S∈cuts then ∃ st : State S, emb S hS st = j ∧ answer S st Y b else False
  refine ⟨encode, readout, ?_⟩
  intro S hS X Y hX hY b budget
  rw [correct S hS X Y hX hY b budget]
  simp only [readout, encode, dite_eq_left hS]
  constructor
  · intro yes
    exact ⟨summarize S X,rfl,yes⟩
  · rintro ⟨st, same, yes⟩
    rwa [← (emb S hS).injective same]

private theorem price_pair {n : ℕ} {x y : V n} (different : x ≠ y) :
    price (({x} : Finset (V n)) ∪ {y}) ≤ 3 ↔ Grid x y := by
  have joined : ({x} : Finset (V n)) ∪ {y} = {x,y} := by ext z; simp
  rw [joined, budget3_pair different]

private theorem extend_singleton {n : ℕ} (x : V n) (Y : Finset (V n)) (outside : x ∉ Y) :
    price (({x} : Finset (V n)) ∪ Y) ≤ 3 ↔ Y = ∅ ∨ ∃ y, Y = {y} ∧ Grid x y := by
  constructor
  · intro yes
    by_cases empty : Y = ∅
    · exact Or.inl empty
    have d : Disjoint ({x} : Finset (V n)) Y := Finset.disjoint_singleton_left.mpr outside
    have single : Y.card = 1 := by
      have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      have limit := yes
      rw [price, Finset.card_union_of_disjoint d, Finset.card_singleton] at limit
      omega
    obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp single
    exact Or.inr ⟨y,rfl,(price_pair (by simpa using outside)).mp yes⟩
  · rintro (rfl | ⟨y,rfl,hy⟩)
    · simp [price]
    · exact (price_pair (by simpa using outside)).mpr hy

private abbrev Front {n : ℕ} (S : Finset (V n)) := {x : V n // x ∈ frontier S}

private abbrev ThreeState {n : ℕ} (S : Finset (V n)) := Fin 3 ⊕ Front S

private noncomputable def threeCode {n : ℕ} (S X : Finset (V n)) : ThreeState S := by
  classical
  exact if X=∅ then .inl 0 else if h : X.card=1 then
    let x := Classical.choose (Finset.card_eq_one.mp h)
    if hx : x ∈ frontier S then .inr ⟨x,hx⟩ else .inl 1
  else if price X≤3 then .inl 1 else .inl 2

private def threeAnswer {n : ℕ} (S : Finset (V n)) : ThreeState S → Finset (V n) → ℕ → Prop
  | .inl i, Y, _ => if i=0 then price Y≤3 else if i=1 then Y=∅ else False
  | .inr x, Y, _ => Y=∅ ∨ ∃ y, Y={y} ∧ Grid x.val y

private theorem three_spec {n : ℕ} {S X Y : Finset (V n)} (hX : X ⊆ S) (hY : Disjoint S Y) :
    price (X∪Y)≤3 ↔ threeAnswer S (threeCode S X) Y 3 := by
  classical
  have d : Disjoint X Y := hY.mono_left hX
  unfold threeCode
  by_cases empty : X=∅
  · simp [empty, threeAnswer]
  rw [ite_eq_right empty]
  by_cases one : X.card=1
  · rw [dite_eq_left one]
    let x := Classical.choose (Finset.card_eq_one.mp one)
    have single : X = {x} := Classical.choose_spec (Finset.card_eq_one.mp one)
    have xin : x∈S := hX (by simp [single])
    have xout : x∉Y := Finset.disjoint_left.mp hY xin
    change (price (X∪Y)≤3 ↔
      threeAnswer S (if hx : x ∈ frontier S then .inr ⟨x,hx⟩ else .inl 1) Y 3)
    rw [single]
    by_cases front : x ∈ frontier S
    · simpa [front, threeAnswer] using extend_singleton x Y xout
    · have neighbors (y : V n) (yin : y∈Y) : ¬Grid x y := by
        intro edge
        have out : y∉S := fun inS ↦ Finset.disjoint_left.mp hY inS yin
        exact front (mem_frontier.mpr ⟨xin,y,out,edge⟩)
      simpa [front, threeAnswer] using budget3_lonely xout neighbors
  · rw [dite_eq_right one]
    by_cases fits : price X≤3
    · have many : 2≤X.card := by
        have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
        omega
      simpa [fits, threeAnswer] using budget3_many d many fits
    · simp only [ite_eq_right fits, threeAnswer,
        show ¬ ((2 : Fin 3) = 0) by decide, show ¬ ((2 : Fin 3) = 1) by decide, ite_false, iff_false]
      intro allows
      exact fits ((price_mono Finset.subset_union_left).trans allows)

private theorem ncard_bound {n : ℕ} (X : Finset (V n)) : X.card ≤ n*n := by
  simpa only [V, Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ X

private theorem count_bound {n : ℕ} (X : Finset (V n)) : count X ≤ (n*n)*(n*n) := by
  have bound := ncard_bound X
  calc
    count X ≤ X.card.choose 2 := count_le_choose X
    _ ≤ X.card^2 := Nat.choose_le_pow _ _
    _ ≤ (n*n)*(n*n) := by rw [pow_two]; exact Nat.mul_le_mul bound bound

private abbrev AllState {n : ℕ} (S : Finset (V n)) :=
  Fin (n*n+1) × Fin (n*n*(n*n)+1) × (Front S → Bool)

private noncomputable def allCode {n : ℕ} (S X : Finset (V n)) : AllState S :=
  ⟨⟨X.card,Nat.lt_succ_of_le (ncard_bound X)⟩, ⟨count X,Nat.lt_succ_of_le (count_bound X)⟩,
    fun x ↦ decide (x.val ∈ X)⟩

private noncomputable def selected {n : ℕ} (S : Finset (V n)) (f : Front S → Bool) :
    Finset (V n) := by
  classical
  exact (frontier S).filter (fun x ↦ ∃ h : x ∈ frontier S, f ⟨x,h⟩ = true)

private theorem selected_allCode {n : ℕ} (S X : Finset (V n)) :
    selected S (allCode S X).2.2 = X ∩ frontier S := by
  classical
  ext x
  simp only [selected, Finset.mem_filter, Finset.mem_inter, allCode, decide_eq_true_eq]
  constructor
  · rintro ⟨right,_,left⟩
    exact ⟨left,right⟩
  · rintro ⟨left,right⟩
    exact ⟨right,right,left⟩

private def crossing {n : ℕ} (X Y : Finset (V n)) : ℕ :=
  ((X ×ˢ Y).filter (fun p ↦ Grid p.1 p.2)).card

private theorem crossing_visible {n : ℕ} {S X Y : Finset (V n)} (hX : X ⊆ S) (hY : Disjoint S Y) :
    crossing X Y = crossing (X ∩ frontier S) Y := by
  unfold crossing
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
  constructor
  · rintro ⟨⟨px,py⟩,edge⟩
    have out : p.2 ∉ S := fun yin ↦ Finset.disjoint_left.mp hY yin py
    exact ⟨⟨⟨px,mem_frontier.mpr ⟨hX px,p.2,out,edge⟩⟩,py⟩,edge⟩
  · rintro ⟨⟨⟨px,_⟩,py⟩,edge⟩
    exact ⟨⟨px,py⟩,edge⟩

private noncomputable def allAnswer {n : ℕ} (S : Finset (V n)) (st : AllState S)
    (Y : Finset (V n)) (b : ℕ) : Prop :=
  1 + st.1.val + Y.card + (st.2.1.val + count Y +
    (st.1.val * Y.card - crossing (selected S st.2.2) Y)) ≤ b

private theorem all_spec {n b : ℕ} {S X Y : Finset (V n)} (hX : X ⊆ S) (hY : Disjoint S Y) :
    price (X∪Y)≤b ↔ allAnswer S (allCode S X) Y b := by
  rw [allAnswer, selected_allCode, ← crossing_visible hX hY, price_split (hY.mono_left hX)]
  rfl

theorem upper {n : ℕ} (hn : 2≤n) (Q : Finset (V n) → ℕ → Prop)
    (correct : ∀ X b, Q X b ↔ price X≤b) :
    ∃ cuts, Hierarchy cuts ∧ Fits Q cuts false (2*n+3) ∧
      Fits Q cuts true ((n*n+1)*(n*n*(n*n)+1)*2^(2*n)) := by
  classical
  refine ⟨comb n, comb_hierarchy hn, ?_, ?_⟩
  · apply fits_of_states (by omega) Q (comb n) false ThreeState threeCode threeAnswer
    · intro S hS
      have bound := comb_frontier hn hS
      simp only [ThreeState, Front, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · intro S _ X Y hX hY b budget
      have eq : b=3 := budget.resolve_left (by decide)
      subst b
      exact (correct _ _).trans (three_spec hX hY)
  · have positive : 0 < (n*n+1)*(n*n*(n*n)+1)*2^(2*n) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos (by decide))
    apply fits_of_states positive Q (comb n) true AllState allCode allAnswer
    · intro S hS
      simp only [AllState, Front, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_coe, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (comb_frontier hn hS))
    · intro S _ X Y hX hY b _
      exact (correct _ _).trans (all_spec hX hY)

end PEqualNP.Outside.L_pcx_658.Upper

theorem PEqualNP.Outside.L_pcx_658 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : ℕ, 2 ≤ n →
  let V := Fin n × Fin n
  let m := n*n
  let k := (n+5)/6
  let grid := fun x y : V =>
    Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1
  let E := (Finset.univ : Finset (Finset V)).filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid x y)
  ∀ Q : Finset V → ℕ → Prop,
    (∀ A b, Q A b ↔ 1 + A.card + (E.filter (fun e => e ⊆ A)).card ≤ b) →
    let hierarchy := fun cuts : Finset (Finset V) => Finset.univ ∈ cuts ∧
        (∀ S ∈ cuts, S.Nonempty) ∧
        (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
        (∀ S ∈ cuts, 2 ≤ S.card →
          ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S)
    let fits := fun (cuts : Finset (Finset V)) (allBudgets : Bool) (B : ℕ) =>
        ∃ (encode : Finset V → Finset V → Fin B)
          (readout : Finset V → Fin B → Finset V → ℕ → Prop),
          ∀ S ∈ cuts, ∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
            ∀ b, (allBudgets = true ∨ b = 3) →
              (Q (X ∪ Y) b ↔ readout S (encode S X) Y b)
    (∃ cuts, hierarchy cuts ∧ fits cuts false (2*n+3) ∧
       fits cuts true ((m+1)*(m*m+1)*2^(2*n))) ∧
      ∀ cuts, hierarchy cuts → ∀ B : ℕ,
        (fits cuts false B → k ≤ B) ∧ (fits cuts true B → 2^k ≤ B)) := by
  dsimp only
  intro n hn Q correct
  have priceCorrect : ∀ A b, Q A b ↔ PEqualNP.Outside.L_pcx_658.Core.price A ≤ b := by
    intro A b
    unfold PEqualNP.Outside.L_pcx_658.Core.price PEqualNP.Outside.L_pcx_658.Core.count
      PEqualNP.Outside.L_pcx_658.Core.E PEqualNP.Outside.L_pcx_658.Core.Grid
    convert correct A b using 5
  have assembled := PEqualNP.Outside.L_pcx_658.Core.assemble PEqualNP.Outside.L_pcx_658.Upper.upper n hn Q priceCorrect
  unfold PEqualNP.Outside.L_pcx_658.Core.Hierarchy PEqualNP.Outside.L_pcx_658.Core.Fits at assembled
  convert assembled using 32
