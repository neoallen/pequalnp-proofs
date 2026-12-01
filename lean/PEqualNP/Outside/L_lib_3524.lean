import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3524

open scoped BigOperators

def bit (m : Nat) (v : Bool) : ZMod m := if v then 1 else 0

def InHull (m : Nat) {n : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod m,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit m (p i)) = bit m (x i)

noncomputable def hull (m : Nat) {n : Nat} (R : Finset (Fin n → Bool)) :
    Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool) (fun x => InHull m R x)
    (fun x => Classical.propDecidable (InHull m R x)) Finset.univ

theorem member_in_hull (m : Nat) {n : Nat} (R : Finset (Fin n → Bool))
    (x : Fin n → Bool) (hx : x ∈ R) : InHull m R x := by
  classical
  let c : (Fin n → Bool) → ZMod m := fun p => if p = x then 1 else 0
  refine ⟨c, ?_, ?_⟩
  · rw [Finset.sum_eq_single x]
    · simp [c]
    · intro p _ h
      simp [c, h]
    · exact fun h => False.elim (h hx)
  · intro i
    rw [Finset.sum_eq_single x]
    · simp [c]
    · intro p _ h
      simp [c, h]
    · exact fun h => False.elim (h hx)

theorem outside_of_separator (m : Nat) {n : Nat} (R : Finset (Fin n → Bool))
    (x : Fin n → Bool) (u : ZMod m) (w : Fin n → ZMod m)
    (zero_on_relation : ∀ p ∈ R, u + ∑ i, w i * bit m (p i) = 0)
    (nonzero_at_x : u + ∑ i, w i * bit m (x i) ≠ 0) : ¬ InHull m R x := by
  rintro ⟨c, hsum, hbit⟩
  have zero : ∑ p ∈ R, c p * (u + ∑ i, w i * bit m (p i)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [zero_on_relation p hp, mul_zero]
  have expansion :
      (∑ p ∈ R, c p * (u + ∑ i, w i * bit m (p i))) =
        u * (∑ p ∈ R, c p) + ∑ i, w i * (∑ p ∈ R, c p * bit m (p i)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro p _
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro p _
      ring
  rw [expansion, hsum, mul_one] at zero
  apply nonzero_at_x
  simpa only [hbit] using zero

theorem hull_eq_of_exclusion (m : Nat) {n : Nat} (R : Finset (Fin n → Bool))
    (exclude : ∀ x ∉ R, ¬ InHull m R x) : hull m R = R := by
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hit
    by_contra outside
    exact exclude x outside hit
  · exact member_in_hull m R x

theorem hull_ne_of_witness (m : Nat) {n : Nat} (R : Finset (Fin n → Bool))
    (x : Fin n → Bool) (outside : x ∉ R) (hit : InHull m R x) : hull m R ≠ R := by
  classical
  intro equal
  apply outside
  rw [← equal]
  exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hit⟩


def rel : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem result : hull 2 rel ≠ rel := by
  apply hull_ne_of_witness _ _ ![true, false, false]
  · decide +kernel
  · refine ⟨fun p => if p = ![false, false, false] then 1 else if p = ![false, true, false] then 1 else if p = ![true, true, false] then 1 else 0, ?_, ?_⟩
    · decide +kernel
    · decide +kernel

end PEqualNP.Outside.L_lib_3524

theorem PEqualNP.Outside.L_lib_3524 :
  (
    ¬ (
      let rel : Finset (Fin 3 → Bool) :=
        Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1))
      let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
      let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
        ∃ c : (Fin 3 → Bool) → ZMod k,
          (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
      let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
        @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
          Finset.univ
      hull 2 rel = rel
    )
  ) := by
  exact PEqualNP.Outside.L_lib_3524.result
