import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_127597__k12

namespace L127597.Fixed597.Lift

abbrev PortPair := Nat × Nat

structure Model where
  nodes : List PortPair
  flip : Bool
  deriving DecidableEq

def ordered (width : Nat) (nodes : List PortPair) : Prop :=
  ∀ i a b, nodes[i]? = some (a,b) → a / 2 < b / 2 ∧ b / 2 < width + i

def used (nodes : List PortPair) (wire : Nat) : Prop :=
  ∃ a b, (a,b) ∈ nodes ∧ (a / 2 = wire ∨ b / 2 = wire)

def live (width : Nat) (nodes : List PortPair) : Prop :=
  ∀ wire, wire + 1 < width + nodes.length → used nodes wire

def readBit (wires : List Bool) (port : Nat) : Bool :=
  wires.getD (port / 2) false ^^ (port % 2 == 1)

def readCode (values : List Bool) (code : Nat) : Bool :=
  if code < 2 then code == 1 else readBit values (code - 2)

def evalStep (wires : List Bool) (g : PortPair) : List Bool :=
  wires ++ [readBit wires g.1 && readBit wires g.2]

def wires (nodes : List PortPair) (inputs : List Bool) : List Bool :=
  nodes.foldl evalStep inputs

def eval (model : Model) (inputs : List Bool) : Bool :=
  (wires model.nodes inputs).getLastD false ^^ model.flip

def fixedInput (bit : Bool) (x : Fin 4 → Bool) (i : Fin 5) : Bool :=
  if i.val = 2 then bit else x ⟨if i.val < 2 then i.val else i.val - 1, by
    have bound := i.isLt
    split <;> omega⟩

structure Restriction where
  nodes : List PortPair
  aliases : List Nat
  deriving DecidableEq

def initial : Restriction := ⟨[], [2, 4, 0, 6, 8]⟩

def resolve (aliases : List Nat) (port : Nat) : Nat :=
  aliases.getD (port / 2) 0 ^^^ (port % 2)

def simpler (a b : Nat) : Option Nat :=
  if a == 0 || b == 0 then some 0
  else if a == 1 then some b
  else if b == 1 || a == b then some a
  else if a / 2 == b / 2 then some 0
  else none

def arrange (a b : Nat) : PortPair := (min a b, max a b)

def step (state : Restriction) (g : PortPair) : Restriction :=
  let a := resolve state.aliases g.1
  let b := resolve state.aliases g.2
  match simpler a b with
  | some old => ⟨state.nodes, state.aliases ++ [old]⟩
  | none => ⟨state.nodes ++ [arrange (a - 2) (b - 2)],
      state.aliases ++ [2 * (5 + state.nodes.length)]⟩

def restrict (nodes : List PortPair) : Restriction := nodes.foldl step initial

def outputCode (state : Restriction) (flip : Bool) : Nat :=
  state.aliases.getLastD 0 ^^^ flip.toNat

def lastCode (model : Model) : Nat := 2 * (4 + model.nodes.length) + model.flip.toNat

def lifts (full core : Model) : Prop :=
  (restrict full.nodes).nodes = core.nodes ∧
  outputCode (restrict full.nodes) full.flip = lastCode core

theorem read_constant (bit : Bool) (x : Fin 4 → Bool) :
    List.ofFn (fixedInput bit x) = [x 0, x 1, bit, x 2, x 3] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero]
  rfl

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

def rightTable : Nat := 0xa8a8

def rightInputs : List Nat := [0xaaaa, 0xcccc, 0xffff, 0xf0f0, 0xff00]

def wordRead (words : List Nat) (port : Nat) : Nat :=
  words.getD (port/2) 0 ^^^ (if port % 2 == 1 then 0xffff else 0)

def wordStep (words : List Nat) (gate : PortPair) : List Nat :=
  words ++ [wordRead words gate.1 &&& wordRead words gate.2]

def rightWords (nodes : List PortPair) : List Nat := nodes.foldl wordStep rightInputs

def rightOutput (words : List Nat) (flip : Bool) : Nat :=
  words.getLastD 0 ^^^ (if flip then 0xffff else 0)

def gateChoices (width : Nat) : List PortPair :=
  (List.range (2 * width)).flatMap fun right =>
    (List.range (2 * (right/2))).map fun left => (left,right)

def expansions (aliases : List Nat) (port : Nat) : List Nat :=
  let wanted := port + 2
  aliases.zipIdx.filterMap fun (code, wire) =>
    if code = wanted then some (2 * wire)
    else if code ^^^ 1 = wanted then some (2 * wire + 1)
    else none

def eraseCandidates (aliases : List Nat) : List PortPair :=
  (List.range aliases.length).flatMap fun right =>
    let value := aliases.getD right 0
    ((List.range right).filter fun left =>
      let source := aliases.getD left 0
      value < 2 || source < 2 || source / 2 == value / 2).flatMap fun left =>
      [(2*left, 2*right), (2*left+1, 2*right), (2*left, 2*right+1), (2*left+1, 2*right+1)]

def markUsed (mask : Nat) (g : PortPair) : Nat :=
  (mask ||| (1 <<< (g.1/2))) ||| (1 <<< (g.2/2))

structure SearchState where
  projected : Restriction
  reversed : List PortPair
  words : List Nat
  read : Nat

def searchInitial : SearchState := ⟨initial, [], rightInputs, 0⟩

def advance (state : SearchState) (g : PortPair) : SearchState :=
  ⟨step state.projected g, g :: state.reversed, wordStep state.words g, markUsed state.read g⟩

def key (g : PortPair) : Nat := 32 * g.2 + g.1

def inOrder (state : SearchState) (g : PortPair) : Bool :=
  state.reversed.head?.all (fun previous => decide (key previous ≤ key g))

def admissibleTail (allowed : List Model) (coreCode : Nat) (state : SearchState) : Bool :=
  if state.read == (1 <<< (state.projected.aliases.length - 1)) - 1 then
    [false, true].all fun flip =>
      if outputCode state.projected flip == coreCode && rightOutput state.words flip == rightTable then
        allowed.any fun candidate => decide (candidate = ⟨state.reversed.reverse, flip⟩)
      else true
  else true

def checkAux (offers : SearchState → List PortPair) (allowed : List Model)
    (coreCode : Nat) (enforceOrder : Bool) : Nat → List PortPair → SearchState → Bool
  | 0, pending, state => if pending.isEmpty then admissibleTail allowed coreCode state else true
  | fuel + 1, pending, state =>
    let check (gate : PortPair) (next : List PortPair) :=
      if enforceOrder && fuel != 0 && !inOrder state gate then true
      else checkAux offers allowed coreCode enforceOrder fuel next (advance state gate)
    let kept := match pending with
      | [] => true
      | (a,b) :: rest =>
        (expansions state.projected.aliases a).all fun l =>
          (expansions state.projected.aliases b).all fun r => check (arrange l r) rest
    let erased := if pending.length < fuel + 1 then
      (offers state).all fun gate => check gate pending
    else true
    kept && erased

def checkLiftBy (offers : SearchState → List PortPair) (allowed : List Model) (length : Nat)
    (enforceOrder : Bool) (core : Model) : Bool :=
  checkAux offers allowed (lastCode core) enforceOrder length core.nodes searchInitial

def checkLift (allowed : List Model) (length : Nat) (enforceOrder : Bool) (core : Model) : Bool :=
  checkLiftBy (fun state => eraseCandidates state.projected.aliases) allowed length enforceOrder core

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

open PEqualNP.MetaComplexity

private theorem ones16 (r : Fin 16) : (0xffff : Nat).testBit r.val = true := by
  rw [show (0xffff : Nat) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true r.isLt

theorem read_bits (words : List Nat) (port : Nat) (r : Fin 16) :
    (wordRead words port).testBit r.val =
      readBit (words.map (fun w => w.testBit r.val)) port := by
  rw [wordRead, Nat.testBit_xor, readBit]
  simp only [List.getD, List.getElem?_map]
  by_cases sign : port % 2 = 1
  · have bit : (port % 2 == 1) = true := beq_iff_eq.mpr sign
    cases here : words[port / 2]? <;> simp [sign, bit, ones16]
  · have bit : (port % 2 == 1) = false := Bool.eq_false_iff.mpr (fun eq => sign (beq_iff_eq.mp eq))
    cases here : words[port / 2]? <;> simp [sign, bit]

theorem word_step_bits (words : List Nat) (gate : PortPair) (r : Fin 16) :
    (wordStep words gate).map (fun w => w.testBit r.val) =
      evalStep (words.map (fun w => w.testBit r.val)) gate := by
  simp [wordStep, evalStep, read_bits]

theorem fold_word_bits (nodes : List PortPair) (start : List Nat) (r : Fin 16) :
    (nodes.foldl wordStep start).map (fun w => w.testBit r.val) =
      wires nodes (start.map (fun w => w.testBit r.val)) := by
  induction nodes generalizing start with
  | nil => rfl
  | cons gate rest ih =>
    rw [List.foldl_cons, ih, word_step_bits]
    rfl

theorem right_inputs_bits : ∀ r : Fin 16,
    rightInputs.map (fun w => w.testBit r.val) =
      List.ofFn (fixedInput true (fun i => r.val.testBit i.val)) := by decide +kernel

theorem word_output_bits (p : Model) (seed : List Nat) (r : Fin 16) :
    (rightOutput (p.nodes.foldl wordStep seed) p.flip).testBit r.val =
      eval p (seed.map (fun w => w.testBit r.val)) := by
  simp only [rightOutput, Nat.testBit_xor, eval]
  have result := fold_word_bits p.nodes seed r
  rw [← result]
  rw [show false = (0 : Nat).testBit r.val from (Nat.zero_testBit _).symm, List.getLastD_map]
  cases p.flip <;> simp [ones16]

private theorem right_output_bits (p : Model) (r : Fin 16) :
    (rightOutput (rightWords p.nodes) p.flip).testBit r.val =
      eval p (List.ofFn (fixedInput true (fun i => r.val.testBit i.val))) :=
  (word_output_bits p rightInputs r).trans (congrArg (eval p) (right_inputs_bits r))

private theorem read_small {words : List Nat} (bounded : ∀ x ∈ words, x < 2 ^ 16) (port : Nat) :
    wordRead words port < 2 ^ 16 := by
  have old : words.getD (port/2) 0 < 2 ^ 16 := by
    by_cases valid : port / 2 < words.length
    · rw [List.getD_eq_getElem _ _ valid]
      exact bounded _ (List.getElem_mem valid)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt valid)]
      decide
  apply Nat.xor_lt_two_pow old
  split <;> decide

theorem words_small (nodes : List PortPair) (words : List Nat) (bounded : ∀ x ∈ words, x < 2 ^ 16) :
    ∀ x ∈ nodes.foldl wordStep words, x < 2 ^ 16 := by
  induction nodes generalizing words with
  | nil => exact bounded
  | cons gate nodes ih =>
    rw [List.foldl_cons]
    apply ih
    intro x whereSeen
    simp only [wordStep, List.mem_append, List.mem_singleton] at whereSeen
    rcases whereSeen with old | rfl
    · exact bounded x old
    · exact Nat.and_lt_two_pow _ (read_small bounded _)

theorem output_small (p : Model) (seed : List Nat) (seedSmall : ∀ w ∈ seed, w < 2^16) :
    rightOutput (p.nodes.foldl wordStep seed) p.flip < 2 ^ 16 := by
  let tape := p.nodes.foldl wordStep seed
  have bounded : ∀ x ∈ tape, x < 2 ^ 16 := words_small p.nodes seed seedSmall
  have signal : tape.getLastD 0 < 2 ^ 16 := by
    rcases List.mem_cons.mp (List.getLastD_mem_cons (l := tape) (a := 0)) with old | next
    · rw [old]; decide
    · exact bounded _ next
  apply Nat.xor_lt_two_pow signal
  cases p.flip <;> decide

theorem right_word_of_eval (full : Model)
    (computes : ∀ x : Fin 4 → Bool, eval full (List.ofFn (fixedInput true x)) = rightTable.testBit (tableIndex x)) :
    rightOutput (rightWords full.nodes) full.flip = rightTable := by
  apply Nat.eq_of_testBit_eq
  intro row
  by_cases h : row < 16
  · rw [right_output_bits full ⟨row,h⟩, computes]
    have index :=
      (show ∀ r : Fin 16, tableIndex (fun pin : Fin 4 => r.val.testBit pin.val) = r.val from by decide +kernel) ⟨row,h⟩
    rw [index]
  · have first := Nat.testBit_lt_two_pow (i := row) ((output_small full rightInputs (by simp [rightInputs])).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt h)))
    have second := Nat.testBit_lt_two_pow (i := row) ((show rightTable < 2 ^ 16 from by decide).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt h)))
    rw [rightWords, first, second]

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

open PEqualNP.MetaComplexity

def graftRead (mate : Nat) (patch : Bool) (values : List Bool) (port : Nat) : Bool :=
  if patch && (port / 2 == mate / 2) then (port % 2 == 1) ^^ (mate % 2 == 1)
  else readBit values port

def graftStep (mate : Nat) (patch : Bool) (values : List Bool) (gate : PortPair) : List Bool :=
  values ++ [graftRead mate patch values gate.1 && graftRead mate patch values gate.2]

def graftSignals (nodes : List PortPair) (mate : Nat) (choose : Nat → Bool) (x : Fin 4 → Bool) : List Bool :=
  nodes.zipIdx.foldl (fun values (gate,i) => graftStep mate (choose i) values gate) (List.ofFn x)

def graftEval (p : Model) (mate : Nat) (choose : Nat → Bool) (x : Fin 4 → Bool) : Bool :=
  (graftSignals p.nodes mate choose x).getLastD false ^^ p.flip

def Grafted (p : Model) : Prop :=
  ∃ mate < 2 * (4 + p.nodes.length), ∃ choose : Nat → Bool,
    ∀ x : Fin 4 → Bool, graftEval p mate choose x = rightTable.testBit (tableIndex x)

theorem graftSignals_snoc (nodes : List PortPair) (mate : Nat) (choose : Nat → Bool)
    (gate : PortPair) (x : Fin 4 → Bool) :
    graftSignals (nodes ++ [gate]) mate choose x =
      graftStep mate (choose nodes.length) (graftSignals nodes mate choose x) gate := by
  simp [graftSignals, List.zipIdx_append, List.zipIdx_singleton, List.foldl_append]

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift.Forward

open L127597.Fixed597.Lift

theorem readCode_formula (wires : List Bool) (code : Nat) :
    readCode wires code =
      ((if code / 2 = 0 then false else wires.getD (code / 2 - 1) false) ^^
        (code % 2 == 1)) := by
  by_cases h : code < 2
  · have e : code = 0 ∨ code = 1 := by omega
    rcases e with rfl | rfl <;> rfl
  · have cut : ¬ code / 2 = 0 := by omega
    have half : (code - 2) / 2 = code / 2 - 1 := by omega
    have sign : (code - 2) % 2 = code % 2 := by omega
    simp [readCode, h, cut, readBit, half, sign]

theorem xor_bit_base (a : Nat) (sign : Bool) :
    (a ^^^ sign.toNat) / 2 = a / 2 := by
  rw [Nat.xor_div_two]
  cases sign <;> simp

theorem xor_bit_sign (a : Nat) (sign : Bool) :
    ((a ^^^ sign.toNat) % 2 == 1) = ((a % 2 == 1) ^^ sign) := by
  have parity : (a ^^^ sign.toNat) % 2 = (a % 2 ^^^ sign.toNat % 2) := by
    exact Nat.xor_mod_two_pow (n := 1)
  rw [parity]
  rcases Nat.mod_two_eq_zero_or_one a with n | n <;> cases sign <;> simp [n]

theorem readCode_flip (wires : List Bool) (a : Nat) (sign : Bool) :
    readCode wires (a ^^^ sign.toNat) = (readCode wires a ^^ sign) := by
  rw [readCode_formula, readCode_formula, xor_bit_base, xor_bit_sign]
  cases (if a / 2 = 0 then false else wires.getD (a / 2 - 1) false) <;>
    cases a % 2 == 1 <;> cases sign <;> rfl

theorem port_phase (port : Nat) : (port % 2 == 1).toNat = port % 2 := by
  rcases Nat.mod_two_eq_zero_or_one port with h | h <;> simp [h]

theorem resolve_base (aliases : List Nat) (port : Nat) :
    (resolve aliases port) / 2 = (aliases.getD (port / 2) 0) / 2 := by
  unfold resolve
  rw [← port_phase port]
  exact xor_bit_base ..

theorem resolve_read (reduced : List Bool) (aliases : List Nat) (port : Nat) :
    readCode reduced (resolve aliases port) =
      (readCode reduced (aliases.getD (port / 2) 0) ^^ (port % 2 == 1)) := by
  unfold resolve
  rw [← port_phase port, readCode_flip]
  cases port % 2 == 1 <;> rfl

theorem simpler_sound {a b c : Nat} (out : simpler a b = some c) (wires : List Bool) :
    readCode wires c = (readCode wires a && readCode wires b) := by
  unfold simpler at out
  split at out
  · rename_i gone
    simp only [Bool.or_eq_true, beq_iff_eq] at gone
    have : c = 0 := (Option.some.inj out).symm
    subst c
    rcases gone with rfl | rfl
    · simp only [show readCode wires 0 = false by rfl, Bool.false_and]
    · simp only [show readCode wires 0 = false by rfl, Bool.and_false]
  · split at out
    · rename_i one
      have ha : a = 1 := by simpa using one
      have hc : c = b := (Option.some.inj out).symm
      subst a c
      simp [show readCode wires 1 = true by rfl]
    · split at out
      · rename_i similar
        simp only [Bool.or_eq_true, beq_iff_eq] at similar
        have hc : c = a := (Option.some.inj out).symm
        subst c
        rcases similar with rfl | rfl <;> simp [show readCode wires 1 = true by rfl]
      · rename_i unequal
        split at out
        · rename_i same
          have div : a / 2 = b / 2 := by simpa using same
          have ne : a ≠ b := by
            intro eq
            exact unequal (by simp [eq])
          have h0 : c = 0 := (Option.some.inj out).symm
          subst c
          have signs : a % 2 ≠ b % 2 := by omega
          rw [show readCode wires 0 = false by rfl, readCode_formula wires a,
            readCode_formula wires b, div]
          rcases Nat.mod_two_eq_zero_or_one a with pa | pa <;>
            rcases Nat.mod_two_eq_zero_or_one b with pb | pb <;> first
            | exact (signs (pa.trans pb.symm)).elim
            | simp only [pa,pb]
              cases (if b / 2 = 0 then false else wires.getD (b / 2 - 1) false) <;> rfl
        · simp at out

theorem simpler_alias {a b c : Nat} (out : simpler a b = some c) :
    c = 0 ∨ c = a ∨ c = b := by
  unfold simpler at out
  split at out
  · exact Or.inl (Option.some.inj out).symm
  · split at out
    · exact Or.inr (Or.inr (Option.some.inj out).symm)
    · split at out
      · exact Or.inr (Or.inl (Option.some.inj out).symm)
      · split at out
        · exact Or.inl (Option.some.inj out).symm
        · simp at out

theorem keeps_distinct {a b : Nat} (kept : simpler a b = none) :
    2 ≤ a ∧ 2 ≤ b ∧ a / 2 ≠ b / 2 := by
  unfold simpler at kept
  split at kept <;> try contradiction
  rename_i both
  split at kept <;> try contradiction
  rename_i notOne
  split at kept <;> try contradiction
  rename_i other
  split at kept <;> try contradiction
  rename_i bases
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at both other
  have h1 : a ≠ 1 := by simpa using notOne
  exact ⟨by omega, by omega, by simpa using bases⟩

theorem simpler_const_left {a b : Nat} (h : a < 2) : ∃ c, simpler a b = some c := by
  have e : a = 0 ∨ a = 1 := by omega
  rcases e with rfl | rfl
  · exact ⟨0,by simp [simpler]⟩
  · by_cases bz : b = 0
    · exact ⟨0,by simp [simpler,bz]⟩
    · exact ⟨b,by simp [simpler,bz]⟩

theorem simpler_const_right {a b : Nat} (h : b < 2) : ∃ c, simpler a b = some c := by
  have e : b = 0 ∨ b = 1 := by omega
  rcases e with rfl | rfl
  · exact ⟨0,by simp [simpler]⟩
  · by_cases az : a = 0
    · exact ⟨0,by simp [simpler,az]⟩
    · by_cases one : a = 1
      · exact ⟨1,by simp [simpler,one]⟩
      · exact ⟨a,by simp [simpler,az,one]⟩

theorem step_alias_length (s : Restriction) (g : PortPair) :
    (step s g).aliases.length = s.aliases.length + 1 := by
  unfold step
  dsimp only
  split <;> simp

theorem restrict_snoc (nodes : List PortPair) (g : PortPair) :
    restrict (nodes ++ [g]) = step (restrict nodes) g := by simp [restrict]

theorem aliases_len (nodes : List PortPair) : (restrict nodes).aliases.length = 5 + nodes.length := by
  induction nodes using List.reverseRecOn with
  | nil => rfl
  | append_singleton nodes gate ih =>
    rw [restrict_snoc,step_alias_length,ih]
    simp [Nat.add_assoc]

inductive Trace : List PortPair → Restriction → Prop
  | seed : Trace [] initial
  | snoc {nodes : List PortPair} {s : Restriction} {a b : Nat} :
      Trace nodes s → a / 2 < s.aliases.length → b / 2 < s.aliases.length →
        Trace (nodes ++ [(a,b)]) (step s (a,b))

theorem Trace.alias_len {nodes : List PortPair} {s : Restriction} (path : Trace nodes s) :
    s.aliases.length = 5 + nodes.length := by
  induction path with
  | seed => rfl
  | snoc tr _ _ ih => simp [step_alias_length,ih,Nat.add_assoc]

theorem trace_of_ordered {nodes : List PortPair} (legal : ordered 5 nodes) :
    Trace nodes (restrict nodes) := by
  induction nodes using List.reverseRecOn with
  | nil => exact .seed
  | append_singleton back gate ih =>
    obtain ⟨a,b⟩ := gate
    have subseq : ordered 5 back := by
      intro i u v entry
      have old := (List.getElem?_eq_some_iff.mp entry).1
      exact legal i u v (by rwa [List.getElem?_append_left old])
    have last : (back ++ [(a,b)])[back.length]? = some (a,b) := by
      rw [List.getElem?_append_right (by omega),Nat.sub_self]
      rfl
    obtain ⟨ord, bounded⟩ := legal _ _ _ last
    rw [restrict_snoc]
    exact .snoc (ih subseq) (by rw [aliases_len]; omega) (by rwa [aliases_len])

theorem Trace.kept_le {nodes : List PortPair} {s : Restriction} (path : Trace nodes s) :
    s.nodes.length ≤ nodes.length := by
  induction path with
  | seed => decide
  | snoc tr _ _ ih =>
    simp only [List.length_append,List.length_singleton]
    unfold step
    dsimp only
    split
    · exact ih.trans (Nat.le_succ _)
    · simpa using Nat.succ_le_succ ih

theorem Trace.raw_alias {nodes : List PortPair} {s : Restriction} (path : Trace nodes s)
    {i : Nat} (small : i < 5) :
    s.aliases.getD i 0 = initial.aliases.getD i 0 := by
  induction path with
  | seed => rfl
  | @snoc ns previous l r tr _ _ ih =>
    have inState : i < previous.aliases.length := by rw [tr.alias_len]; omega
    unfold step
    dsimp only
    split <;> exact (List.getD_append _ _ _ _ inState).trans ih

theorem Trace.strict_of_pin {nodes : List PortPair} {s : Restriction}
    (tr : Trace nodes s) (reads : used nodes 2) : s.nodes.length < nodes.length := by
  induction tr with
  | seed => obtain ⟨_,_,impossible,_⟩ := reads; simp at impossible
  | @snoc nodes s a b path _ _ ih =>
    obtain ⟨l,r,seen,pin⟩ := reads
    rcases List.mem_append.mp seen with prior | last
    · have priorShort := ih ⟨l,r,prior,pin⟩
      unfold step
      dsimp only
      split <;> simp <;> omega
    · have equal : (l,r) = (a,b) := List.mem_singleton.mp last
      cases equal
      have fixed := path.raw_alias (i := 2) (by decide)
      have rawZero : s.aliases.getD 2 0 = 0 := fixed
      have drop : ∃ c, simpler (resolve s.aliases a) (resolve s.aliases b) = some c := by
        rcases pin with left | right
        · apply simpler_const_left
          have d : (resolve s.aliases a) / 2 = 0 := by rw [resolve_base,left,rawZero]
          omega
        · apply simpler_const_right
          have d : (resolve s.aliases b) / 2 = 0 := by rw [resolve_base,right,rawZero]
          omega
      obtain ⟨c, cAt⟩ := drop
      have before := path.kept_le
      simp [step,cAt]
      omega

theorem restrict_bound {nodes : List PortPair} (order : ordered 5 nodes)
    (reads : used nodes 2) : (restrict nodes).nodes.length < nodes.length :=
  (trace_of_ordered order).strict_of_pin reads

theorem restrict_smaller {nodes : List PortPair} (order : ordered 5 nodes)
    (alive : live 5 nodes) : (restrict nodes).nodes.length < nodes.length :=
  restrict_bound order (alive 2 (by omega))

theorem resolve_bound {aliases : List Nat} {w n : Nat} (use : w / 2 < aliases.length)
    (all : ∀ x ∈ aliases, x < 2 * n) : resolve aliases w < 2 * n := by
  have got : aliases.getD (w / 2) 0 ∈ aliases := by
    rw [List.getD_eq_getElem _ _ use]
    exact List.getElem_mem ..
  have small := all _ got
  have div := resolve_base aliases w
  omega

theorem Trace.alias_bounds {nodes : List PortPair} {s : Restriction} (tr : Trace nodes s) :
    ∀ w ∈ s.aliases, w < 2 * (5 + s.nodes.length) := by
  induction tr with
  | seed => simp [initial]
  | @snoc nodes s a b tr ha hb ih =>
    intro w member
    have growsA := resolve_bound ha ih
    have growsB := resolve_bound hb ih
    cases cut : simpler (resolve s.aliases a) (resolve s.aliases b) with
    | none =>
      simp only [step,cut,List.mem_append,List.mem_singleton] at member
      simp only [step,cut,List.length_append,List.length_singleton]
      rcases member with h | rfl
      · have earlier := ih _ h
        omega
      · omega
    | some c =>
      simp only [step,cut,List.mem_append,List.mem_singleton] at member
      simp only [step,cut]
      rcases member with hold | rfl
      · exact ih _ hold
      · rcases simpler_alias cut with zero | left | right
        · rw [zero]
          omega
        · exact left ▸ growsA
        · exact right ▸ growsB

theorem arrange_bounds {a b n : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (different : a / 2 ≠ b / 2) (la : a < 2 * (n + 1)) (lb : b < 2 * (n + 1)) :
    (arrange (a-2) (b-2)).1 / 2 < (arrange (a-2) (b-2)).2 / 2 ∧
      (arrange (a-2) (b-2)).2 / 2 < n := by
  rcases le_total (a-2) (b-2) with first | second
  · simp only [arrange,min_eq_left first,max_eq_right first]
    omega
  · simp only [arrange,min_eq_right second,max_eq_left second]
    omega

theorem ordered_snoc {nodes : List PortPair} {width : Nat} (ord : ordered width nodes)
    (pair : PortPair) (rel : pair.1 / 2 < pair.2 / 2) (b : pair.2 / 2 < width + nodes.length) :
    ordered width (nodes ++ [pair]) := by
  intro i a b' gateAt
  by_cases early : i < nodes.length
  · rw [List.getElem?_append_left early] at gateAt
    exact ord i a b' gateAt
  · have inside := (List.getElem?_eq_some_iff.mp gateAt).1
    have here : i = nodes.length := by simp at inside; omega
    subst i
    rw [List.getElem?_append_right (by omega),Nat.sub_self] at gateAt
    have eq : pair = (a,b') := Option.some.inj gateAt
    subst pair
    exact ⟨rel,b⟩

theorem Trace.projected_ordered {nodes : List PortPair} {s : Restriction} (tr : Trace nodes s) :
    ordered 4 s.nodes := by
  induction tr with
  | seed => simp [ordered,initial]
  | @snoc nodes s a b tr ha hb ih =>
    cases cut : simpler (resolve s.aliases a) (resolve s.aliases b) with
    | some c => simpa only [step, cut] using ih
    | none =>
      obtain ⟨notConstA,notConstB,independent⟩ := keeps_distinct cut
      have largeA := resolve_bound ha tr.alias_bounds
      have largeB := resolve_bound hb tr.alias_bounds
      obtain ⟨ord, fit⟩ := arrange_bounds (n := 4 + s.nodes.length) notConstA notConstB independent
        (by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using largeA)
        (by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using largeB)
      simpa only [step,cut] using ordered_snoc ih _ ord fit

theorem restrict_ordered {nodes : List PortPair} (ord : ordered 5 nodes) :
    ordered 4 (restrict nodes).nodes := (trace_of_ordered ord).projected_ordered

theorem wires_snoc (nodes : List PortPair) (g : PortPair) (input : List Bool) :
    wires (nodes ++ [g]) input = evalStep (wires nodes input) g := by simp [wires]

theorem wires_size (nodes : List PortPair) (input : List Bool) :
    (wires nodes input).length = input.length + nodes.length := by
  induction nodes using List.reverseRecOn with
  | nil => simp [wires]
  | append_singleton nodes g ih =>
    rw [wires_snoc]
    simp [evalStep,ih,Nat.add_assoc]

theorem readCode_preserved (wires : List Bool) {code : Nat} (limit : code < 2 * (wires.length + 1))
    (next : Bool) : readCode (wires ++ [next]) code = readCode wires code := by
  rw [readCode_formula, readCode_formula]
  by_cases origin : code / 2 = 0
  · simp [origin]
  · have earlier : code / 2 - 1 < wires.length := by omega
    simp only [ite_eq_right origin, List.getD_append _ _ _ _ earlier]

theorem readCode_at_new (wires : List Bool) (next : Bool) :
    readCode (wires ++ [next]) (2 * (wires.length + 1)) = next := by
  have wire : 2 * (wires.length + 1) / 2 = wires.length + 1 := by omega
  have parity : 2 * (wires.length + 1) % 2 = 0 := by omega
  rw [readCode_formula,wire,parity]
  simp

private theorem lookup_new {α : Type} (xs : List α) (new default : α) :
    (xs ++ [new]).getD xs.length default = new := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
  simp

private theorem agree_append {aliases : List Nat} {source : List Bool}
    {reduced : List Bool} {code : Nat} {value : Bool}
    (size : aliases.length = source.length)
    (agree : ∀ i < aliases.length, readCode reduced (aliases.getD i 0) = source.getD i false)
    (fresh : readCode reduced code = value) :
    ∀ i < (aliases ++ [code]).length,
      readCode reduced ((aliases ++ [code]).getD i 0) = (source ++ [value]).getD i false := by
  intro i limit
  by_cases early : i < aliases.length
  · rw [List.getD_append _ _ _ _ early, List.getD_append _ _ _ _ (size ▸ early)]
    exact agree i early
  · have eq : i = aliases.length := by simp at limit; omega
    subst i
    rw [lookup_new, size, lookup_new]
    exact fresh

theorem arranged_eval (red : List Bool) {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    let gate := arrange (a-2) (b-2)
    (readBit red gate.1 && readBit red gate.2) = (readCode red a && readCode red b) := by
  have ca : readCode red a = readBit red (a-2) := by simp [readCode, Nat.not_lt_of_ge ha]
  have cb : readCode red b = readBit red (b-2) := by simp [readCode, Nat.not_lt_of_ge hb]
  dsimp only
  rcases le_total (a-2) (b-2) with l | r
  · simp only [arrange,min_eq_left l,max_eq_right l,ca,cb]
  · simp only [arrange,min_eq_right r,max_eq_left r,ca,cb,Bool.and_comm]

theorem Trace.value_agrees {nodes : List PortPair} {s : Restriction} (tr : Trace nodes s)
    (x : Fin 4 → Bool) :
    ∀ i < s.aliases.length,
      readCode (wires s.nodes (List.ofFn x)) (s.aliases.getD i 0) =
        (wires nodes (List.ofFn (fixedInput false x))).getD i false := by
  induction tr with
  | seed =>
    intro i bound
    change i < 5 at bound
    interval_cases i <;> simp [initial, wires, readCode, readBit, fixedInput]
  | @snoc ns previous l r past hl hr ih =>
    let reduced := wires previous.nodes (List.ofFn x)
    let source := wires ns (List.ofFn (fixedInput false x))
    let a := resolve previous.aliases l
    let b := resolve previous.aliases r
    have sourceSize : previous.aliases.length = source.length := by
      simp [source,wires_size,past.alias_len]
    have reducedSize : reduced.length = 4 + previous.nodes.length := by
      simp [reduced,wires_size]
    have left : readCode reduced a = readBit source l := by
      unfold a
      rw [resolve_read,ih _ hl]
      rfl
    have right : readCode reduced b = readBit source r := by
      unfold b
      rw [resolve_read,ih _ hr]
      rfl
    cases cut : simpler a b with
    | some c =>
      have cutFull : simpler (resolve previous.aliases l) (resolve previous.aliases r) = some c := cut
      have newCode : readCode reduced c = (readBit source l && readBit source r) := by
        rw [simpler_sound cut,left,right]
      have output := agree_append sourceSize ih newCode
      simpa only [step, cutFull, wires_snoc, evalStep, source, reduced] using output
    | none =>
      have cutFull : simpler (resolve previous.aliases l) (resolve previous.aliases r) = none := cut
      obtain ⟨ha,hb,_⟩ := keeps_distinct cut
      let gate := arrange (a-2) (b-2)
      let value := readBit reduced gate.1 && readBit reduced gate.2
      have same : value = (readBit source l && readBit source r) := by
        unfold value gate
        rw [arranged_eval reduced ha hb,left,right]
      have sameOld (i : Nat) (valid : i < previous.aliases.length) :
          readCode (reduced ++ [value]) (previous.aliases.getD i 0) = source.getD i false := by
        have inside : previous.aliases.getD i 0 < 2 * (reduced.length + 1) := by
          rw [reducedSize,show 4 + previous.nodes.length + 1 = 5 + previous.nodes.length by omega]
          apply past.alias_bounds
          rw [List.getD_eq_getElem _ _ valid]
          exact List.getElem_mem ..
        rw [readCode_preserved reduced inside]
        exact ih i valid
      have registered :
          readCode (reduced ++ [value]) (2 * (5 + previous.nodes.length)) =
            (readBit source l && readBit source r) := by
        rw [show 5 + previous.nodes.length = reduced.length + 1 by omega,
          readCode_at_new, same]
      have output := agree_append sourceSize sameOld registered
      simpa only [step, cutFull, wires_snoc, evalStep, gate, value, source, reduced, a, b] using output

theorem getLastD_lookup {α : Type} (xs : List α) (d : α) :
    xs.getLastD d = xs.getD (xs.length - 1) d := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    rw [show (xs ++ [a]).length - 1 = xs.length by simp, lookup_new]
    simp

theorem Trace.final_agrees {nodes : List PortPair} {s : Restriction} (tr : Trace nodes s)
    (flip : Bool) (x : Fin 4 → Bool) :
    readCode (wires s.nodes (List.ofFn x)) (outputCode s flip) =
      eval ⟨nodes,flip⟩ (List.ofFn (fixedInput false x)) := by
  have sameLen : (wires nodes (List.ofFn (fixedInput false x))).length = s.aliases.length := by
    simp only [wires_size, List.length_ofFn, tr.alias_len]
  have limit : s.aliases.length - 1 < s.aliases.length := by have := tr.alias_len; omega
  rw [outputCode,readCode_flip,eval,getLastD_lookup,getLastD_lookup]
  dsimp only
  rw [sameLen,tr.value_agrees x _ limit]

theorem eval_restricted {full : Model} (ord : ordered 5 full.nodes) (x : Fin 4 → Bool) :
    readCode (wires (restrict full.nodes).nodes (List.ofFn x))
        (outputCode (restrict full.nodes) full.flip) =
      eval full (List.ofFn (fixedInput false x)) := by
  rcases full with ⟨nodes,flip⟩
  exact (trace_of_ordered ord).final_agrees flip x

end L127597.Fixed597.Lift.Forward

namespace L127597.OrderMove

open Fixed597.Lift

def transpose (first index : Nat) : Nat :=
  if index = first then first + 1 else if index = first + 1 then first else index

theorem transpose_self (first : Nat) : transpose first first = first + 1 := by simp [transpose]

theorem transpose_next (first : Nat) : transpose first (first + 1) = first := by simp [transpose]

theorem transpose_fixed {first index : Nat} (a : index ≠ first) (b : index ≠ first + 1) :
    transpose first index = index := by simp [transpose,a,b]

theorem transpose_early {first index : Nat} (early : index < first) : transpose first index = index :=
  transpose_fixed (by omega) (by omega)

theorem transpose_twice (first index : Nat) : transpose first (transpose first index) = index := by
  by_cases a : index = first
  · subst index
    simp [transpose_self, transpose_next]
  by_cases b : index = first + 1
  · subst index
    simp [transpose_self, transpose_next]
  simp [transpose_fixed a b]

theorem transpose_bound {first index limit : Nat} (swapped : first + 1 < limit) (valid : index < limit) :
    transpose first index < limit := by unfold transpose; split_ifs <;> omega

theorem transpose_wire (base cut i : Nat) : transpose (base + cut) (base + i) = base + transpose cut i := by
  unfold transpose
  by_cases first : i = cut
  · subst i
    simp [Nat.add_assoc]
  by_cases second : i = cut + 1
  · subst i
    simp [Nat.add_assoc]
  simp [first, second, show base + i ≠ base + cut + 1 by omega]

def moveLiteral (base cut literal : Nat) : Nat :=
  2 * transpose (base + cut) (literal / 2) + literal % 2

theorem move_base (base cut literal : Nat) :
    moveLiteral base cut literal / 2 = transpose (base + cut) (literal / 2) := by
  unfold moveLiteral
  omega

theorem move_sign (base cut literal : Nat) : moveLiteral base cut literal % 2 = literal % 2 := by
  unfold moveLiteral
  omega

private theorem move_early {base cut literal : Nat} (early : literal / 2 < base + cut) :
    moveLiteral base cut literal = literal := by
  unfold moveLiteral
  rw [transpose_early early]
  omega

def reorderPair (a b : Nat) : PortPair := if a / 2 < b / 2 then (a,b) else (b,a)

def movePair (base cut : Nat) (pair : PortPair) : PortPair :=
  reorderPair (moveLiteral base cut pair.1) (moveLiteral base cut pair.2)

private theorem move_pair_early {base cut : Nat} {p : PortPair}
    (distinct : p.1 / 2 < p.2 / 2) (early : p.2 / 2 < base + cut) : movePair base cut p = p := by
  rcases p with ⟨a,b⟩
  simp [movePair, reorderPair, move_early (distinct.trans early), move_early early, distinct]

def atNode (nodes : List PortPair) (i : Nat) : PortPair := nodes[i]?.getD (0,0)

def exchange (base count : Nat) (nodes : List PortPair) (cut : Nat) : List PortPair :=
  (List.range count).map fun i => movePair base cut (atNode nodes (transpose cut i))

theorem exchange_length (base count : Nat) (nodes : List PortPair) (cut : Nat) :
    (exchange base count nodes cut).length = count := by simp [exchange]

theorem exchange_at {base count : Nat} (nodes : List PortPair) (cut i : Nat) (valid : i < count) :
    atNode (exchange base count nodes cut) i = movePair base cut (atNode nodes (transpose cut i)) := by
  simp [exchange,atNode,valid]

theorem at_exists {nodes : List PortPair} {i : Nat} (valid : i < nodes.length) :
    nodes[i]? = some (atNode nodes i) := by simp [atNode,List.getElem?_eq_getElem valid]

theorem ports {base : Nat} {nodes : List PortPair} (order : ordered base nodes) {i : Nat}
    (valid : i < nodes.length) :
    (atNode nodes i).1 / 2 < (atNode nodes i).2 / 2 ∧ (atNode nodes i).2 / 2 < base + i :=
  order i _ _ (at_exists valid)

def Independent (base : Nat) (nodes : List PortPair) (cut : Nat) : Prop :=
  (atNode nodes (cut + 1)).2 / 2 < base + cut

private theorem input_before {base cut i a : Nat} {nodes : List PortPair}
    (order : ordered base nodes) (room : cut + 1 < nodes.length) (valid : i < nodes.length)
    (independent : Independent base nodes cut) (source : a ≤ (atNode nodes (transpose cut i)).2 / 2) :
    transpose (base + cut) a < base + i := by
  by_cases first : i = cut
  · subst i
    rw [transpose_self] at source
    have early : a < base + cut := source.trans_lt independent
    rwa [transpose_early early]
  by_cases second : i = cut + 1
  · subst i
    rw [transpose_next] at source
    have early : a < base + cut := source.trans_lt (ports order (by omega : cut < nodes.length)).2
    rw [transpose_early early]
    omega
  rw [transpose_fixed first second] at source
  have before : a < base + i := source.trans_lt (ports order valid).2
  by_cases early : i < cut
  · rwa [transpose_early (show a < base + cut by omega)]
  · exact transpose_bound (by omega) before

theorem exchange_ports {base count cut i : Nat} {nodes : List PortPair}
    (length : nodes.length = count) (order : ordered base nodes) (room : cut + 1 < count)
    (valid : i < count) (independent : Independent base nodes cut) :
    (atNode (exchange base count nodes cut) i).1 / 2 < (atNode (exchange base count nodes cut) i).2 / 2 ∧
      (atNode (exchange base count nodes cut) i).2 / 2 < base + i := by
  let old := atNode nodes (transpose cut i)
  have refs := ports order (by rw [length]; exact transpose_bound room valid)
  have readLeft := input_before order (by omega) (by omega) independent refs.1.le
  have readRight := input_before order (by omega) (by omega) independent (Nat.le_refl (old.2 / 2))
  have unequal : transpose (base + cut) (old.1 / 2) ≠ transpose (base + cut) (old.2 / 2) := by
    intro same
    have eq := congrArg (transpose (base + cut)) same
    rw [transpose_twice,transpose_twice] at eq
    exact (Nat.ne_of_lt refs.1) eq
  rw [exchange_at nodes cut i valid]
  change (movePair base cut old).1 / 2 < (movePair base cut old).2 / 2 ∧
    (movePair base cut old).2 / 2 < base + i
  unfold movePair reorderPair
  split
  · rename_i ordered
    simp only [move_base] at ordered ⊢
    exact ⟨ordered,readRight⟩
  · rename_i reversed
    simp only [move_base] at reversed ⊢
    exact ⟨by omega,readLeft⟩

theorem exchange_ordered {base count cut : Nat} {nodes : List PortPair}
    (length : nodes.length = count) (order : ordered base nodes) (room : cut + 1 < count)
    (independent : Independent base nodes cut) : ordered base (exchange base count nodes cut) := by
  intro i l r found
  have valid := (List.getElem?_eq_some_iff.mp found).1
  rw [exchange_length] at valid
  have pair : atNode (exchange base count nodes cut) i = (l,r) := by simp [atNode,found]
  simpa only [pair] using exchange_ports length order room valid independent

theorem exchange_before {base count cut i : Nat} {nodes : List PortPair}
    (length : nodes.length = count) (order : ordered base nodes) (room : cut + 1 < count) (prior : i < cut) :
    atNode (exchange base count nodes cut) i = atNode nodes i := by
  rw [exchange_at _ _ _ (by omega), transpose_early prior]
  have used := ports order (by omega : i < nodes.length)
  exact move_pair_early used.1 (by omega)

theorem exchange_first {base count cut : Nat} {nodes : List PortPair}
    (length : nodes.length = count) (order : ordered base nodes) (room : cut + 1 < count)
    (independent : Independent base nodes cut) :
    atNode (exchange base count nodes cut) cut = atNode nodes (cut + 1) := by
  rw [exchange_at _ _ _ (by omega), transpose_self]
  exact move_pair_early (ports order (by omega : cut + 1 < nodes.length)).1 independent

def score : List Nat → Nat
  | [] => 0
  | key :: rest => key * 1024 ^ rest.length + score rest

private theorem score_small {digits : List Nat} (bounds : ∀ x ∈ digits, x < 1024) :
    score digits < 1024 ^ digits.length := by
  induction digits with
  | nil => decide
  | cons key rest ih =>
    have limited := ih (fun d present => bounds d (List.mem_cons_of_mem _ present))
    have top := bounds key (by simp)
    have product := Nat.mul_le_mul_right (1024 ^ rest.length) (Nat.succ_le_of_lt top)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at product
    simp only [score, List.length_cons, Nat.pow_succ, Nat.mul_comm (1024 ^ rest.length) 1024]
    omega

theorem score_drop {new old : List Nat} {cut : Nat} (sameLength : new.length = old.length)
    (inside : cut < old.length) (earlier : ∀ i < cut, new[i]?.getD 0 = old[i]?.getD 0)
    (smaller : new[cut]?.getD 0 < old[cut]?.getD 0) (bounds : ∀ x ∈ new, x < 1024) :
    score new < score old := by
  induction cut generalizing new old with
  | zero =>
    cases old with
    | nil => simp at inside
    | cons a as =>
      cases new with
      | nil => simp at sameLength
      | cons b bs =>
        have tail : bs.length = as.length := by simpa using sameLength
        have top : b < a := by simpa using smaller
        have limited := score_small (digits := bs) (fun d present => bounds d (List.mem_cons_of_mem _ present))
        rw [tail] at limited
        have product := Nat.mul_le_mul_right (1024 ^ as.length) (Nat.succ_le_of_lt top)
        rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at product
        simp only [score, tail]
        omega
  | succ cut ih =>
    cases old with
    | nil => simp at inside
    | cons a as =>
      cases new with
      | nil => simp at sameLength
      | cons b bs =>
        have heads : b = a := by simpa using earlier 0 (by omega)
        have tail : bs.length = as.length := by simpa using sameLength
        have drop := ih tail (by simpa using inside)
          (fun i prior => by simpa using earlier (i + 1) (by omega)) (by simpa using smaller)
          (fun d present => bounds d (List.mem_cons_of_mem _ present))
        simp only [score, tail, heads]
        omega

end L127597.OrderMove

namespace L127597.OrderMove

open Fixed597.Lift Fixed597.Lift.Forward

private def graftOperand (mate : Nat) (changeRead : Bool) (v : Nat → Bool) (port : Nat) : Bool :=
  if changeRead && (port / 2 == mate / 2) then (port % 2 == 1) ^^ (mate % 2 == 1)
  else v (port / 2) ^^ (port % 2 == 1)

private def graftGate (mate : Nat) (changeRead : Bool) (v : Nat → Bool) (g : PortPair) : Bool :=
  graftOperand mate changeRead v g.1 && graftOperand mate changeRead v g.2

private def foldTagged (mate : Nat) (choose : Nat → Bool) (gs : List (PortPair × Nat))
    (xs : List Bool) : List Bool :=
  gs.foldl (fun ws (g,i) => graftStep mate (choose i) ws g) xs

private theorem fold_length (mate : Nat) (choose : Nat → Bool) (gs : List (PortPair × Nat)) (xs : List Bool) :
    (foldTagged mate choose gs xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp [foldTagged]
  | cons entry rest ih =>
    obtain ⟨g,i⟩ := entry
    change (foldTagged mate choose rest (graftStep mate (choose i) xs g)).length = _
    rw [ih]
    simp [graftStep]
    omega

private theorem fold_read (mate : Nat) (choose : Nat → Bool) (gs : List (PortPair × Nat))
    (xs : List Bool) {wire : Nat} (early : wire < xs.length) :
    (foldTagged mate choose gs xs).getD wire false = xs.getD wire false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨g,i⟩ := entry
    change (foldTagged mate choose rest (graftStep mate (choose i) xs g)).getD wire false = _
    rw [ih _ (by simp [graftStep]; omega)]
    exact List.getD_append _ _ _ _ early

private theorem fold_at_gate (mate : Nat) (choose : Nat → Bool) (j : Nat)
    (gs : List (PortPair × Nat)) (xs : List Bool) {gate : PortPair} {tag : Nat}
    (listed : gs[j]? = some (gate,tag)) (left : gate.1 / 2 < xs.length + j)
    (right : gate.2 / 2 < xs.length + j) :
    let out := foldTagged mate choose gs xs
    out.getD (xs.length + j) false = graftGate mate (choose tag) (fun w => out.getD w false) gate := by
  induction j generalizing gs xs with
  | zero =>
    cases gs with
    | nil => simp at listed
    | cons head rest =>
      have same : head = (gate,tag) := by simpa using listed
      subst head
      let next := graftStep mate (choose tag) xs gate
      have length : next.length = xs.length + 1 := by simp [next,graftStep]
      change (foldTagged mate choose rest next).getD xs.length false = _
      rw [fold_read mate choose rest next (by omega)]
      unfold graftGate graftOperand
      dsimp only [foldTagged]
      change next.getD xs.length false =
        ((if choose tag && (gate.1 / 2 == mate / 2) then (gate.1 % 2 == 1) ^^ (mate % 2 == 1)
           else (foldTagged mate choose rest next).getD (gate.1/2) false ^^ (gate.1 % 2 == 1)) &&
        (if choose tag && (gate.2 / 2 == mate / 2) then (gate.2 % 2 == 1) ^^ (mate % 2 == 1)
           else (foldTagged mate choose rest next).getD (gate.2/2) false ^^ (gate.2 % 2 == 1)))
      rw [fold_read mate choose rest next (by omega : gate.1 / 2 < next.length),
        fold_read mate choose rest next (by omega : gate.2 / 2 < next.length)]
      unfold next graftStep
      rw [List.getD_append _ _ _ _ (by omega : gate.1 / 2 < xs.length),
        List.getD_append _ _ _ _ (by omega : gate.2 / 2 < xs.length)]
      simp [graftRead,readBit]
  | succ j ih =>
    cases gs with
    | nil => simp at listed
    | cons entry rest =>
      obtain ⟨head,index⟩ := entry
      have remaining : rest[j]? = some (gate,tag) := by simpa using listed
      let next := graftStep mate (choose index) xs head
      have length : next.length = xs.length + 1 := by simp [next,graftStep]
      have key : next.length + j = xs.length + (j+1) := by omega
      have found := ih rest next remaining (by rwa [key]) (by rwa [key])
      simpa only [key, foldTagged, List.foldl_cons, next] using found

private def tape {base : Nat} (nodes : List PortPair) (mate : Nat) (choose : Nat → Bool)
    (x : Fin base → Bool) : List Bool :=
  foldTagged mate choose nodes.zipIdx (List.ofFn x)

def patched {base : Nat} (p : Model) (mate : Nat) (choose : Nat → Bool) (x : Fin base → Bool) : Bool :=
  (tape p.nodes mate choose x).getLastD false ^^ p.flip

private def value {base : Nat} (nodes : List PortPair) (mate : Nat) (choose : Nat → Bool)
    (x : Fin base → Bool) (wire : Nat) : Bool := (tape nodes mate choose x).getD wire false

private theorem raw_value {base : Nat} (nodes : List PortPair) (mate : Nat) (choose : Nat → Bool)
    (x : Fin base → Bool) (i : Nat) (raw : i < base) : value nodes mate choose x i = x ⟨i,raw⟩ := by
  unfold value tape
  rw [fold_read mate choose _ _ (by simpa using raw), List.getD_eq_getElem _ _ (by simpa using raw),
    List.getElem_ofFn]

private theorem gate_value {base : Nat} (nodes : List PortPair) (mate : Nat) (choose : Nat → Bool)
    (x : Fin base → Bool) (order : ordered base nodes) (i : Nat) (index : i < nodes.length) :
    value nodes mate choose x (base + i) = graftGate mate (choose i) (value nodes mate choose x) (atNode nodes i) := by
  have entry : nodes.zipIdx[i]? = some (atNode nodes i,i) := by simp [List.getElem?_zipIdx, at_exists index]
  have refs := ports order index
  have found := fold_at_gate mate choose i nodes.zipIdx (List.ofFn x) entry
    (by simpa using refs.1.trans refs.2) (by simpa using refs.2)
  change (foldTagged mate choose nodes.zipIdx (List.ofFn x)).getD (base+i) false =
    graftGate mate (choose i) (fun w => (foldTagged mate choose nodes.zipIdx (List.ofFn x)).getD w false) (atNode nodes i)
  simpa only [List.length_ofFn] using found

private theorem unique_tape {base : Nat} (nodes : List PortPair) (mate : Nat) (choose : Nat → Bool)
    (x : Fin base → Bool) (order : ordered base nodes) (other : Nat → Bool)
    (raw : ∀ i (inside : i < base), other i = x ⟨i,inside⟩)
    (gates : ∀ i < nodes.length, other (base+i) = graftGate mate (choose i) other (atNode nodes i)) :
    ∀ w < base + nodes.length, value nodes mate choose x w = other w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w prev =>
    intro valid
    by_cases input : w < base
    · rw [raw_value nodes mate choose x w input, raw w input]
    obtain ⟨i,rfl⟩ : ∃ i, w = base + i := ⟨w-base,by omega⟩
    have inside : i < nodes.length := by omega
    have refs := ports order inside
    rw [gate_value nodes mate choose x order i inside, gates i inside]
    unfold graftGate graftOperand
    rw [prev _ (refs.1.trans refs.2) (by omega), prev _ refs.2 (by omega)]

private theorem operand_moved (base mate port cut : Nat) (hasPatch : Bool) (wireValue : Nat → Bool) :
    graftOperand (moveLiteral base cut mate) hasPatch (fun w => wireValue (transpose (base + cut) w))
        (moveLiteral base cut port) = graftOperand mate hasPatch wireValue port := by
  have same : (transpose (base + cut) (port/2) == transpose (base + cut) (mate/2)) = (port/2 == mate/2) := by
    by_cases equal : port/2 = mate/2
    · simp [equal]
    · have different : transpose (base + cut) (port/2) ≠ transpose (base + cut) (mate/2) := by
        intro heq
        exact equal (by simpa only [transpose_twice] using congrArg (transpose (base+cut)) heq)
      simp [equal,different]
  simp [graftOperand,move_base,move_sign,transpose_twice,same]

private theorem gate_moved (base mate cut : Nat) (hasPatch : Bool) (wireValue : Nat → Bool) (gate : PortPair) :
    graftGate (moveLiteral base cut mate) hasPatch (fun w => wireValue (transpose (base + cut) w))
        (movePair base cut gate) = graftGate mate hasPatch wireValue gate := by
  unfold movePair reorderPair
  split <;> simp [graftGate,operand_moved,Bool.and_comm]

private theorem last_value {base : Nat} (p : Model) (mate : Nat) (choose : Nat → Bool)
    (x : Fin base → Bool) : patched p mate choose x =
      (value p.nodes mate choose x (base + p.nodes.length - 1) ^^ p.flip) := by
  have size : (tape p.nodes mate choose x).length = base + p.nodes.length := by
    rw [tape, fold_length]
    simp
  unfold patched value
  rw [getLastD_lookup, size]

theorem exchange_patched {base count cut : Nat} {p next : Model}
    (length : p.nodes.length = count) (order : ordered base p.nodes) (room : cut + 2 < count)
    (nextNodes : next.nodes = exchange base count p.nodes cut) (nextFlip : next.flip = p.flip)
    (nextOrder : ordered base next.nodes) (mate : Nat) (choose : Nat → Bool) (x : Fin base → Bool) :
    patched next (moveLiteral base cut mate) (fun i => choose (transpose cut i)) x = patched p mate choose x := by
  let translated := moveLiteral base cut mate
  let chosen := fun i => choose (transpose cut i)
  let other := fun w => value p.nodes mate choose x (transpose (base + cut) w)
  have nextLength : next.nodes.length = count := nextNodes ▸ exchange_length base count p.nodes cut
  have raw (w : Nat) (small : w < base) : other w = x ⟨w,small⟩ := by
    unfold other
    rw [transpose_early (by omega : w < base + cut), raw_value p.nodes mate choose x w small]
  have gates (i : Nat) (inside : i < next.nodes.length) :
      other (base+i) = graftGate translated (chosen i) other (atNode next.nodes i) := by
    rw [nextLength] at inside
    have older := transpose_bound (by omega : cut + 1 < count) inside
    dsimp [other,translated,chosen]
    rw [transpose_wire, nextNodes, exchange_at _ _ _ inside, gate_moved]
    exact gate_value p.nodes mate choose x order _ (by simpa [length] using older)
  have all := unique_tape next.nodes translated chosen x nextOrder other raw gates
    (base + count - 1) (by omega)
  rw [last_value, last_value, nextLength, length, nextFlip, all]
  unfold other
  rw [transpose_fixed (by omega : base + count - 1 ≠ base + cut)
    (by omega : base + count - 1 ≠ base + cut + 1)]

theorem patched_without_changes {base : Nat} (p : Model) (mate : Nat) (x : Fin base → Bool) :
    patched p mate (fun _ => false) x = eval p (List.ofFn x) := by
  have values (nodes : List PortPair) (i : Nat) (seed : List Bool) :
      foldTagged mate (fun _ => false) (nodes.zipIdx i) seed = wires nodes seed := by
    induction nodes generalizing i seed with
    | nil => rfl
    | cons gate rest ih =>
      simp only [List.zipIdx_cons, foldTagged, List.foldl_cons, wires]
      change foldTagged mate (fun _ => false) (rest.zipIdx (i+1)) (graftStep mate false seed gate) = _
      rw [ih]
      simp [graftStep,graftRead,wires,evalStep]
  simp only [patched,tape,values,eval]

theorem exchange_eval {base count cut : Nat} {p next : Model}
    (length : p.nodes.length = count) (order : ordered base p.nodes) (room : cut + 2 < count)
    (nextNodes : next.nodes = exchange base count p.nodes cut) (nextFlip : next.flip = p.flip)
    (nextOrder : ordered base next.nodes) (x : Fin base → Bool) :
    eval next (List.ofFn x) = eval p (List.ofFn x) := by
  have equal := exchange_patched length order room nextNodes nextFlip nextOrder 0 (fun _ => false) x
  rw [patched_without_changes, patched_without_changes] at equal
  exact equal

end L127597.OrderMove

namespace L127597.Aig.BinaryOrder.Check

def packWords : List Nat → Nat
  | [] => 0
  | x :: xs => (packWords xs <<< 32) ||| x

def laneOnes : Nat → Nat
  | 0 => 0
  | n + 1 => (laneOnes n <<< 32) + 1

def smear : Nat → Nat → Nat
  | 0, w => w
  | width + 1, w =>
    let spread := smear width w
    spread ||| (spread >>> (2 ^ width))

def matchingLanes (packed ones mask needed : Nat) : Nat :=
  let diff := (packed &&& (ones * mask)) ^^^ (ones * needed)
  (smear 5 diff &&& ones) ^^^ ones

def allLanes : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, present, first, check => if present = 0 then true else check first
  | depth + 1, present, first, check =>
    if present = 0 then true else
      let half := 2 ^ depth
      let split := 32 * half
      allLanes depth (present &&& ((1 <<< split) - 1)) first check &&
      allLanes depth (present >>> split) (first + half) check

theorem pack_bit (words : List Nat) (small : ∀ x ∈ words, x < 2 ^ 32)
    {i bit value : Nat} (atI : words[i]? = some value) (inside : bit < 32) :
    (packWords words).testBit (32 * i + bit) = value.testBit bit := by
  induction words generalizing i with
  | nil => simp at atI
  | cons x rest ih =>
    have xSmall := small x (by simp)
    cases i with
    | zero =>
      have eq : x = value := by simpa using atI
      subst value
      simp [packWords, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.not_le_of_lt inside]
    | succ i =>
      have before : 32 ≤ 32 * (i + 1) + bit := by omega
      have larger : (x.testBit (32 * (i + 1) + bit)) = false :=
        Nat.testBit_lt_two_pow (xSmall.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two before))
      simp only [packWords, Nat.testBit_or, Nat.testBit_shiftLeft, before, decide_true, Bool.true_and,
        larger, Bool.or_false]
      rw [show 32 * (i + 1) + bit - 32 = 32 * i + bit by omega]
      exact ih (fun y mem => small y (List.mem_cons_of_mem _ mem)) (by simpa using atI)

private theorem ones_mul (length value : Nat) (small : value < 2 ^ 32) :
    laneOnes length * value = packWords (List.replicate length value) := by
  induction length with
  | zero => simp [laneOnes, packWords]
  | succ n ih =>
    rw [laneOnes, Nat.add_mul, Nat.one_mul, Nat.shiftLeft_eq, Nat.mul_right_comm, ih,
      ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt small]
    rfl

private theorem cross_zero (x y : Nat) (small : y < 2 ^ 32) : (x <<< 32) &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [Nat.testBit_and, Nat.testBit_shiftLeft]
  by_cases lo : bit < 32
  · simp [show ¬32 ≤ bit by omega]
  · have zero := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 32 ≤ bit)))
    simp [zero]

theorem pack_take_and (words : List Nat) (count constant : Nat) (enough : count ≤ words.length)
    (small : ∀ w ∈ words, w < 2 ^ 32) (cSmall : constant < 2 ^ 32) :
    packWords ((words.take count).map (fun w => w &&& constant)) =
      packWords words &&& (laneOnes count * constant) := by
  induction count generalizing words with
  | zero => simp [packWords, laneOnes]
  | succ count ih =>
    cases words with
    | nil => simp at enough
    | cons word rest =>
      have wordSmall := small word (by simp)
      have less : count ≤ rest.length := by simpa using enough
      have columns := ih rest less (fun w mem => small w (List.mem_cons_of_mem _ mem))
      have rep : laneOnes (count + 1) * constant =
          ((laneOnes count * constant) <<< 32) ||| constant := by
        rw [laneOnes, Nat.add_mul, Nat.one_mul, Nat.shiftLeft_eq, Nat.mul_right_comm,
          ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt cSmall]
      simp only [List.take_succ_cons, List.map_cons, packWords]
      rw [columns, Nat.shiftLeft_and_distrib, rep, Nat.and_or_distrib_left,
        Nat.and_or_distrib_right, Nat.and_or_distrib_right,
        Nat.and_comm word ((laneOnes count * constant) <<< 32), cross_zero _ _ wordSmall,
        cross_zero _ _ cSmall]
      simp

theorem pack_append (front rest : List Nat) :
    packWords (front ++ rest) = (packWords rest <<< (32 * front.length)) ||| packWords front := by
  induction front with
  | nil => simp [packWords]
  | cons word front ih =>
    simp only [List.cons_append, List.length_cons, packWords, ih,
      Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.or_assoc]
    rw [show 32 * front.length + 32 = 32 * (front.length + 1) by omega]

theorem lane_bit {n value i j : Nat} (h : i < n) (inside : j < 32)
    (small : value < 2 ^ 32) :
    (laneOnes n * value).testBit (32 * i + j) = value.testBit j := by
  rw [ones_mul n value small]
  apply pack_bit (List.replicate n value) _ _ inside
  · intro x hx
    rw [List.mem_replicate] at hx
    rw [hx.2]
    exact small
  · simp [h]

private theorem smear_zero (width word start : Nat)
    (zero : ∀ j < 2 ^ width, word.testBit (start + j) = false) :
    (smear width word).testBit start = false := by
  induction width generalizing start with
  | zero => simpa [smear] using zero 0 (by decide)
  | succ width ih =>
    simp only [smear, Nat.testBit_or, Nat.testBit_shiftRight]
    have up : (smear width word).testBit (2 ^ width + start) = false := by
      apply ih
      intro j h
      rw [show 2 ^ width + start + j = start + (2 ^ width + j) by omega]
      exact zero (2 ^ width + j) (by rw [Nat.pow_succ]; omega)
    rw [ih start (fun j h => zero j (by rw [Nat.pow_succ]; omega)), up]
    rfl

private theorem unmarked {words : List Nat} {mask needed value i : Nat}
    (small : ∀ x ∈ words, x < 2 ^ 32)
    (maskSmall : mask < 2 ^ 32) (neededSmall : needed < 2 ^ 32)
    (get : words[i]? = some value) (matched : value &&& mask = needed) :
    let spread := laneOnes words.length
    let diff := (packWords words &&& (spread * mask)) ^^^ (spread * needed)
    (smear 5 diff).testBit (32 * i) = false ∧ spread.testBit (32 * i) = true := by
  have hi := (List.getElem?_eq_some_iff.mp get).1
  let spread := laneOnes words.length
  let diff := (packWords words &&& (spread * mask)) ^^^ (spread * needed)
  have spreadBit : spread.testBit (32 * i) = true := by
    have h := lane_bit (value := 1) (j := 0) hi (by decide) (by decide)
    simpa [spread] using h
  have zero (j : Nat) (hj : j < 2 ^ 5) : diff.testBit (32 * i + j) = false := by
    have bound : j < 32 := by simpa using hj
    have hb := congrArg (fun z : Nat => z.testBit j) matched
    simp only [diff, spread, Nat.testBit_xor, Nat.testBit_and, pack_bit _ small get bound,
      lane_bit hi bound maskSmall, lane_bit hi bound neededSmall, Nat.testBit_and] at hb ⊢
    rw [hb, Bool.xor_self]
  have bit := smear_zero 5 diff (32 * i) zero
  exact ⟨bit, spreadBit⟩

theorem matchingLane_of_match {words : List Nat} {mask needed value i : Nat}
    (small : ∀ x ∈ words, x < 2 ^ 32)
    (maskSmall : mask < 2 ^ 32) (neededSmall : needed < 2 ^ 32)
    (get : words[i]? = some value) (matched : value &&& mask = needed) :
    (matchingLanes (packWords words) (laneOnes words.length) mask needed).testBit (32 * i) = true := by
  obtain ⟨bit, spreadBit⟩ := unmarked small maskSmall neededSmall get matched
  simp only [matchingLanes, Nat.testBit_xor, Nat.testBit_and, bit, spreadBit]
  decide

theorem allLanes_covers {depth present first i : Nat} {check : Nat → Bool}
    (bound : i < 2 ^ depth) (active : present.testBit (32 * i) = true)
    (verified : allLanes depth present first check = true) : check (first + i) = true := by
  have nonzero : present ≠ 0 := by
    intro eq
    simp [eq] at active
  induction depth generalizing present first i with
  | zero =>
    have iz : i = 0 := by simpa using bound
    subst i
    simpa [allLanes, nonzero] using verified
  | succ depth ih =>
    simp only [allLanes, nonzero, ite_false] at verified
    have parts := Bool.and_eq_true_iff.mp verified
    by_cases left : i < 2 ^ depth
    · have keep : (present &&& ((1 <<< (32 * 2 ^ depth)) - 1)).testBit (32 * i) = true := by
        rw [Nat.one_shiftLeft, Nat.testBit_and, active, Nat.testBit_two_pow_sub_one]
        simp [show 32 * i < 32 * 2 ^ depth by omega]
      apply ih left keep parts.1
      intro eq
      simp [eq] at keep
    · have ix : i - 2 ^ depth < 2 ^ depth := by rw [Nat.pow_succ] at bound; omega
      have keep : (present >>> (32 * 2 ^ depth)).testBit (32 * (i - 2 ^ depth)) = true := by
        rw [Nat.testBit_shiftRight]
        simpa only [show 32 * 2 ^ depth + 32 * (i - 2 ^ depth) = 32 * i by omega] using active
      have nz : present >>> (32 * 2 ^ depth) ≠ 0 := by
        intro eq
        simp [eq] at keep
      have hit := ih ix keep parts.2 nz
      simpa only [show first + 2 ^ depth + (i - 2 ^ depth) = first + i by omega] using hit

end L127597.Aig.BinaryOrder.Check

namespace L127597.Fixed597.TailPack

open Lift L127597.Aig.BinaryOrder.Check

def width (large : Bool) : Nat := if large then 8 else 7

def laneCount (large : Bool) : Nat := if large then 112 else 84

def widthMask : Nat := 0xffff

def supply (words : List Nat) (port : Nat) : Nat := wordRead words port

def meet (words : List Nat) (p : PortPair) : Nat := supply words p.1 &&& supply words p.2

def ready (large : Bool) (words : List Nat) (need : Nat) : List Nat :=
  (List.range (2 * width large)).filter fun port => (supply words port &&& need) == need

def pool (large : Bool) : Array PortPair := (gateChoices (width large)).toArray

def packed (large : Bool) (words : List Nat) : Nat :=
  let vector := packWords ((List.range (2 * width large)).map (supply words))
  (List.range (2 * width large)).foldr (fun right acc =>
    let count := 2 * (right / 2)
    let here := vector &&& (laneOnes count * supply words right)
    (acc <<< (32 * count)) ||| here) 0

def forMatches (large : Bool) (cache mask need : Nat) (check : PortPair → Bool) : Bool :=
  allLanes 7 (matchingLanes cache (laneOnes (laneCount large)) mask need) 0 fun i =>
    check ((pool large)[i]?.getD (0,0))

def tailChain (large : Bool) (words : List Nat) (accepts : PortPair → PortPair → PortPair → Bool)
    (cache goal : Nat) : Bool :=
  (ready large words goal).all fun x =>
    [false,true].all fun negative =>
      let xv := supply words x
      let needed := if negative then xv ^^^ goal else goal
      (ready large words needed).all fun y =>
        let mask := xv &&& supply words y
        let output := (x, 2 * width large + 2 + negative.toNat)
        forMatches large cache mask needed (fun p => accepts p (y,2 * width large) output) &&
        forMatches large cache mask (mask ^^^ needed) (fun p => accepts p (y,2 * width large + 1) output)

def tailParallel (large : Bool) (words : List Nat) (accepts : PortPair → PortPair → PortPair → Bool)
    (cache goal : Nat) : Bool :=
  [false,true].all fun negative =>
    forMatches large cache goal (if negative then 0 else goal) fun q =>
      let qv := if negative then meet words q ^^^ widthMask else meet words q
      let r := 2 * width large + 2 + negative.toNat
      forMatches large cache qv goal (fun p => accepts p q (2 * width large,r)) &&
      forMatches large cache qv (qv ^^^ goal) (fun p => accepts p q (2 * width large + 1,r))

def oppositePort (port : Nat) : Nat := port ^^^ 1

def tailTriangle (large : Bool) (words : List Nat) (accepts : PortPair → PortPair → PortPair → Bool)
    (cache goal : Nat) : Bool :=
  [false,true].all fun negative =>
    let here := 2 * width large + negative.toNat
    let other := 2 * width large + (!negative).toNat
    let output := 2 * width large + 2
    (ready large words goal).all (fun port =>
      let supplied := supply words port
      let need := if negative then supplied ^^^ goal else goal
      forMatches large cache supplied need fun pair =>
        accepts pair (port,here) (here,output) &&
        accepts pair (oppositePort port,here) (here,output+1)) &&
    forMatches large cache widthMask (if negative then goal ^^^ widthMask else goal) (fun pair =>
      (List.range (2 * width large)).all fun port => accepts pair (port,other) (here,output+1))

end L127597.Fixed597.TailPack

namespace L127597.Fixed597.TailPack

open Lift L127597.Aig.BinaryOrder.Check

variable {large : Bool}

def bounded (words : List Nat) : Prop := ∀ word ∈ words, word < 2 ^ 16

def flipWord (neg : Bool) (word : Nat) : Nat := if neg then word ^^^ widthMask else word

def sign (port : Nat) : Bool := port % 2 == 1

def goalWord (flip : Bool) : Nat := if flip then 0xdf52 else 0x20ad

theorem signed_port (port : Nat) : port = 2 * (port/2) + (sign port).toNat := by
  unfold sign
  rcases Nat.mod_two_eq_zero_or_one port with h | h <;> simp [h] <;> omega

theorem supply_small {words : List Nat} (terms : bounded words) (port : Nat) : supply words port < 2 ^ 16 := by
  have cap : words.getD (port/2) 0 < 2 ^ 16 := by
    by_cases found : port/2 < words.length
    · rw [List.getD_eq_getElem _ _ found]
      exact terms _ (List.getElem_mem found)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt found)]
      decide
  apply Nat.xor_lt_two_pow cap
  split <;> decide

theorem meet_small {words : List Nat} (terms : bounded words) (pair : PortPair) : meet words pair < 2 ^ 16 :=
  Nat.and_lt_two_pow _ (supply_small terms pair.2)

theorem flip_small {w : Nat} (size : w < 2 ^ 16) (neg : Bool) : flipWord neg w < 2 ^ 16 := by
  cases neg
  · exact size
  · exact Nat.xor_lt_two_pow size (by decide)

theorem goal_small (flip : Bool) : goalWord flip < 2 ^ 16 := by cases flip <;> decide

theorem gate_choice_mem {w l r : Nat} (order : l/2 < r/2) (earlier : r/2 < w) :
    (l,r) ∈ gateChoices w := by
  exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨l, List.mem_range.mpr (by omega), rfl⟩⟩

private def blockRow (words : List Nat) (right : Nat) : List Nat :=
  (List.range (2 * (right/2))).map fun left => meet words (left,right)

theorem packed_eq (words : List Nat) (terms : bounded words) :
    packed large words = packWords ((gateChoices (width large)).map (meet words)) := by
  let vector := packWords ((List.range (2 * width large)).map (supply words))
  have rowVec (right : Nat) (here : right < (2 * width large)) :
      packWords (blockRow words right) = vector &&& (laneOnes (2 * (right/2)) * supply words right) := by
    have cap : 2 * (right/2) ≤ (2 * width large) := by omega
    have widths : ∀ w ∈ (List.range (2 * width large)).map (supply words), w < 2 ^ 32 := by
      intro w inList
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp inList
      have b := supply_small terms i
      omega
    have factor : supply words right < 2 ^ 32 := by have h := supply_small terms right; omega
    have bitwise := pack_take_and ((List.range (2 * width large)).map (supply words)) (2 * (right/2))
      (supply words right) (by simpa using cap) widths factor
    rw [← List.map_take, List.take_range, min_eq_left cap, List.map_map] at bitwise
    exact bitwise
  have packedRows (rr : List Nat) (inside : ∀ r ∈ rr, r < (2 * width large)) :
      packWords (rr.flatMap (blockRow words)) =
        rr.foldr (fun r acc =>
          let size := 2 * (r/2)
          (acc <<< (32*size)) ||| (vector &&& (laneOnes size * supply words r))) 0 := by
    induction rr with
    | nil => rfl
    | cons right rest ih =>
      have suffix := ih (fun i hi => inside i (List.mem_cons_of_mem _ hi))
      have shape : (blockRow words right).length = 2 * (right/2) := by simp [blockRow]
      simp only [List.flatMap_cons, List.foldr_cons, pack_append, shape,
        rowVec right (inside right (by simp)), suffix]
  have eq : (gateChoices (width large)).map (meet words) = (List.range (2 * width large)).flatMap (blockRow words) := by
    simp only [gateChoices, List.map_flatMap, List.map_map]
    rfl
  rw [eq, packedRows _ (fun _ mem => List.mem_range.mp mem)]
  rfl

theorem matched_pair {words : List Nat} {pair : PortPair} {mask need : Nat} {check : PortPair → Bool}
    (terms : bounded words) (fits : pair ∈ gateChoices (width large)) (cap : mask < 2 ^ 16)
    (hit : meet words pair &&& mask = need)
    (verified : forMatches large (packed large words) mask need check = true) : check pair = true := by
  obtain ⟨i, inside, located⟩ := List.getElem_of_mem fits
  have capI : i < 2 ^ 7 := by
    have total : (gateChoices (width large)).length = laneCount large := by cases large <;> decide +kernel
    rw [total] at inside
    have enough : laneCount large ≤ 128 := by cases large <;> decide
    omega
  have sequence : ((gateChoices (width large)).map (meet words))[i]? = some (meet words pair) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem inside, located]
    rfl
  have size : ∀ word ∈ (gateChoices (width large)).map (meet words), word < 2 ^ 32 := by
    intro word mem
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    have h := meet_small terms p
    omega
  have needSmall : need < 2 ^ 32 := by
    rw [← hit]
    have h := Nat.and_lt_two_pow (meet words pair) cap
    omega
  have active := matchingLane_of_match size (by omega) needSmall sequence hit
  have len : ((gateChoices (width large)).map (meet words)).length = laneCount large := by simp only [List.length_map]; cases large <;> decide +kernel
  rw [len, ← packed_eq words terms] at active
  have found := allLanes_covers capI active verified
  simpa [pool, Nat.zero_add, List.getElem?_eq_getElem inside, located] using found

theorem belongs_ready {words : List Nat} {port wanted : Nat} (cap : port/2 < width large)
    (yes : supply words port &&& wanted = wanted) : port ∈ ready large words wanted := by
  simp [ready, yes]
  omega

theorem covering_left {a b value : Nat} (eq : a &&& b = value) : a &&& value = value := by
  rw [← eq, ← Nat.and_assoc, Nat.and_self]

theorem covering_right {a b value : Nat} (eq : a &&& b = value) : b &&& value = value := by
  rw [Nat.and_comm] at eq
  exact covering_left eq

theorem match_unflip {mask w value : Nat} (neg : Bool) (maskSmall : mask < 2 ^ 16)
    (found : mask &&& flipWord neg w = value) : w &&& mask = (if neg then mask ^^^ value else value) := by
  cases neg
  · exact (Nat.and_comm ..).trans found
  · have full : mask &&& widthMask = mask := Nat.and_two_pow_sub_one_of_lt_two_pow maskSmall
    simp only [flipWord, ite_true, Nat.and_xor_distrib_left, full] at found
    have solved := congrArg (fun x => x ^^^ mask) found
    simpa [Nat.xor_assoc, Nat.xor_comm value mask, Nat.and_comm] using solved

end L127597.Fixed597.TailPack

namespace L127597.Fixed597.CoreSix

open Lift
open L127597.Aig.BinaryOrder.Check (allLanes packWords laneOnes matchingLanes)

def rawWords : List Nat := [0xaaaa, 0xcccc, 0xf0f0, 0xff00]

def widthMask : Nat := 0xffff

def careWord (w : Nat) : Nat :=
  let packed := ((w >>> 1) &&& 1) ||| ((w >>> 5) &&& 14) ||| ((w >>> 8) &&& 48) ||| ((w >>> 9) &&& 64)
  if w.testBit 0 then packed ^^^ 127 else packed

def rawCare : Nat := (1 <<< 101) ||| (1 <<< 70) ||| (1 <<< 118) ||| (1 <<< 120)

structure Prefix where
  words : List Nat
  seen : Nat
  read : Nat
  reversed : List PortPair

def start : Prefix := ⟨rawWords, rawCare, 0, []⟩

def grow (state : Prefix) (gate : PortPair) : Option Prefix :=
  let word := wordRead state.words gate.1 &&& wordRead state.words gate.2
  let care := careWord word
  if care == 0 || state.seen.testBit care then none else
    some ⟨state.words ++ [word], state.seen ||| (1 <<< care), markUsed state.read gate,
      gate :: state.reversed⟩

def supply (state : Prefix) (port : Nat) : Nat := wordRead state.words port

def meet (state : Prefix) (p : PortPair) : Nat := supply state p.1 &&& supply state p.2

def packed (state : Prefix) : Nat := TailPack.packed false state.words

def admitted (roster : List Model) (state : Prefix) (flip : Bool) (p q r : PortPair) : Bool :=
  if markUsed (markUsed (markUsed state.read p) q) r == 511 then
    roster.any fun witness => decide (witness = ⟨state.reversed.reverse ++ [p,q,r], flip⟩)
  else true

def tailChain (roster : List Model) (state : Prefix) (cache goal : Nat) (flip : Bool) : Bool :=
  TailPack.tailChain false state.words (admitted roster state flip) cache goal

def tailParallel (roster : List Model) (state : Prefix) (cache goal : Nat) (flip : Bool) : Bool :=
  TailPack.tailParallel false state.words (admitted roster state flip) cache goal

def tailTriangle (roster : List Model) (state : Prefix) (cache goal : Nat) (flip : Bool) : Bool :=
  TailPack.tailTriangle false state.words (admitted roster state flip) cache goal

def checkTail (roster : List Model) (state : Prefix) : Bool :=
  let cache := packed state
  [false,true].all fun flip =>
    let goal := if flip then 0xdf52 else 0x20ad
    tailChain roster state cache goal flip && tailParallel roster state cache goal flip &&
      tailTriangle roster state cache goal flip

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.CoreSix

open Lift
open L127597.Aig.BinaryOrder.Check
  (allLanes_covers laneOnes packWords pack_take_and pack_append matchingLane_of_match)

def bounded (state : Prefix) : Prop := TailPack.bounded state.words

def flipWord (neg : Bool) (word : Nat) : Nat := if neg then word ^^^ widthMask else word

def sign (port : Nat) : Bool := port % 2 == 1

theorem signed_port (port : Nat) : port = 2 * (port/2) + (sign port).toNat := TailPack.signed_port port

abbrev gate_choice_mem := @TailPack.gate_choice_mem

def goalWord (flip : Bool) : Nat := if flip then 0xdf52 else 0x20ad

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.Lift

def prerequisiteWires (nodes : List PortPair) : List Nat := nodes.flatMap fun g => [g.1/2, g.2/2]

def boundaryWires (before : Nat) (nodes : List PortPair) : Finset Nat :=
  (prerequisiteWires nodes).toFinset.filter (· < before)

theorem used_iff {nodes : List PortPair} {wire : Nat} : used nodes wire ↔ wire ∈ prerequisiteWires nodes := by
  unfold used prerequisiteWires
  constructor
  · rintro ⟨a,b,whereItIs,fromPort⟩
    exact List.mem_flatMap.mpr ⟨(a,b),whereItIs, by simpa [eq_comm] using fromPort⟩
  · intro read
    obtain ⟨⟨a,b⟩, whereItIs, fromPort⟩ := List.mem_flatMap.mp read
    exact ⟨a,b,whereItIs, by simpa [eq_comm] using fromPort⟩

theorem reads_append (pre post : List PortPair) : prerequisiteWires (pre ++ post) =
    prerequisiteWires pre ++ prerequisiteWires post := by simp [prerequisiteWires]

theorem reads_length (nodes : List PortPair) : (prerequisiteWires nodes).length = 2 * nodes.length := by
  induction nodes with
  | nil => rfl
  | cons g rest ih =>
    change ([g.1/2,g.2/2] ++ prerequisiteWires rest).length = 2 * (rest.length + 1)
    simp [ih]
    omega

theorem prior_last_unused {width : Nat} {full pre post : List PortPair} (shape : full = pre ++ post)
    (legal : ordered width full) {wire : Nat} (usedBefore : used pre wire) : wire + 1 < width + pre.length := by
  obtain ⟨a,b,whence,whereItIs⟩ := usedBefore
  obtain ⟨i,inside,found⟩ := List.getElem_of_mem whence
  have port : full[i]? = some (a,b) := by
    rw [shape, List.getElem?_append_left inside, List.getElem?_eq_getElem inside, found]
  have prior := legal i a b port
  rcases whereItIs with rfl | rfl <;> omega

theorem early_used {width : Nat} {full pre post : List PortPair} (shape : full = pre ++ post)
    (legal : ordered width full) {wire : Nat} (usedBefore : used pre wire) : wire < width + pre.length :=
  (Nat.lt_succ_self _).trans (prior_last_unused shape legal usedBefore)

theorem boundary_mem {before wire : Nat} {nodes : List PortPair} :
    wire ∈ boundaryWires before nodes ↔ used nodes wire ∧ wire < before := by
  simp [boundaryWires, used_iff]

private theorem boundary_footprint {width : Nat} {full pre post : List PortPair} (shape : full = pre ++ post)
    (legal : ordered width full) (all : live width full) (suffix : post ≠ []) :
    (boundaryWires (width + pre.length) post).card ≤ post.length + 1 ∧
    ((boundaryWires (width + pre.length) post).card = post.length + 1 → (prerequisiteWires post).Nodup) := by
  let before := width + pre.length
  let older := boundaryWires before post
  let newer := Finset.Ico before (width + full.length - 1)
  let reads := (prerequisiteWires post).toFinset
  have includeNew : newer ⊆ reads := by
    intro wire fresh
    have ⟨start,ending⟩ := Finset.mem_Ico.mp fresh
    have required := used_iff.mp (all wire (by omega))
    rw [shape, reads_append, List.mem_append] at required
    exact List.mem_toFinset.mpr (required.resolve_left (fun misplaced => by
      have h := early_used shape legal (used_iff.mpr misplaced)
      exact (Nat.not_lt_of_ge start) h))
  have union : older ∪ newer ⊆ reads := by
    intro wire included
    rcases Finset.mem_union.mp included with old | new
    · exact List.mem_toFinset.mpr (used_iff.mp (boundary_mem.mp old).1)
    · exact includeNew new
  have disjoint : Disjoint older newer := Finset.disjoint_left.mpr (fun _ a b =>
    (Nat.not_lt_of_ge (Finset.mem_Ico.mp b).1) (boundary_mem.mp a).2)
  have lower := Finset.card_le_card union
  have upper : reads.card ≤ 2 * post.length := (List.toFinset_card_le _).trans_eq (reads_length post)
  rw [Finset.card_union_of_disjoint disjoint] at lower
  have size : newer.card = width + full.length - 1 - before := Nat.card_Ico _ _
  have sequence : full.length = pre.length + post.length := by simp [shape]
  have positive : 0 < post.length := List.length_pos_iff.mpr suffix
  dsimp only [before] at size
  rw [size] at lower
  change older.card ≤ post.length + 1 ∧ (older.card = post.length + 1 → (prerequisiteWires post).Nodup)
  refine ⟨by omega, fun equality => ?_⟩
  have card : reads.card = (prerequisiteWires post).length := by rw [reads_length]; omega
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp card

theorem boundary_card {width : Nat} {full pre post : List PortPair} (shape : full = pre ++ post)
    (legal : ordered width full) (all : live width full) (suffix : post ≠ []) :
    (boundaryWires (width + pre.length) post).card ≤ post.length + 1 :=
  (boundary_footprint shape legal all suffix).1

theorem boundary_linear {width : Nat} {full pre post : List PortPair} (shape : full = pre ++ post)
    (legal : ordered width full) (all : live width full) (suffix : post ≠ [])
    (complete : (boundaryWires (width + pre.length) post).card = post.length + 1) :
    (prerequisiteWires post).Nodup := (boundary_footprint shape legal all suffix).2 complete

theorem must_cross {width : Nat} {full pre post : List PortPair} (shape : full = pre ++ post)
    (all : live width full) (suffix : post ≠ []) {wire : Nat} (earlier : wire < width + pre.length)
    (unread : ¬ used pre wire) : wire ∈ boundaryWires (width + pre.length) post := by
  have size : full.length = pre.length + post.length := by simp [shape]
  have positive : 0 < post.length := List.length_pos_iff.mpr suffix
  have reader := used_iff.mp (all wire (by omega))
  rw [shape, reads_append, List.mem_append] at reader
  exact boundary_mem.mpr ⟨used_iff.mpr (reader.resolve_left (fun earlier => unread (used_iff.mpr earlier))), earlier⟩

theorem wires_length (nodes : List PortPair) (initial : List Bool) :
    (wires nodes initial).length = initial.length + nodes.length := by
  induction nodes generalizing initial with
  | nil => rfl
  | cons g rest ih =>
    change (wires rest (evalStep initial g)).length = _
    rw [ih]
    simp [evalStep]
    omega

theorem words_length (nodes : List PortPair) (initial : List Nat) :
    (nodes.foldl wordStep initial).length = initial.length + nodes.length := by
  induction nodes generalizing initial with
  | nil => rfl
  | cons g rest ih =>
    rw [List.foldl_cons, ih]
    simp [wordStep]
    omega

theorem equal_suffix (nodes : List PortPair) {left right : List Bool} (size : left.length = right.length)
    (agree : ∀ w < left.length, used nodes w → left.getD w false = right.getD w false) :
    ∃ suffix, suffix.length = nodes.length ∧ wires nodes left = left ++ suffix ∧
      wires nodes right = right ++ suffix := by
  induction nodes generalizing left right with
  | nil => exact ⟨[], rfl, by simp [wires], by simp [wires]⟩
  | cons gate rest ih =>
    have readEq (l : Nat) (present : used (gate :: rest) (l/2)) : readBit left l = readBit right l := by
      unfold readBit
      by_cases valid : l/2 < left.length
      · rw [agree _ valid present]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    have first : used (gate :: rest) (gate.1/2) := ⟨gate.1,gate.2,by simp,Or.inl rfl⟩
    have second : used (gate :: rest) (gate.2/2) := ⟨gate.1,gate.2,by simp,Or.inr rfl⟩
    let bit := readBit left gate.1 && readBit left gate.2
    have addLeft : evalStep left gate = left ++ [bit] := rfl
    have addRight : evalStep right gate = right ++ [bit] := by
      unfold evalStep bit
      rw [readEq _ first, readEq _ second]
    have nextSize : (left ++ [bit]).length = (right ++ [bit]).length := by simp [size]
    have nextAgree (w : Nat) (inside : w < (left ++ [bit]).length) (usedLater : used rest w) :
        (left ++ [bit]).getD w false = (right ++ [bit]).getD w false := by
      by_cases old : w < left.length
      · rw [List.getD_append _ _ _ _ old, List.getD_append _ _ _ _ (by omega)]
        apply agree w old
        obtain ⟨a,b,mem,earlier⟩ := usedLater
        exact ⟨a,b,List.mem_cons_of_mem _ mem,earlier⟩
      · have endAt : w = left.length := by simp at inside; omega
        subst w
        simp [size]
    obtain ⟨suffix,count,l,r⟩ := ih nextSize nextAgree
    exact ⟨bit :: suffix, by simp [count],
      by simpa [wires, addLeft, List.append_assoc] using l,
      by simpa [wires, addRight, List.append_assoc] using r⟩

end L127597.Fixed597.Lift

namespace L126597.AigCare

def gateOps (x y : Nat) : List Nat :=
  [x &&& y, x ||| y, x &&& (127 ^^^ y), (127 ^^^ x) &&& y]

inductive Reach (base : List Nat) : Nat → List Nat → Prop
  | zero : Reach base 0 base
  | step {k : Nat} {state : List Nat} {x y z : Nat} :
      Reach base k state → x ∈ state → y ∈ state → z ∈ gateOps x y →
        Reach base (k + 1) (z :: state)

end L126597.AigCare

namespace L126597.CircuitMasks

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L126597.AigCare

private def pack (f : Fin 7 → Bool) : BitVec 7 :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

private theorem pack_bit (f : Fin 7 → Bool) {i : Nat} (hi : i < 7) :
    (pack f).getLsbD i = f ⟨i, hi⟩ := by
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

private def representative (f : Fin 8 → Bool) : BitVec 7 :=
  pack (fun i => f i.succ != f 0)

def mask (f : Fin 8 → Bool) : Nat := (representative f).toNat

private theorem representative_bit (f : Fin 8 → Bool) {i : Nat} (hi : i < 7) :
    (representative f).getLsbD i = (f (Fin.succ ⟨i, hi⟩) != f 0) := pack_bit _ hi

theorem constant (x : Bool) : representative (fun _ => x) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [representative_bit _ hi]

theorem complement (f : Fin 8 → Bool) :
    representative (fun i => !f i) = representative f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [representative_bit _ hi, representative_bit _ hi]
  cases f 0 <;> cases f (Fin.succ ⟨i, hi⟩) <;> rfl

private theorem and_cases (f g : Fin 8 → Bool) :
    let p := representative f
    let q := representative g
    let r := representative (fun i => f i && g i)
    r = p &&& q ∨ r = p ||| q ∨ r = p &&& ~~~q ∨ r = ~~~p &&& q := by
  dsimp only
  cases hf : f 0 <;> cases hg : g 0
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, representative_bit _ hi, hf, hg]
    cases f (Fin.succ ⟨i, hi⟩) <;> cases g (Fin.succ ⟨i, hi⟩) <;> rfl
  · right; right; left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, representative_bit _ hi, hi,
      decide_true, Bool.true_and, hf, hg]
    cases f (Fin.succ ⟨i, hi⟩) <;> cases g (Fin.succ ⟨i, hi⟩) <;> rfl
  · right; right; right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, representative_bit _ hi, hi,
      decide_true, Bool.true_and, hf, hg]
    cases f (Fin.succ ⟨i, hi⟩) <;> cases g (Fin.succ ⟨i, hi⟩) <;> rfl
  · right; left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, representative_bit _ hi, hf, hg]
    cases f (Fin.succ ⟨i, hi⟩) <;> cases g (Fin.succ ⟨i, hi⟩) <;> rfl

theorem and_gateOps (f g : Fin 8 → Bool) :
    mask (fun i => f i && g i) ∈ gateOps (mask f) (mask g) := by
  have invert (a : BitVec 7) : (~~~a).toNat = 127 ^^^ a.toNat := by
    rw [← BitVec.allOnes_xor, BitVec.toNat_xor]
    rfl
  rcases and_cases f g with h | h | h | h
  · simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl (by simpa only [mask, BitVec.toNat_and] using congrArg BitVec.toNat h)
  · simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inl (by simpa only [mask, BitVec.toNat_or] using congrArg BitVec.toNat h))
  · simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inl (by simpa only [mask, BitVec.toNat_and, invert] using congrArg BitVec.toNat h)))
  · simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inr (by simpa only [mask, BitVec.toNat_and, invert] using congrArg BitVec.toNat h)))

def nonNot (g : Gate) : Bool :=
  match g.op with
  | .not => false
  | _ => true

theorem small_mask (f : Fin 8 → Bool) : mask f < 128 :=
  (representative f).isLt

end L126597.CircuitMasks

namespace L127597.Fixed597

open PEqualNP.MetaComplexity L126597.AigCare L126597.CircuitMasks

def rows (r : Fin 8) (pin : Fin 4) : Bool :=
  (([0,1,6,7,8,12,13,15] : List Nat).getD r.val 0).testBit pin.val

def target20ad (x : Fin 4 → Bool) : Bool := (0x20ad : Nat).testBit (tableIndex x)

private def Known (state : List Nat) (x : Fin 8 → Bool) : Prop :=
  mask x = 0 ∨ mask x ∈ state

private def Seen (state : List Nat) (signals : Fin 8 → List Bool) : Prop :=
  ∀ i, Known state (fun r => (signals r).getD i false)

private theorem xor_mask (x : Fin 8 → Bool) (phase : Bool) :
    mask (fun r => x r ^^ phase) = mask x := by
  cases phase
  · simp
  · simp only [Bool.xor_true]
    exact congrArg BitVec.toNat (complement x)

private theorem read_mask (signals : Fin 8 → List Bool) (port : Nat) :
    mask (fun r => Lift.readBit (signals r) port) = mask (fun r => (signals r).getD (port/2) false) :=
  xor_mask _ _

private theorem known_port {state : List Nat} {signals : Fin 8 → List Bool}
    (prior : Seen state signals) (port : Nat) : Known state (fun r => Lift.readBit (signals r) port) := by
  unfold Known
  rw [read_mask]
  exact prior (port/2)

private theorem and_known {k : Nat} {base current : List Nat} {lhs rhs : Fin 8 → Bool}
    (reachable : Reach base k current) (left : Known current lhs) (right : Known current rhs) :
    ∃ j state, j ≤ k + 1 ∧ Reach base j state ∧ (∀ n ∈ current, n ∈ state) ∧
      Known state (fun r => lhs r && rhs r) := by
  let z := mask (fun r => lhs r && rhs r)
  have op := and_gateOps lhs rhs
  have keep (h : Known current (fun r => lhs r && rhs r)) :
      ∃ j state, j ≤ k + 1 ∧ Reach base j state ∧ (∀ n ∈ current, n ∈ state) ∧
        Known state (fun r => lhs r && rhs r) := ⟨k, current, by omega, reachable, fun _ h => h, h⟩
  rcases left with h | h
  · change mask lhs = 0 at h
    rw [h] at op
    have bound := small_mask rhs
    have same : 127 &&& mask rhs = mask rhs := (Nat.and_comm ..).trans
      (Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) bound)
    have values : z = 0 ∨ z = mask rhs := by
      simp [gateOps, same, z] at op ⊢
      tauto
    exact keep (values.elim Or.inl (fun eq => by simpa [Known, z, eq] using right))
  rcases right with hr | hr
  · change mask rhs = 0 at hr
    rw [hr] at op
    have bound := small_mask lhs
    have same : mask lhs &&& 127 = mask lhs := Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) bound
    have values : z = 0 ∨ z = mask lhs := by
      simp [gateOps, same, z] at op ⊢
      tauto
    apply keep
    rcases values with zero | yes
    · exact Or.inl zero
    · right
      change z ∈ current
      rw [yes]
      exact h
  exact ⟨k+1, z :: current, le_rfl, Reach.step reachable h hr op,
    fun _ mem => List.mem_cons_of_mem _ mem, Or.inr (by simp [z])⟩

private theorem after_step {state next : List Nat} {signals : Fin 8 → List Bool} {width : Nat}
    (lengths : ∀ r, (signals r).length = width) (prior : Seen state signals)
    (keep : ∀ n ∈ state, n ∈ next) (gate : Lift.PortPair)
    (fresh : Known next (fun r => Lift.readBit (signals r) gate.1 && Lift.readBit (signals r) gate.2)) :
    Seen next (fun r => Lift.evalStep (signals r) gate) := by
  intro i
  by_cases atNew : i = width
  · subst i
    have h (r : Fin 8) : (Lift.evalStep (signals r) gate).getD width false =
        (Lift.readBit (signals r) gate.1 && Lift.readBit (signals r) gate.2) := by
      simp [Lift.evalStep, ← lengths r]
    simpa only [h] using fresh
  · have h (r : Fin 8) : (Lift.evalStep (signals r) gate).getD i false = (signals r).getD i false := by
      by_cases earlier : i < width
      · unfold Lift.evalStep
        rw [List.getD_append _ _ _ _ (by simpa [lengths r] using earlier)]
      · rw [List.getD_eq_default _ _ (by unfold Lift.evalStep; simp [lengths]; omega),
          List.getD_eq_default _ _ (by rw [lengths]; omega)]
    simp only [h, Known]
    exact (prior i).imp id (keep _)

private theorem fold_words (nodes : List Lift.PortPair) {base state : List Nat} {k width : Nat}
    {signals : Fin 8 → List Bool} (reachable : Reach base k state) (prior : Seen state signals)
    (lengths : ∀ r, (signals r).length = width) :
    ∃ j next, j ≤ k + nodes.length ∧ Reach base j next ∧ Seen next (fun r => Lift.wires nodes (signals r)) := by
  induction nodes generalizing state signals k width with
  | nil => exact ⟨k, state, Nat.le_refl _, reachable, prior⟩
  | cons gate gates ih =>
    obtain ⟨j, next, jm, jreach, keep, fresh⟩ :=
      and_known reachable (known_port prior gate.1) (known_port prior gate.2)
    have after := after_step lengths prior keep gate fresh
    have newLength (r : Fin 8) : (Lift.evalStep (signals r) gate).length = width + 1 := by
      simp [Lift.evalStep, lengths]
    obtain ⟨i, result, im, reach, known⟩ := ih jreach after newLength
    exact ⟨i, result, by simp; omega, reach, known⟩

private theorem inputs_known : Seen [101,70,118,120] (fun r => List.ofFn (rows r)) := by
  intro i
  by_cases inside : i < 4
  · have h (r : Fin 8) : (List.ofFn (rows r)).getD i false = rows r ⟨i,inside⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_ofFn]
    have base (pin : Fin 4) : Known [101,70,118,120] (fun r => rows r pin) := by
      unfold Known
      fin_cases pin <;> decide
    simpa only [h] using base ⟨i,inside⟩
  · have h (r : Fin 8) : (List.ofFn (rows r)).getD i false = false :=
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)
    left
    rw [show (fun r => (List.ofFn (rows r)).getD i false) = (fun _ => false) from funext h]
    exact congrArg BitVec.toNat (L126597.CircuitMasks.constant false)

theorem restricted_reach (nodes : List Lift.PortPair) (code : Nat)
    (computes : ∀ x : Fin 4 → Bool, Lift.readCode (Lift.wires nodes (List.ofFn x)) code = target20ad x) :
    ∃ j state, j ≤ nodes.length ∧ Reach [101,70,118,120] j state ∧ 91 ∈ state := by
  obtain ⟨i, result, steps, reachable, known⟩ := fold_words nodes (width := 4) Reach.zero inputs_known (by simp)
  have target : mask (fun r => target20ad (rows r)) = 91 := by decide
  have h : mask (fun r => Lift.readCode (Lift.wires nodes (List.ofFn (rows r))) code) = 91 := by
    simpa only [computes] using target
  by_cases constant : code < 2
  · simp [Lift.readCode, constant, mask, L126597.CircuitMasks.constant] at h
  · have source := known_port known (code-2)
    rw [show (fun r => Lift.readBit (Lift.wires nodes (List.ofFn (rows r))) (code - 2)) =
      (fun r => Lift.readCode (Lift.wires nodes (List.ofFn (rows r))) code) from by
        funext r; simp [Lift.readCode, constant]] at source
    unfold Known at source
    rw [h] at source
    exact ⟨i, result, by simpa using steps, reachable, source.resolve_left (by decide)⟩

theorem core_binary_floor
    (excluded : ∀ {k state}, k ≤ 5 → Reach [101,70,118,120] k state → 91 ∉ state)
    {nodes : List Lift.PortPair} {code : Nat}
    (computes : ∀ x : Fin 4 → Bool, Lift.readCode (Lift.wires nodes (List.ofFn x)) code = target20ad x) :
    6 ≤ nodes.length := by
  obtain ⟨k, state, bound, reached, output⟩ := restricted_reach nodes code computes
  by_contra! small
  exact excluded (by omega) reached output

def observedSignals (nodes : List Lift.PortPair) (r : Fin 8) : List Bool :=
  Lift.wires nodes (List.ofFn (rows r))

def knownMask (nodes : List Lift.PortPair) (wire : Nat) : Nat :=
  mask (fun r => (observedSignals nodes r).getD wire false)

def gateMask (nodes : List Lift.PortPair) (gate : Lift.PortPair) : Nat :=
  mask (fun r => Lift.readBit (observedSignals nodes r) gate.1 &&
    Lift.readBit (observedSignals nodes r) gate.2)

private theorem signal_size (nodes : List Lift.PortPair) (seed : List Bool) :
    (Lift.wires nodes seed).length = seed.length + nodes.length := by
  induction nodes generalizing seed with
  | nil => rfl
  | cons gate rest ih =>
    change (Lift.wires rest (Lift.evalStep seed gate)).length = _
    rw [ih]
    simp [Lift.evalStep]
    omega

theorem core_repeat_bound
    (excluded : ∀ {k state}, k ≤ 5 → Reach [101,70,118,120] k state → 91 ∉ state)
    (recurring : List Lift.PortPair → Lift.PortPair → Bool) (tally : List Lift.PortPair → Nat)
    (zero : tally [] = 0)
    (stepCount : ∀ front gate, tally (front ++ [gate]) = tally front + (recurring front gate).toNat)
    (collision : ∀ front gate, recurring front gate = true →
      gateMask front gate = 0 ∨ ∃ i, gateMask front gate = knownMask front i)
    {p : Lift.Model}
    (computes : ∀ x : Fin 4 → Bool, Lift.eval p (List.ofFn x) = target20ad x) :
    tally p.nodes + 6 ≤ p.nodes.length := by
  have reach : ∀ (front : List Lift.PortPair), ∃ k state, k + tally front ≤ front.length ∧
      Reach [101,70,118,120] k state ∧ Seen state (observedSignals front) := by
    intro front
    induction front using List.reverseRecOn with
    | nil => exact ⟨0,_,by simp [zero],Reach.zero,inputs_known⟩
    | append_singleton front gate ih =>
      obtain ⟨k,state,bound,reached,seen⟩ := ih
      have stepResult : ∃ j next, j + (recurring front gate).toNat ≤ k + 1 ∧
          Reach [101,70,118,120] j next ∧ (∀ n ∈ state, n ∈ next) ∧
          Known next (fun r => Lift.readBit (observedSignals front r) gate.1 &&
            Lift.readBit (observedSignals front r) gate.2) := by
        cases h : recurring front gate
        · simpa using and_known reached (known_port seen gate.1) (known_port seen gate.2)
        · refine ⟨k,state,by simp,reached,fun _ hn => hn,?_⟩
          change gateMask front gate = 0 ∨ gateMask front gate ∈ state
          rcases collision front gate h with constant | ⟨i,eq⟩
          · exact Or.inl constant
          · rw [eq]
            exact seen i
      obtain ⟨j,next,more,walking,keep,known⟩ := stepResult
      refine ⟨j,next,?_,walking,?_⟩
      · rw [stepCount,List.length_append,List.length_singleton]
        omega
      · have width (r : Fin 8) : (observedSignals front r).length = 4 + front.length := by
          simp [observedSignals, signal_size]
        have advanced := after_step width seen keep gate known
        have shape : observedSignals (front ++ [gate]) =
            fun r => Lift.evalStep (observedSignals front r) gate := by
          funext r
          simp [observedSignals,Lift.wires,List.foldl_append]
        rw [shape]
        exact advanced
  obtain ⟨k,state,cap,reaches,seen⟩ := reach p.nodes
  have tailKnown : Known state (fun r => (observedSignals p.nodes r).getLastD false) := by
    have h (r : Fin 8) : (observedSignals p.nodes r).getLastD false =
        (observedSignals p.nodes r).getD (4+p.nodes.length-1) false := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      simp only [observedSignals, signal_size, List.length_ofFn, List.getD]
    simpa only [h] using seen (4+p.nodes.length-1)
  have norm : mask (fun r => (observedSignals p.nodes r).getLastD false) = 91 := by
    have h := xor_mask (fun r => (observedSignals p.nodes r).getLastD false) p.flip
    rw [← h]
    change mask (fun r => Lift.eval p (List.ofFn (rows r))) = 91
    simp_rw [computes]
    decide
  unfold Known at tailKnown
  rw [norm] at tailKnown
  by_contra! extra
  exact excluded (by omega) reaches (tailKnown.resolve_left (by decide))

end L127597.Fixed597

namespace L127597.Fixed597.CoreSix

open PEqualNP.MetaComplexity Lift

def computes20ad (p : Model) : Prop :=
  ∀ x : Fin 4 → Bool, eval p (List.ofFn x) = target20ad x

def leftWords (nodes : List PortPair) : List Nat := nodes.foldl wordStep rawWords

def rawInput (row : Fin 16) (pin : Fin 4) : Bool := row.val.testBit pin.val

theorem row_number : ∀ r : Fin 16, tableIndex (rawInput r) = r.val := by decide +kernel

theorem raw_input_bits : ∀ r : Fin 16,
    rawWords.map (fun w => w.testBit r.val) = List.ofFn (rawInput r) := by decide +kernel

theorem left_size (nodes : List PortPair) : (leftWords nodes).length = 4 + nodes.length :=
  words_length nodes rawWords

theorem bounded_words (nodes : List PortPair) : ∀ word ∈ leftWords nodes, word < 2^16 :=
  words_small nodes rawWords (by simp [rawWords])

theorem left_bit (nodes : List PortPair) (row : Fin 16) (w : Nat) :
    ((leftWords nodes).getD w 0).testBit row.val = (wires nodes (List.ofFn (rawInput row))).getD w false := by
  have mapEq := fold_word_bits nodes rawWords row
  rw [raw_input_bits] at mapEq
  rw [← mapEq]
  change ((leftWords nodes).getD w 0).testBit row.val =
    ((leftWords nodes).map (fun v => v.testBit row.val)).getD w false
  simp only [List.getD, List.getElem?_map]
  cases (leftWords nodes)[w]? <;> simp

theorem computes_word {core : Model} (compute : computes20ad core) :
    rightOutput (leftWords core.nodes) core.flip = 0x20ad := by
  apply Nat.eq_of_testBit_eq
  intro row
  by_cases here : row < 16
  · have h := word_output_bits core rawWords (⟨row,here⟩ : Fin 16)
    rw [raw_input_bits, compute, target20ad, row_number] at h
    exact h
  · have high : 16 ≤ row := Nat.le_of_not_gt here
    have first := Nat.testBit_lt_two_pow (i := row) ((output_small core rawWords (by simp [rawWords])).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two high))
    have second := Nat.testBit_lt_two_pow (i := row) ((show (0x20ad : Nat) < 2^16 from by decide).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two high))
    rw [leftWords, first, second]

theorem unflipped_word {core : Model} (compute : computes20ad core) :
    (leftWords core.nodes).getLastD 0 = goalWord core.flip := by
  have truth := computes_word compute
  cases polarity : core.flip
  · simpa [rightOutput, goalWord, polarity] using truth
  · have thought := congrArg (fun n => n ^^^ widthMask) truth
    simpa [rightOutput, goalWord, polarity, widthMask, Nat.xor_assoc] using thought

theorem boundary_separates {core : Model} {front tail : List PortPair}
    (shape : core.nodes = front ++ tail) (tailPresent : tail ≠ []) (correct : computes20ad core)
    {a b : Fin 16} (different : (0x20ad : Nat).testBit a.val ≠ (0x20ad : Nat).testBit b.val) :
    ∃ w ∈ boundaryWires (4+front.length) tail,
      ((leftWords front).getD w 0).testBit a.val ≠ ((leftWords front).getD w 0).testBit b.val := by
  by_contra! no
  let x := wires front (List.ofFn (rawInput a))
  let y := wires front (List.ofFn (rawInput b))
  have lx : x.length = 4 + front.length := by simp [x, wires_length]
  have ly : y.length = 4 + front.length := by simp [y, wires_length]
  have same (w : Nat) (early : w < x.length) (usedLater : used tail w) :
      x.getD w false = y.getD w false := by
    have present := boundary_mem.mpr ⟨usedLater, lx ▸ early⟩
    exact (left_bit front a w).symm.trans ((no w present).trans (left_bit front b w))
  obtain ⟨suffix, len, xEnd, yEnd⟩ := equal_suffix tail (lx.trans ly.symm) same
  have xValue : wires core.nodes (List.ofFn (rawInput a)) = x ++ suffix := by
    simpa [wires, shape, List.foldl_append, x] using xEnd
  have yValue : wires core.nodes (List.ofFn (rawInput b)) = y ++ suffix := by
    simpa [wires, shape, List.foldl_append, y] using yEnd
  have suffixNonempty : suffix ≠ [] := by
    intro empty
    rw [empty] at len
    exact tailPresent (List.length_eq_zero_iff.mp len.symm)
  have eq : eval core (List.ofFn (rawInput a)) = eval core (List.ofFn (rawInput b)) := by
    rw [eval, eval, xValue, yValue]
    simp [List.getLast?_append, List.getLast?_eq_some_getLast suffixNonempty]
  rw [correct, correct, target20ad, target20ad, row_number, row_number] at eq
  exact different eq

end L127597.Fixed597.CoreSix

namespace L127597.Aig

structure Projection where
  flip : Bool
  nodes : List (Nat × Nat)
  deriving DecidableEq

def phaseAt (phases wire : Nat) : Bool :=
  decide (5 ≤ wire) && phases.testBit (wire - 5)

def physical (phases literal : Nat) (isOr : Bool) : Nat :=
  let wire := literal / 2
  let complemented := (literal % 2 == 1) ^^ isOr ^^ phaseAt phases wire
  2 * wire + complemented.toNat

def output (projection : Projection) (phases : Nat) : Nat :=
  physical phases (24 + projection.flip.toNat) false

def inverted (projection : Projection) (phases : Nat) : Nat :=
  let use := fun marked address =>
    if address % 2 == 1 then marked ||| (1 <<< (address / 2)) else marked
  projection.nodes.zipIdx.foldl (fun marked ((left, right), gate) =>
    let isOr := phases.testBit gate
    use (use marked (physical phases left isOr)) (physical phases right isOr))
    (use 0 (output projection phases))

end L127597.Aig

namespace L127597.Aig

open PEqualNP.MetaComplexity

def readLiteral (values : List Bool) (literal : Nat) : Bool :=
  values.getD (literal / 2) false ^^ (literal % 2 == 1)

def stepAig (values : List Bool) (gate : Nat × Nat) : List Bool :=
  values ++ [readLiteral values gate.1 && readLiteral values gate.2]

def aigSignals (nodes : List (Nat × Nat)) (x : Fin 5 → Bool) : List Bool :=
  nodes.foldl stepAig (List.ofFn x)

def evalAig (projection : Projection) (x : Fin 5 → Bool) : Bool :=
  readLiteral (aigSignals projection.nodes x)
    (2 * (4 + projection.nodes.length) + projection.flip.toNat)

structure Admissible (projection : Projection) (phases : Nat) : Prop where
  length : projection.nodes.length = 8
  ordered : ∀ j l r, projection.nodes[j]? = some (l, r) → l / 2 < r / 2 ∧ r / 2 < 5 + j
  phaseRange : phases < 256
  budget : ((List.range 13).filter (inverted projection phases).testBit).length ≤ 2
  computes : ∀ x : Fin 5 → Bool, evalAig projection x = (0xa280aa8d : Nat).testBit (tableIndex x)

end L127597.Aig

namespace L127597.Fixed597.Lift

def negative (port : Nat) : Bool := port % 2 == 1

def readNegative (mode : Nat → Bool) (here : Bool) (port : Nat) : Bool :=
  negative port ^^ here ^^ mode (port / 2)

def putCharge (spent wire : Nat) (on : Bool) : Nat :=
  if on then spent ||| (1 <<< wire) else spent

def readCharge (mode : Nat → Bool) (here : Bool) (spent port : Nat) : Nat :=
  putCharge spent (port / 2) (readNegative mode here port)

def gateCharge (width : Nat) (mode : Nat → Bool) (spent : Nat)
    (gate : PortPair × Nat) : Nat :=
  let here := mode (width + gate.2)
  readCharge mode here (readCharge mode here spent gate.1.1) gate.1.2

def charges (width : Nat) (mode : Nat → Bool) (nodes : List PortPair) (out : Nat) : Nat :=
  nodes.zipIdx.foldl (gateCharge width mode) (readCharge mode false 0 out)

def coreMode (bits wire : Nat) : Bool := decide (4 ≤ wire) && bits.testBit (wire - 4)

def cost4 (p : Model) (phases : Nat) : Nat :=
  ((List.range (4 + p.nodes.length)).filter
    (charges 4 (coreMode phases) p.nodes (2 * (3 + p.nodes.length) + p.flip.toNat)).testBit).length

theorem charge_bit (mode : Nat → Bool) (here : Bool) (spent port wire : Nat) :
    (readCharge mode here spent port).testBit wire = true ↔
      spent.testBit wire = true ∨ (port / 2 = wire ∧ readNegative mode here port = true) := by
  cases eq : readNegative mode here port
  · simp [readCharge, putCharge, eq]
  · simp [readCharge, putCharge, eq, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]

def Owes (width : Nat) (mode : Nat → Bool) (wire : Nat) (gate : PortPair × Nat) : Prop :=
  let here := mode (width + gate.2)
  (gate.1.1 / 2 = wire ∧ readNegative mode here gate.1.1 = true) ∨
    (gate.1.2 / 2 = wire ∧ readNegative mode here gate.1.2 = true)

theorem charge_fold (width : Nat) (mode : Nat → Bool) (wire : Nat)
    (gates : List (PortPair × Nat)) (bits : Nat) :
    (gates.foldl (gateCharge width mode) bits).testBit wire = true ↔
      bits.testBit wire = true ∨ ∃ gate ∈ gates, Owes width mode wire gate := by
  induction gates generalizing bits with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldl_cons, ih]
    simp only [gateCharge, charge_bit, Owes, List.mem_cons]
    aesop

theorem charged (width : Nat) (mode : Nat → Bool) (nodes : List PortPair) (out wire : Nat) :
    (charges width mode nodes out).testBit wire = true ↔
      (out / 2 = wire ∧ readNegative mode false out = true) ∨
        ∃ gate ∈ nodes.zipIdx, Owes width mode wire gate := by
  simp [charges, charge_fold, charge_bit]

private theorem physical_wire (phases port : Nat) (here : Bool) :
    Aig.physical phases port here / 2 = port / 2 := by
  change (2 * (port / 2) + (readNegative (Aig.phaseAt phases) here port).toNat) / 2 = port / 2
  cases h : readNegative (Aig.phaseAt phases) here port <;>
    simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem physical_sign (phases port : Nat) (here : Bool) :
    Aig.physical phases port here % 2 = 1 ↔ readNegative (Aig.phaseAt phases) here port = true := by
  change (2 * (port / 2) + (readNegative (Aig.phaseAt phases) here port).toNat) % 2 = 1 ↔ _
  cases h : readNegative (Aig.phaseAt phases) here port <;>
    simp [Bool.toNat, Nat.add_mod, Nat.mul_mod]

private theorem sourceMode (phases index : Nat) :
    Aig.phaseAt phases (5 + index) = phases.testBit index := by
  simp [Aig.phaseAt]

private theorem use_charge (phases marked port : Nat) (here : Bool) :
    (if Aig.physical phases port here % 2 = 1 then
      marked ||| (1 <<< (Aig.physical phases port here / 2)) else marked) =
      readCharge (Aig.phaseAt phases) here marked port := by
  simp only [physical_wire, physical_sign, readCharge, putCharge]

theorem full_charged (p : Aig.Projection) (phases wire : Nat) (_size : p.nodes.length = 8) :
    (Aig.inverted p phases).testBit wire = true ↔
      (charges 5 (Aig.phaseAt phases) p.nodes (24 + p.flip.toNat)).testBit wire = true := by
  have same : Aig.inverted p phases =
      charges 5 (Aig.phaseAt phases) p.nodes (24 + p.flip.toNat) := by
    unfold Aig.inverted Aig.output charges
    simp only [beq_iff_eq, use_charge]
    congr 1
    funext marked entry
    obtain ⟨⟨l,r⟩,i⟩ := entry
    simp only [gateCharge, sourceMode]
  rw [same]

def wireOf (code : Nat) : Nat := code / 2 - 1

theorem resolved_base (code port : Nat) : (code ^^^ (port % 2)) / 2 = code / 2 := by
  rcases Nat.mod_two_eq_zero_or_one port with hp | hp
  · simp [hp]
  · rw [hp]
    rcases Nat.mod_two_eq_zero_or_one code with hc | hc
    · rw [Nat.xor_one_of_even (Nat.even_iff.mpr hc)]
      omega
    · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr hc)]
      omega

theorem resolved_sign (code port : Nat) :
    negative (code ^^^ (port % 2)) = (negative code ^^ negative port) := by
  unfold negative
  have sum : (code + port % 2) % 2 = (code % 2 + port % 2) % 2 := by omega
  rw [Nat.xor_mod_two_eq, sum]
  rcases Nat.mod_two_eq_zero_or_one port with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one code with hc | hc <;>
    rw [hp, hc] <;> decide

theorem resolved_port (code : Nat) (bound : 2 ≤ code) :
    (code - 2) / 2 = wireOf code ∧ negative (code - 2) = negative code := by
  unfold wireOf negative
  have a : (code - 2) / 2 = code / 2 - 1 := by omega
  have b : (code - 2) % 2 = code % 2 := by omega
  simp [a, b]

def aliasCost (origMode mode : Nat → Bool) (source code : Nat) : Bool :=
  negative code ^^ origMode source ^^ mode (wireOf code)

theorem transfer_read (origMode mode : Nat → Bool) (consumer : Bool) (code port : Nat)
    (bound : 2 ≤ code) :
    readNegative mode consumer ((code ^^^ (port % 2)) - 2) =
      (readNegative origMode consumer port ^^ aliasCost origMode mode (port / 2) code) := by
  have half := resolved_base code port
  have projected : 2 ≤ code ^^^ (port % 2) := by omega
  rcases resolved_port _ projected with ⟨hb, hs⟩
  have w : wireOf (code ^^^ (port % 2)) = wireOf code := by simp [wireOf, half]
  simp only [readNegative, aliasCost, hb, hs, w, resolved_sign]
  generalize h₀ : negative code = a
  generalize h₁ : negative port = b
  generalize h₂ : origMode (port / 2) = c
  generalize h₃ : mode (wireOf code) = d
  cases a <;> cases b <;> cases c <;> cases d <;> cases consumer <;> decide

end L127597.Fixed597.Lift

namespace L127597.Fixed597.CoreSeven

open Lift PEqualNP.MetaComplexity

structure Valid (p : Model) : Prop where
  length : p.nodes.length = 7
  ordered : Lift.ordered 4 p.nodes
  live : Lift.live 4 p.nodes
  computes : ∀ x : Fin 4 → Bool, eval p (List.ofFn x) = target20ad x

def atRow (r : Nat) (i : Fin 4) : Bool := r.testBit i.val

def rawWords : List Nat := [0xaaaa,0xcccc,0xf0f0,0xff00]

def tape (nodes : List PortPair) : List Nat := CoreSix.leftWords nodes

def goalWord (flip : Bool) : Nat := if flip then 0xdf52 else 0x20ad

theorem rowIndex : ∀ r : Fin 16, tableIndex (atRow r.val) = r.val := CoreSix.row_number

theorem tape_append (front tail : List PortPair) :
    tape (front ++ tail) = tail.foldl wordStep (tape front) := by
  simp [tape, CoreSix.leftWords, List.foldl_append]

theorem tape_length (nodes : List PortPair) : (tape nodes).length = 4 + nodes.length := CoreSix.left_size nodes

theorem tape_small (nodes : List PortPair) : ∀ w ∈ tape nodes, w < 2 ^ 16 := CoreSix.bounded_words nodes

theorem wire_bits (nodes : List PortPair) (w : Nat) (r : Fin 16) :
    ((tape nodes).getD w 0).testBit r.val =
      (wires nodes (List.ofFn (atRow r.val))).getD w false := CoreSix.left_bit nodes r w

theorem last_word {p : Model} (ok : Valid p) : (tape p.nodes).getLastD 0 = goalWord p.flip :=
  CoreSix.unflipped_word ok.computes

def readers (nodes : List PortPair) : List Nat := nodes.flatMap fun (a,b) => [a/2,b/2]

theorem readers_append (left right : List PortPair) :
    readers (left ++ right) = readers left ++ readers right := reads_append left right

theorem readers_length (nodes : List PortPair) : (readers nodes).length = 2 * nodes.length := reads_length nodes

theorem pair_readers {nodes : List PortPair} {g : PortPair} (mem : g ∈ nodes) :
    g.1 / 2 ∈ readers nodes ∧ g.2 / 2 ∈ readers nodes :=
  ⟨List.mem_flatMap.mpr ⟨g,mem,by cases g; simp⟩,
    List.mem_flatMap.mpr ⟨g,mem,by cases g; simp⟩⟩

theorem all_read {p : Model} (ok : Valid p) {w : Nat} (hw : w < 10) : w ∈ readers p.nodes :=
  used_iff.mp (ok.live w (by rw [ok.length]; omega))

theorem before_prefix_end {p : Model} (ok : Valid p) {f t : List PortPair}
    (split : p.nodes = f ++ t) {w : Nat} (listed : w ∈ readers f) : w < 4 + f.length :=
  early_used split ok.ordered (used_iff.mpr listed)

def support (width : Nat) (nodes : List PortPair) : Finset Nat :=
  (readers nodes).toFinset.filter (· < width)

theorem mem_support {width w : Nat} {nodes : List PortPair} :
    w ∈ support width nodes ↔ w ∈ readers nodes ∧ w < width := by simp [support]

theorem unread_support {p : Model} (ok : Valid p) {front tail : List PortPair}
    (split : p.nodes = front ++ tail) (strict : front.length < 7) {w : Nat}
    (bound : w < 4 + front.length) (notRead : w ∉ readers front) :
    w ∈ support (4 + front.length) tail := by
  have used := all_read ok (w := w) (by omega)
  rw [split, readers_append, List.mem_append] at used
  exact mem_support.mpr ⟨used.resolve_left notRead, bound⟩

theorem support_bounds {p : Model} (ok : Valid p) {front tail : List PortPair}
    (split : p.nodes = front ++ tail) (strict : front.length < 7) :
    (support (4 + front.length) tail).card ≤ tail.length + 1 ∧
      ((support (4 + front.length) tail).card = tail.length + 1 → (readers tail).Nodup) := by
  let width := 4 + front.length
  let old := support width tail
  let new := Finset.Ico width 10
  let read := (readers tail).toFinset
  have all : old ∪ new ⊆ read := by
    intro w hw
    rcases Finset.mem_union.mp hw with before | after
    · exact List.mem_toFinset.mpr (mem_support.mp before).1
    · obtain ⟨bound, valid⟩ := Finset.mem_Ico.mp after
      have found := all_read ok valid
      rw [split, readers_append, List.mem_append] at found
      exact List.mem_toFinset.mpr (found.resolve_left fun h => by
        have small := before_prefix_end ok split h
        omega)
  have disjoint : Disjoint old new := by
    apply Finset.disjoint_left.mpr
    intro w wl wr
    exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp wr).1) (mem_support.mp wl).2
  have lower := Finset.card_le_card all
  rw [Finset.card_union_of_disjoint disjoint] at lower
  have upper : read.card ≤ (readers tail).length := List.toFinset_card_le _
  have later : new.card = 10 - width := Nat.card_Ico _ _
  have len : front.length + tail.length = 7 := by simpa [split] using ok.length
  rw [readers_length] at upper
  unfold width at later
  change old.card ≤ tail.length + 1 ∧ (old.card = tail.length + 1 → (readers tail).Nodup)
  refine ⟨by omega, fun hit => ?_⟩
  have card : read.card = (readers tail).length := by
    rw [readers_length]
    omega
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp card

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

def SuffixOrdered (start : Nat) (nodes : List (PortPair)) : Prop :=
  ∀ i a b, nodes[i]? = some (a, b) → a / 2 < b / 2 ∧ b / 2 < start + i

theorem suffix_ordered {p : Model} (ok : Valid p) {front tail : List (PortPair)}
    (shape : p.nodes = front ++ tail) : SuffixOrdered (4 + front.length) tail := by
  intro i a b found
  have atFull : p.nodes[front.length + i]? = some (a, b) := by
    rw [shape, List.getElem?_append_right (by omega)]
    simpa using found
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ok.ordered _ _ _ atFull

private def literalSign (literal : Nat) : Bool := literal % 2 == 1

def AlignedSigns (start : Nat) (nodes : List (PortPair)) (signs : Nat → Bool) : Prop :=
  ∀ i a b, nodes[i]? = some (a, b) →
    signs (a / 2) = (signs (start + i) ^^ literalSign a) ∧
    signs (b / 2) = (signs (start + i) ^^ literalSign b)

private theorem ordered_tail {start : Nat} {gate : PortPair} {rest : List (PortPair)}
    (order : SuffixOrdered start (gate :: rest)) : SuffixOrdered (start + 1) rest := by
  intro i a b found
  have next := order (i + 1) a b found
  exact ⟨next.1, by omega⟩

theorem assign_signs (nodes : List (PortPair)) (start : Nat) (resultSign : Bool)
    (linear : (readers nodes).Nodup) (order : SuffixOrdered start nodes) :
    ∃ signs : Nat → Bool, signs (start + nodes.length - 1) = resultSign ∧
      AlignedSigns start nodes signs := by
  induction nodes generalizing start with
  | nil => exact ⟨fun _ => resultSign, rfl, by simp [AlignedSigns]⟩
  | cons gate rest ih =>
    rcases gate with ⟨a, b⟩
    change (a / 2 :: b / 2 :: readers rest).Nodup at linear
    obtain ⟨leftUnused, rightTail⟩ := List.nodup_cons.mp linear
    obtain ⟨rightUnused, thatLinear⟩ := List.nodup_cons.mp rightTail
    have aUnused : a / 2 ∉ readers rest := fun h => leftUnused (List.mem_cons_of_mem _ h)
    obtain ⟨old, final, aligned⟩ := ih (start + 1) thatLinear (ordered_tail order)
    have first := order 0 a b rfl
    simp only [Nat.add_zero] at first
    let signs := fun w => if w = a / 2 then old start ^^ literalSign a else
      if w = b / 2 then old start ^^ literalSign b else old w
    have same (w : Nat) (left : w ≠ a / 2) (right : w ≠ b / 2) :
        signs w = old w := by simp [signs, left, right]
    have greater (w : Nat) (small : start ≤ w) : signs w = old w :=
      same w (by omega) (by omega)
    refine ⟨signs, ?_, ?_⟩
    · have equal : start + ((a, b) :: rest).length - 1 = (start + 1) + rest.length - 1 := by
        simp
      rw [equal, greater]
      · exact final
      · omega
    · intro i x y found
      cases i with
      | zero =>
        have equal : (a, b) = (x, y) := Option.some.inj found
        cases equal
        rw [Nat.add_zero, greater start (by omega)]
        constructor
        · simp [signs]
        · simp [signs, show b / 2 ≠ a / 2 by omega]
      | succ i =>
        have sub : rest[i]? = some (x, y) := found
        obtain ⟨left, right⟩ := pair_readers (List.mem_of_getElem? sub)
        have xSame := same (x / 2) (fun h => aUnused (h ▸ left)) (fun h => rightUnused (h ▸ left))
        have ySame := same (y / 2) (fun h => aUnused (h ▸ right)) (fun h => rightUnused (h ▸ right))
        rw [xSame, ySame, greater _ (by omega),
          show start + (i + 1) = (start + 1) + i by omega]
        exact aligned i x y sub

def SignsLE (signs : Nat → Bool) (x y : List Bool) (wire : Nat) : Prop :=
  (x.getD wire false ^^ signs wire) = true → (y.getD wire false ^^ signs wire) = true

private theorem monotone_and : ∀ s l r a b c d : Bool,
    ((a ^^ (s ^^ l)) = true → (b ^^ (s ^^ l)) = true) →
    ((c ^^ (s ^^ r)) = true → (d ^^ (s ^^ r)) = true) →
    (((a ^^ l) && (c ^^ r)) ^^ s) = true → (((b ^^ l) && (d ^^ r)) ^^ s) = true := by
  decide +kernel

private theorem append_length (wires : List Bool) (gate : PortPair) :
    (evalStep wires gate).length = wires.length + 1 := by simp [evalStep]

theorem propagate_signs (nodes : List (PortPair)) {start dst : Nat} {x y : List Bool}
    (xs : x.length = start) (ys : y.length = start) (bound : dst < start + nodes.length)
    (order : SuffixOrdered start nodes) {signs : Nat → Bool} (aligned : AlignedSigns start nodes signs)
    (initial : ∀ w < start, w ∈ readers nodes ∨ w = dst → SignsLE signs x y w) :
    SignsLE signs (nodes.foldl evalStep x) (nodes.foldl evalStep y) dst := by
  induction nodes generalizing start x y with
  | nil => exact initial dst (by simpa using bound) (Or.inr rfl)
  | cons gate rest ih =>
    rcases gate with ⟨a, b⟩
    have first := order 0 a b rfl
    simp only [Nat.add_zero] at first
    have phase := aligned 0 a b rfl
    simp only [Nat.add_zero] at phase
    have new_order := ordered_tail order
    have next : AlignedSigns (start + 1) rest signs := by
      intro i l r found
      have next := aligned (i + 1) l r found
      simpa only [show start + (i + 1) = (start + 1) + i by omega] using next
    change SignsLE signs (rest.foldl evalStep (evalStep x (a, b)))
      (rest.foldl evalStep (evalStep y (a, b))) dst
    apply ih (xs := by rw [append_length, xs]) (ys := by rw [append_length, ys])
      (bound := by simp only [List.length_cons] at bound; omega) new_order next
    intro w before pressed
    obtain ⟨left, right⟩ := pair_readers (by simp : (a, b) ∈ (a, b) :: rest)
    by_cases earlier : w < start
    · have used : w ∈ readers ((a, b) :: rest) ∨ w = dst := by
        rcases pressed with h | h
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        · exact Or.inr h
      unfold SignsLE evalStep
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      exact initial w earlier used
    · have h : w = start := by omega
      subst w
      have ma := initial (a / 2) (by omega) (Or.inl left)
      have mb := initial (b / 2) first.2 (Or.inl right)
      unfold SignsLE at ma mb ⊢
      rw [phase.1] at ma
      rw [phase.2] at mb
      unfold evalStep
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        xs, ys, Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero]
      exact monotone_and _ _ _ _ _ _ _ ma mb

theorem length_fold (nodes : List PortPair) (start : List Bool) :
    (nodes.foldl evalStep start).length = start.length + nodes.length := by
  induction nodes generalizing start with
  | nil => simp
  | cons g rest ih =>
    rw [List.foldl_cons, ih, append_length]
    simp; omega

theorem last_getD {α : Type} (xs : List α) (fallback : α) :
    xs.getLastD fallback = xs.getD (xs.length - 1) fallback := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs v ih =>
    simp only [List.getLastD_concat, List.length_append,
      List.length_singleton, Nat.add_sub_cancel]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp

theorem saturated_separates {p : Model} (ok : Valid p)
    {front tail : List (PortPair)} (shape : p.nodes = front ++ tail)
    (nonempty : front.length < 7) (full : (support (4 + front.length) tail).card = tail.length + 1) :
    ∃ signs : Nat → Bool, ∀ x y : Fin 4 → Bool,
      eval p (List.ofFn x) = true → eval p (List.ofFn y) = false →
      ∃ w ∈ support (4 + front.length) tail,
        ((wires front (List.ofFn x)).getD w false ^^ signs w) = true ∧
        ((wires front (List.ofFn y)).getD w false ^^ signs w) = false := by
  have order := suffix_ordered ok shape
  have linear := (support_bounds ok shape nonempty).2 full
  obtain ⟨signs, final, aligned⟩ := assign_signs tail (4 + front.length) p.flip linear order
  refine ⟨signs, ?_⟩
  intro x y hx hy
  let frontX := wires front (List.ofFn x)
  let frontY := wires front (List.ofFn y)
  have len (zs : Fin 4 → Bool) : (wires front (List.ofFn zs)).length = 4 + front.length := by
    simp [wires, length_fold]
  have total : front.length + tail.length = 7 := by simpa [shape] using ok.length
  have resultSign : signs 10 = p.flip := by
    rw [show 4 + front.length + tail.length - 1 = 10 by omega] at final
    exact final
  by_contra! impossible
  have comparison := propagate_signs tail (dst := 10) (len x) (len y) (by omega) order aligned
    (fun w inside need => by
      rcases need with reads | target
      · exact fun h => by
          have h' := impossible w (mem_support.mpr ⟨reads, inside⟩) h
          exact Bool.eq_true_of_not_eq_false h'
      · omega)
  unfold SignsLE at comparison
  rw [resultSign] at comparison
  have output (z : Fin 4 → Bool) : eval p (List.ofFn z) =
      ((tail.foldl evalStep (wires front (List.ofFn z))).getD 10 false ^^ p.flip) := by
    have tapeLength : (tail.foldl evalStep (wires front (List.ofFn z))).length = 11 := by
      rw [length_fold, len z]
      omega
    unfold eval
    rw [show wires p.nodes (List.ofFn z) = tail.foldl evalStep (wires front (List.ofFn z)) by
      simp [wires, shape, List.foldl_append]]
    rw [last_getD, tapeLength]
  rw [output] at hx hy
  exact Bool.false_ne_true (hy ▸ comparison hx)

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

def nodeAt (p : Model) (i : Nat) : PortPair := p.nodes[i]?.getD (0, 0)

def WeakOrdered (p : Model) : Prop :=
  ∀ i < 5, key (nodeAt p i) ≤ key (nodeAt p (i + 1))

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

def transpose (first index : Nat) : Nat :=
  if index = first then first + 1 else if index = first + 1 then first else index

theorem transpose_fixed {first index : Nat} (left : index ≠ first) (right : index ≠ first + 1) :
    transpose first index = index := L127597.OrderMove.transpose_fixed left right

theorem transpose_early {first index : Nat} (earlier : index < first) :
    transpose first index = index := L127597.OrderMove.transpose_early earlier

theorem transpose_bound {first index limit : Nat} (swapped : first + 1 < limit) (valid : index < limit) :
    transpose first index < limit := L127597.OrderMove.transpose_bound swapped valid

theorem transpose_wire (cut i : Nat) : transpose (4 + cut) (4 + i) = 4 + transpose cut i :=
  L127597.OrderMove.transpose_wire 4 cut i

@[simp] theorem transpose_twice (first index : Nat) : transpose first (transpose first index) = index :=
  L127597.OrderMove.transpose_twice first index

def moveLiteral (cut literal : Nat) : Nat :=
  2 * transpose (4 + cut) (literal / 2) + literal % 2

@[simp] theorem move_base (cut literal : Nat) :
    moveLiteral cut literal / 2 = transpose (4 + cut) (literal / 2) :=
  L127597.OrderMove.move_base 4 cut literal

@[simp] theorem move_sign (cut literal : Nat) : moveLiteral cut literal % 2 = literal % 2 :=
  L127597.OrderMove.move_sign 4 cut literal

def reorderPair (a b : Nat) : Nat × Nat := if a / 2 < b / 2 then (a,b) else (b,a)

def movePair (cut : Nat) (p : Nat × Nat) : Nat × Nat :=
  reorderPair (moveLiteral cut p.1) (moveLiteral cut p.2)

def exchange (p : Model) (cut : Nat) : Model :=
  let nodes := L127597.OrderMove.exchange 4 7 p.nodes cut
  ⟨nodes, p.flip⟩

@[simp] theorem exchange_length (p : Model) (cut : Nat) : (exchange p cut).nodes.length = 7 :=
  L127597.OrderMove.exchange_length 4 7 p.nodes cut

theorem exchange_at (p : Model) (cut i : Nat) (inside : i < 7) :
    nodeAt (exchange p cut) i = movePair cut (nodeAt p (transpose cut i)) :=
  L127597.OrderMove.exchange_at p.nodes cut i inside

theorem at_exists {p : Model} (length : p.nodes.length = 7) {i : Nat} (inside : i < 7) :
    p.nodes[i]? = some (nodeAt p i) :=
  L127597.OrderMove.at_exists (by simpa [length] using inside)

theorem Valid.ports {p : Model} (ok : Valid p) {i : Nat} (inside : i < 7) :
    (nodeAt p i).1 / 2 < (nodeAt p i).2 / 2 ∧ (nodeAt p i).2 / 2 < 4 + i :=
  L127597.OrderMove.ports ok.ordered (by simpa [ok.length] using inside)

def Independent (p : Model) (cut : Nat) : Prop := (nodeAt p (cut + 1)).2 / 2 < 4 + cut

theorem independent_of_decrease {p : Model} (ok : Valid p) {cut : Nat} (before : cut < 5)
    (decrease : key (nodeAt p (cut + 1)) < key (nodeAt p cut)) : Independent p cut := by
  have earlier := ok.ports (by omega : cut < 7)
  have later := ok.ports (by omega : cut + 1 < 7)
  unfold key at decrease
  unfold Independent
  omega

private theorem exchange_ports {p : Model} (ok : Valid p) {cut i : Nat}
    (before : cut < 5) (inside : i < 7) (independent : Independent p cut) :
    (nodeAt (exchange p cut) i).1 / 2 < (nodeAt (exchange p cut) i).2 / 2 ∧
      (nodeAt (exchange p cut) i).2 / 2 < 4 + i :=
  L127597.OrderMove.exchange_ports ok.length ok.ordered (by omega) inside independent

private theorem exchange_ordered {p : Model} (ok : Valid p) {cut : Nat}
    (before : cut < 5) (independent : Independent p cut) :
    L127597.Fixed597.Lift.ordered 4 (exchange p cut).nodes :=
  L127597.OrderMove.exchange_ordered ok.length ok.ordered (by omega) independent

private theorem exchange_before {p : Model} (ok : Valid p) {cut i : Nat}
    (before : cut < 5) (prior : i < cut) : nodeAt (exchange p cut) i = nodeAt p i :=
  L127597.OrderMove.exchange_before ok.length ok.ordered (by omega) prior

private theorem exchange_first {p : Model} (ok : Valid p) {cut : Nat} (before : cut < 5)
    (independent : Independent p cut) : nodeAt (exchange p cut) cut = nodeAt p (cut + 1) :=
  L127597.OrderMove.exchange_first ok.length ok.ordered (by omega) independent

private theorem exchange_live {p : Model} (ok : Valid p) {cut : Nat} (firstSix : cut < 5) :
    live 4 (exchange p cut).nodes := by
  intro w valid
  rw [exchange_length] at valid
  let old := transpose (4 + cut) w
  have cap : old < 10 := transpose_bound (by omega) (by omega)
  obtain ⟨a,b,mem,port⟩ := ok.live old (by rw [ok.length]; omega)
  obtain ⟨j, earlier, found⟩ := List.getElem_of_mem mem
  have before : j < 7 := ok.length ▸ earlier
  have source : nodeAt p j = (a,b) := by simp [nodeAt, List.getElem?_eq_getElem earlier, found]
  let i := transpose cut j
  have inside : i < 7 := transpose_bound (by omega) before
  have moved : nodeAt (exchange p cut) i = movePair cut (a,b) := by
    rw [exchange_at _ _ _ inside, show transpose cut i = j from transpose_twice _ _, source]
  have listed : movePair cut (a,b) ∈ (exchange p cut).nodes :=
    List.mem_of_getElem? ((at_exists (exchange_length p cut) inside).trans (congrArg some moved))
  have movedWire : ∀ t, t/2 = old → moveLiteral cut t / 2 = w := by
    intro t same
    rw [move_base, same]
    exact transpose_twice _ _
  rcases port with ha | hb
  · unfold movePair reorderPair at listed
    split at listed
    · exact ⟨_,_,listed,Or.inl (movedWire _ ha)⟩
    · exact ⟨_,_,listed,Or.inr (movedWire _ ha)⟩
  · unfold movePair reorderPair at listed
    split at listed
    · exact ⟨_,_,listed,Or.inr (movedWire _ hb)⟩
    · exact ⟨_,_,listed,Or.inl (movedWire _ hb)⟩

theorem exchange_valid {p : Model} (ok : Valid p) {cut : Nat}
    (firstSix : cut < 5) (independent : Independent p cut) : Valid (exchange p cut) where
  length := exchange_length p cut
  ordered := exchange_ordered ok firstSix independent
  live := exchange_live ok firstSix
  computes := fun x =>
    (L127597.OrderMove.exchange_eval (p := p) (next := exchange p cut) ok.length ok.ordered (by omega : cut + 2 < 7)
      rfl rfl (exchange_ordered ok firstSix independent) x).trans (ok.computes x)

private def frontKeys (p : Model) : List Nat :=
  (List.range 6).map fun i => key (nodeAt p i)

def frontWeight (p : Model) : Nat := L127597.OrderMove.score (frontKeys p)

theorem exchange_decreases {p : Model} (ok : Valid p) {cut : Nat} (before : cut < 5)
    (decrease : key (nodeAt p (cut + 1)) < key (nodeAt p cut)) :
    frontWeight (exchange p cut) < frontWeight p := by
  have independent := independent_of_decrease ok before decrease
  have next := exchange_valid ok before independent
  have lookup (q : Model) (i : Nat) (inside : i < 6) :
      (frontKeys q)[i]?.getD 0 = key (nodeAt q i) := by
    simp [frontKeys, List.getElem?_range inside]
  apply L127597.OrderMove.score_drop (cut := cut)
  · simp [frontKeys]
  · simp [frontKeys]; omega
  · intro i prior
    rw [lookup _ _ (by omega), lookup _ _ (by omega), exchange_before ok before prior]
  · rw [lookup _ _ (by omega), lookup _ _ (by omega), exchange_first ok before independent]
    exact decrease
  · intro k present
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp present
    have hi := List.mem_range.mp member
    have ports := next.ports (by omega : i < 7)
    unfold key
    omega

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift Lift.Forward PEqualNP.MetaComplexity

theorem exchange_graft_eval {p : Model} (ok : Valid p) {cut : Nat} (before : cut < 5)
    (orderedAfter : ordered 4 (exchange p cut).nodes) (mate : Nat) (choose : Nat → Bool)
    (x : Fin 4 → Bool) :
    graftEval (exchange p cut) (moveLiteral cut mate) (fun i => choose (transpose cut i)) x =
      graftEval p mate choose x :=
  L127597.OrderMove.exchange_patched (p := p) (next := exchange p cut) ok.length ok.ordered (by omega : cut + 2 < 7)
    rfl rfl orderedAfter mate choose x

theorem exchange_graft {p : Model} (ok : Valid p) {cut : Nat} (before : cut < 5)
    (independent : Independent p cut) (grafted : Grafted p) : Grafted (exchange p cut) := by
  obtain ⟨mate,bound,choose,computed⟩ := grafted
  have validMate : moveLiteral cut mate < 2 * (4 + (exchange p cut).nodes.length) := by
    have small : mate/2 < 11 := by rw [ok.length] at bound; omega
    have shifted : moveLiteral cut mate / 2 < 11 := by
      rw [move_base]
      exact transpose_bound (by omega) small
    rw [exchange_length]
    omega
  refine ⟨moveLiteral cut mate,validMate,fun i => choose (transpose cut i),?_⟩
  intro x
  exact (exchange_graft_eval ok before (exchange_valid ok before independent).ordered mate choose x).trans (computed x)

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.Lift

open PEqualNP.MetaComplexity

private def graftSeed : List Nat := [0xaaaa, 0xcccc, 0xf0f0, 0xff00]

private def graftWordRead (mate : Nat) (set : Bool) (words : List Nat) (port : Nat) : Nat :=
  if set && (port / 2 == mate / 2) then
    if (port % 2 == 1) ^^ (mate % 2 == 1) then 0xffff else 0
  else wordRead words port

private def graftWordStep (mate : Nat) (set : Bool) (words : List Nat) (gate : PortPair) : List Nat :=
  words ++ [graftWordRead mate set words gate.1 &&& graftWordRead mate set words gate.2]

private def branchChoice (mate : Nat) (gate : PortPair) : List Bool :=
  if gate.1 / 2 == mate / 2 || gate.2 / 2 == mate / 2 then [false, true] else [false]

private def rowMatch (output : Nat) : Bool := (output &&& 0xffff) == rightTable

private def graftScan (mate : Nat) (flip : Bool) : List (PortPair × Nat) → List Nat → Bool
  | [], values => !(rowMatch (rightOutput values flip))
  | (gate,_) :: rest, values =>
    (branchChoice mate gate).all fun set => graftScan mate flip rest (graftWordStep mate set values gate)

def rejectGrafts (p : Model) : Bool :=
  (List.range (2 * (4 + p.nodes.length))).all fun mate => graftScan mate p.flip p.nodes.zipIdx graftSeed

private theorem ones_bit (r : Fin 16) : (0xffff : Nat).testBit r.val = true := by
  have eq : (0xffff : Nat) = 2 ^ 16 - 1 := by decide
  rw [eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact r.isLt

private theorem graft_word_read_bits (mate : Nat) (set : Bool) (words : List Nat) (port : Nat) (r : Fin 16) :
    (graftWordRead mate set words port).testBit r.val =
      graftRead mate set (words.map (fun w => w.testBit r.val)) port := by
  unfold graftWordRead graftRead
  split
  · split
    · rename_i h
      rw [ones_bit,h]
    · rename_i h
      rw [Nat.zero_testBit]
      exact (Bool.eq_false_iff.mpr h).symm
  · exact read_bits words port r

private theorem graft_word_step_bits (mate : Nat) (set : Bool) (words : List Nat) (g : PortPair) (r : Fin 16) :
    (graftWordStep mate set words g).map (fun w => w.testBit r.val) =
      graftStep mate set (words.map (fun w => w.testBit r.val)) g := by
  simp [graftWordStep, graftStep, Nat.testBit_and, graft_word_read_bits]

private theorem graft_fold_bits (mate : Nat) (choose : Nat → Bool) (nodes : List (PortPair × Nat))
    (words : List Nat) (r : Fin 16) :
    (nodes.foldl (fun ws (g,i) => graftWordStep mate (choose i) ws g) words).map (fun w => w.testBit r.val) =
      nodes.foldl (fun bs (g,i) => graftStep mate (choose i) bs g) (words.map (fun w => w.testBit r.val)) := by
  induction nodes generalizing words with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨g,i⟩ := entry
    rw [List.foldl_cons, List.foldl_cons, ih, graft_word_step_bits]

private theorem seed_bits : ∀ r : Fin 16, graftSeed.map (fun w => w.testBit r.val) =
    List.ofFn (fun i : Fin 4 => r.val.testBit i.val) := by decide +kernel

private theorem graft_output_bits (p : Model) (mate : Nat) (choose : Nat → Bool) (r : Fin 16) :
    let words := p.nodes.zipIdx.foldl (fun ws (g,i) => graftWordStep mate (choose i) ws g) graftSeed
    (rightOutput words p.flip).testBit r.val = graftEval p mate choose (fun i => r.val.testBit i.val) := by
  dsimp only
  simp only [rightOutput, Nat.testBit_xor, graftEval, graftSignals, ← seed_bits r, ← graft_fold_bits]
  rw [show false = (0 : Nat).testBit r.val from (Nat.zero_testBit _).symm, List.getLastD_map]
  cases p.flip <;> simp [ones_bit]

private theorem follows_graft (mate : Nat) (flip : Bool) (choose : Nat → Bool)
    (nodes : List (PortPair × Nat)) (seed : List Nat)
    (checks : graftScan mate flip nodes seed = true) :
    !(rowMatch (rightOutput (nodes.foldl (fun ws (g,i) => graftWordStep mate (choose i) ws g) seed) flip)) = true := by
  induction nodes generalizing seed with
  | nil => exact checks
  | cons entry rest ih =>
    obtain ⟨g,i⟩ := entry
    simp only [graftScan] at checks
    by_cases refers : (g.1 / 2 == mate / 2 || g.2 / 2 == mate / 2) = true
    · have chosen : choose i ∈ branchChoice mate g := by simp [branchChoice,refers]
      exact ih _ (List.all_eq_true.mp checks _ chosen)
    · have bm := Bool.eq_false_iff.mpr refers
      have split : (g.1 / 2 == mate / 2) = false ∧ (g.2 / 2 == mate / 2) = false := by simpa using bm
      have next : graftWordStep mate (choose i) seed g = graftWordStep mate false seed g := by
        simp [graftWordStep, graftWordRead, split.1, split.2]
      change !(rowMatch (rightOutput (rest.foldl _ (graftWordStep mate (choose i) seed g)) flip)) = true
      rw [next]
      exact ih _ (List.all_eq_true.mp checks false (by simp [branchChoice,refers]))

theorem reject_grafts_sound {p : Model} (checked : rejectGrafts p = true) : ¬ Grafted p := by
  rintro ⟨mate,bound,choose,correct⟩
  have scanned := follows_graft mate p.flip choose p.nodes.zipIdx graftSeed
    (List.all_eq_true.mp checked mate (List.mem_range.mpr bound))
  have allRows : rowMatch (rightOutput
      (p.nodes.zipIdx.foldl (fun ws (g,i) => graftWordStep mate (choose i) ws g) graftSeed) p.flip) = true := by
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro row
    rw [Nat.testBit_and]
    by_cases small : row < 16
    · let r : Fin 16 := ⟨row,small⟩
      have key : ∀ r : Fin 16, tableIndex (fun pin : Fin 4 => r.val.testBit pin.val) = r.val := by decide +kernel
      have bit := (graft_output_bits p mate choose r).trans (correct _)
      rw [key] at bit
      have mask : (0xffff : Nat).testBit row = true := ones_bit r
      rw [mask,Bool.and_true]
      exact bit
    · have power := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt small)
      have first := Nat.testBit_lt_two_pow (i := row) ((show (0xffff : Nat) < 2 ^ 16 by decide).trans_le power)
      have second := Nat.testBit_lt_two_pow (i := row) ((show rightTable < 2 ^ 16 by decide).trans_le power)
      simp [first,second]
  simp [allRows] at scanned

end L127597.Fixed597.Lift

namespace L127597.Fixed597.CoreSeven

def targetOnes : List Nat := [0, 2, 3, 5, 7, 13]
def targetZeros : List Nat := [1, 4, 6, 8, 9, 10, 11, 12, 14, 15]
def allPairs : Nat := 1152921504606846975

def packTen : List Nat → Nat
  | [] => 0
  | a :: rest => (packTen rest <<< 10) ||| a

def zerosOf (word : Nat) : Nat :=
  ((word >>> 1) &&& 1) ||| ((word >>> 3) &&& 2) ||| ((word >>> 4) &&& 4) |||
    ((word >>> 5) &&& 248) ||| ((word >>> 6) &&& 768)

def onesOf (word : Nat) : Nat :=
  packTen (targetOnes.map fun row => if word.testBit row then 1023 else 0)

def edgeModes (word : Nat) : Nat × Nat :=
  let hi := onesOf word
  let lo := zerosOf word * 1127000493261825
  (hi &&& (allPairs ^^^ lo), lo &&& (allPairs ^^^ hi))

def unionModes (e : Nat × Nat) : Nat := e.1 ||| e.2

def directedMode (word : Nat) : Bool → Nat
  | false => (edgeModes word).1
  | true => (edgeModes word).2

def checkModes : List (Nat × Nat) → Nat → Bool
  | [], covered => covered == allPairs
  | (p, q) :: rest, covered =>
    if covered == allPairs then true else
      checkModes rest (covered ||| p) || checkModes rest (covered ||| q)

def directs (words : List Nat) (wires : List Nat) : Bool :=
  checkModes (wires.map fun w => edgeModes (words.getD w 0)) 0

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven.CareTrace

open Lift

abbrev signature := CoreSix.careWord

structure State where
  words : List Nat
  seen : Nat
  repeated : Nat

def initial : State := ⟨CoreSeven.rawWords, CoreSix.rawCare, 0⟩

def blocked (seen word : Nat) : Bool := signature word == 0 || seen.testBit (signature word)

def step (state : State) (gate : PortPair) : State :=
  let next := wordRead state.words gate.1 &&& wordRead state.words gate.2
  ⟨state.words ++ [next], state.seen ||| (1 <<< signature next),
    state.repeated + (blocked state.seen next).toNat⟩

def trace (nodes : List PortPair) : State := nodes.foldl step initial

def repeats (nodes : List PortPair) : Nat := (trace nodes).repeated

theorem step_words (state : State) (gate : PortPair) :
    (step state gate).words = wordStep state.words gate := rfl

theorem trace_words (nodes : List PortPair) :
    (trace nodes).words = CoreSeven.tape nodes := by
  have transfer : ∀ (gates : List PortPair) (start : State),
      (gates.foldl step start).words = gates.foldl wordStep start.words := by
    intro gates
    induction gates with
    | nil => intro; rfl
    | cons gate rest ih => intro start; simp only [List.foldl_cons, ih, step_words]
  exact transfer nodes initial

theorem trace_snoc (nodes : List PortPair) (gate : PortPair) :
    trace (nodes ++ [gate]) = step (trace nodes) gate := by simp [trace, List.foldl_append]

theorem fold_non_decreasing (nodes : List PortPair) (state : State) :
    state.repeated ≤ (nodes.foldl step state).repeated := by
  induction nodes generalizing state with
  | nil => exact Nat.le_refl _
  | cons gate rest ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (Nat.le_add_right _ _) (ih (step state gate))

theorem repeats_prefix (front suffix : List PortPair) :
    repeats front ≤ repeats (front ++ suffix) := by
  simpa only [repeats, trace, List.foldl_append] using
    fold_non_decreasing suffix (trace front)

end L127597.Fixed597.CoreSeven.CareTrace

namespace L127597.Fixed597.CoreSeven

open Lift

structure Prices where
  phases : Nat
  first : Nat
  second : Nat

def noPrice : Nat := 11

def enterPrice (p : Prices) (wire : Nat) : Option Prices :=
  if wire == p.first || wire == p.second then some p
  else if p.first == noPrice then some { p with first := wire }
  else if p.second == noPrice then some { p with second := wire }
  else none

def payFor (p : Prices) (wireLiteral : Nat) (asOr : Bool) : Option Prices :=
  if (wireLiteral % 2 == 1) ^^ asOr ^^ coreMode p.phases (wireLiteral / 2) then
    enterPrice p (wireLiteral / 2)
  else some p

def nextPrice (p : Prices) (input : Nat × Nat) (gate : Nat) (asOr : Bool) : Option Prices :=
  ((payFor p input.1 asOr).bind (fun interim => payFor interim input.2 asOr)).map fun used =>
    { used with phases := if asOr then used.phases ||| (1 <<< gate) else used.phases }

def searchPrice (out : Nat) : List PortPair → Nat → Prices → Bool
  | [], _, p => (payFor p out false).isSome
  | gate :: rest, i, p =>
    [false,true].any fun phase =>
      match nextPrice p gate i phase with
      | none => false
      | some next => searchPrice out rest (i + 1) next

def canPayFast (p : Model) : Bool :=
  searchPrice (20 + p.flip.toNat) p.nodes 0 ⟨0,noPrice,noPrice⟩

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift
open L127597.Aig.BinaryOrder.Check (allLanes packWords laneOnes matchingLanes)

def widthMask : Nat := 0xffff

structure Prefix where
  trace : CareTrace.State
  read : Nat
  edges : List Nat
  reversed : List PortPair

def Prefix.words (p : Prefix) : List Nat := p.trace.words

def active (p : Prefix) : Bool := decide (p.trace.repeated ≤ 1)

def differenceMask (word : Nat) : Nat := unionModes (edgeModes word)

def start : Prefix := ⟨CareTrace.initial, 0, rawWords.map differenceMask, []⟩

def grow (state : Prefix) (gate : PortPair) : Prefix :=
  let word := wordRead state.words gate.1 &&& wordRead state.words gate.2
  ⟨CareTrace.step state.trace gate, markUsed state.read gate, state.edges ++ [differenceMask word],
    gate :: state.reversed⟩

def prefixOrder (state : Prefix) (gate : PortPair) : Bool :=
  state.reversed.head?.all fun previous => decide (key previous ≤ key gate)

def coverTree (words : List Nat) : Nat → Nat → List Nat → List (Nat × Nat) → Bool
  | 0, haveEdges, chosen, _ => (haveEdges == allPairs) && directs words chosen
  | n + 1, haveEdges, chosen, options =>
    if haveEdges == allPairs then true else
      let missing := (allPairs ^^^ haveEdges).log2
      options.any fun (edge, wire) =>
        edge.testBit missing && coverTree words n (haveEdges ||| edge) (wire :: chosen) options

def unread (state : Prefix) : List Nat :=
  (List.range state.words.length).filter (fun wire => !state.read.testBit wire)

def supportTest (state : Prefix) : Bool :=
  let must := unread state
  let cap := 12 - state.words.length
  if must.length > cap then false else
    let seen := must.foldl (fun s w => s ||| state.edges[w]?.getD 0) 0
    coverTree state.words (cap - must.length) seen must state.edges.zipIdx

def supply (state : Prefix) (port : Nat) : Nat := wordRead state.words port

def meet (state : Prefix) (p : PortPair) : Nat := supply state p.1 &&& supply state p.2

def packed (state : Prefix) : Nat := TailPack.packed true state.words

def canPay (model : Model) : Bool :=
  canPayFast model

def admitted (roster : List Model) (state : Prefix) (flip : Bool) (p q r : PortPair) : Bool :=
  let candidate : Model := ⟨state.reversed.reverse ++ [p,q,r], flip⟩
  if markUsed (markUsed (markUsed state.read p) q) r == 1023 &&
      prefixOrder state p && decide (key p ≤ key q) && canPay candidate then
    roster.any fun witness => decide (witness = candidate)
  else true

def tailChain (roster : List Model) (state : Prefix) (cache goal : Nat) (flip : Bool) : Bool :=
  TailPack.tailChain true state.words (admitted roster state flip) cache goal

def tailParallel (roster : List Model) (state : Prefix) (cache goal : Nat) (flip : Bool) : Bool :=
  TailPack.tailParallel true state.words (admitted roster state flip) cache goal

def tailTriangle (roster : List Model) (state : Prefix) (cache goal : Nat) (flip : Bool) : Bool :=
  TailPack.tailTriangle true state.words (admitted roster state flip) cache goal

def checkTail (roster : List Model) (state : Prefix) : Bool :=
  let cache := packed state
  [false,true].all fun flip =>
    let goal := if flip then 0xdf52 else 0x20ad
    tailChain roster state cache goal flip && tailParallel roster state cache goal flip &&
      tailTriangle roster state cache goal flip

def checkPrefix (roster : List Model) : Nat → Prefix → Bool
  | 0, state => if active state && supportTest state then checkTail roster state else true
  | fuel + 1, state =>
    if !active state || (6 ≤ state.words.length && !supportTest state) then true else
      (gateChoices state.words.length).all fun gate =>
        if prefixOrder state gate then checkPrefix roster fuel (grow state gate) else true

def checkSecond (roster : List Model) (first second : PortPair) : Bool :=
  let state := grow start first
  if prefixOrder state second then checkPrefix roster 2 (grow state second) else true

def checkFirst (roster : List Model) (first : PortPair) : Bool :=
  checkPrefix roster 3 (grow start first)

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

private def decodeRosterEntry (bits : Nat) : Model :=
  let positions := [(0,3),(6,4),(14,4),(22,4),(30,4),(38,5),(48,5)]
  ⟨positions.map (fun (offset, width) =>
      let mask := (1 <<< width) - 1
      ((bits >>> offset) &&& mask, (bits >>> (offset + width)) &&& mask)), bits.testBit 58⟩

def sortedRoster : List Model :=
  (([165379160672674136, 3208642560, 14109638656, 3200253952, 494751678464,
   3221176320, 19524518673, 553093879852015, 549755813888, 549755813888,
   7674032816128, 281018368, 2940207104, 268435456, 4026531840,
   9806282752, 3217031168, 549755813888, 455128121344, 3221225472,
   5368709120, 8589935616, 2304, 44023411456, 561296588592265,
   48960, 544096941194, 12582909, 8388592, 282070272,
   5086816960, 49152, 268386304, 49152, 212984,
   54297, 601071, 515125689280, 272753044292672, 272065776287744,
   819200, 3220357120, 868352, 2147401728, 49152,
   32768, 3220357120, 49152, 819200, 3221225472,
   12008526865, 496943982511, 20401095680, 17662118789184, 7317247777558784,
   524288, 12009472, 524288, 1591066294099, 4294901760,
   17448913069, 552543142522624, 4294967296, 1095216660480, 515396075520,
   34359738368, 7127498227712, 4294967296, 12792627200, 12582912,
   20971520, 33555456, 2304, 12582592, 159380544,
   4009754624, 268435456, 537676221696, 561566970624, 469161690257,
   8791833455, 269981795500032, 821412495360, 7975754268672, 819265011712,
   271875716956160, 821412495360, 246607219648, 547608330240, 515396075520,
   6666142643264, 819265011712, 236076110993, 7443244847, 79692800,
   549541903360, 507859766419, 12582909, 8388592, 7516370880,
   49152, 252926543314944, 134217728, 824486920192, 134217728,
   9929699868672, 8796093022208, 261374727081242, 547554439910, 2192985370,
   9068823967607, 19418069799, 778320248904, 819200, 3220357120,
   868352, 2147401728, 49152, 32768, 3220357120,
   49152, 819200, 786432, 3220439040, 11782030481,
   1081287064431, 49152, 212984, 34263389329, 12582720,
   88599607, 3186591827, 21941485, 17335569427136, 287103101830616248,
   16842496, 552197308772569, 1370372670402, 547608330240, 6286805861,
   117440512, 41943040, 1087418626265, 7638650663, 117440512,
   41943040, 507598041305, 7638650663, 7183352671232, 110609625,
   534611716293570, 4294901760, 19374668709, 1099494850560, 1350698992731,
   4294901760, 33466955693, 511859738707, 4294901760, 544551258981,
   10737418240, 7136096546880, 4294901760, 40935373760, 560494903368,
   812649515091].scanl (· + ·) 0).drop 1).map decodeRosterEntry

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

private def graftSlice (start count : Nat) : Bool :=
  ((sortedRoster.drop start).take count).all rejectGrafts

private theorem join_graft_slices {start count next : Nat} (left : graftSlice start count = true)
    (right : graftSlice (start + count) next = true) : graftSlice start (count + next) = true := by
  unfold graftSlice at left right ⊢
  rw [← List.take_append_drop count ((sortedRoster.drop start).take (count + next)),
    List.all_append, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _),
    List.drop_take, List.drop_drop, Nat.add_sub_cancel_left, left, right, Bool.true_and]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem reject_sorted_grafts : sortedRoster.all rejectGrafts = true := by
  have computed : graftSlice 0 166 = true := by
    refine @join_graft_slices 0 8 158 (by decide +kernel) ?_
    refine @join_graft_slices 8 8 150 (by decide +kernel) ?_
    refine @join_graft_slices 16 8 142 (by decide +kernel) ?_
    refine @join_graft_slices 24 8 134 (by decide +kernel) ?_
    refine @join_graft_slices 32 8 126 (by decide +kernel) ?_
    refine @join_graft_slices 40 8 118 (by decide +kernel) ?_
    refine @join_graft_slices 48 8 110 (by decide +kernel) ?_
    refine @join_graft_slices 56 8 102 (by decide +kernel) ?_
    refine @join_graft_slices 64 8 94 (by decide +kernel) ?_
    refine @join_graft_slices 72 8 86 (by decide +kernel) ?_
    refine @join_graft_slices 80 8 78 (by decide +kernel) ?_
    refine @join_graft_slices 88 8 70 (by decide +kernel) ?_
    refine @join_graft_slices 96 8 62 (by decide +kernel) ?_
    refine @join_graft_slices 104 8 54 (by decide +kernel) ?_
    refine @join_graft_slices 112 8 46 (by decide +kernel) ?_
    refine @join_graft_slices 120 8 38 (by decide +kernel) ?_
    refine @join_graft_slices 128 8 30 (by decide +kernel) ?_
    refine @join_graft_slices 136 8 22 (by decide +kernel) ?_
    refine @join_graft_slices 144 8 14 (by decide +kernel) ?_
    refine @join_graft_slices 152 8 6 (by decide +kernel) ?_
    decide +kernel
  unfold graftSlice at computed
  rwa [List.drop_zero, List.take_of_length_le (show sortedRoster.length ≤ 166 by decide)] at computed

theorem no_sorted_graft {p : Model} (listed : p ∈ sortedRoster) : ¬ Grafted p :=
  reject_grafts_sound (List.all_eq_true.mp reject_sorted_grafts p listed)

end L127597.Fixed597.CoreSeven

namespace L127597.OrderMove

open Fixed597.Lift

def swappedPhase (count phases cut : Nat) : Nat :=
  let untouched := (2 ^ count - 1) ^^^ ((1 <<< cut) ||| (1 <<< (cut + 1)))
  (phases &&& untouched) ||| ((phases.testBit cut).toNat <<< (cut + 1)) |||
    ((phases.testBit (cut + 1)).toNat <<< cut)

private theorem shift_bool (b : Bool) (idx i : Nat) :
    (b.toNat <<< idx).testBit i = (b && decide (idx = i)) := by
  cases b <;> simp [Bool.toNat, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem swapped_test (count phases cut i : Nat) (valid : i < count) :
    (swappedPhase count phases cut).testBit i = phases.testBit (transpose cut i) := by
  change ((phases &&& ((2 ^ count - 1) ^^^ ((true.toNat <<< cut) ||| (true.toNat <<< (cut + 1))))) |||
    ((phases.testBit cut).toNat <<< (cut + 1)) ||| ((phases.testBit (cut + 1)).toNat <<< cut)).testBit i = _
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, shift_bool,
    Nat.testBit_two_pow_sub_one, decide_eq_true valid, Bool.true_and]
  by_cases first : i = cut
  · subst i
    simp [transpose]
  by_cases second : i = cut + 1
  · subst i
    simp [transpose]
  · simp [transpose, first, second, Ne.symm first, Ne.symm second]

theorem swapped_range (count phases cut : Nat) (room : cut + 1 < count) :
    swappedPhase count phases cut < 2 ^ count := by
  apply Nat.lt_pow_two_of_testBit
  intro i after
  change ((phases &&& ((2 ^ count - 1) ^^^ ((true.toNat <<< cut) ||| (true.toNat <<< (cut + 1))))) |||
    ((phases.testBit cut).toNat <<< (cut + 1)) ||| ((phases.testBit (cut + 1)).toNat <<< cut)).testBit i = false
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, shift_bool, Nat.testBit_two_pow_sub_one]
  simp [show ¬ i < count by omega, show cut ≠ i by omega, show cut + 1 ≠ i by omega]

def mode (base phases wire : Nat) : Bool := decide (base ≤ wire) && phases.testBit (wire - base)

private theorem mode_here (base phases i : Nat) : mode base phases (base + i) = phases.testBit i := by
  simp [mode]

theorem mode_moved (base count phases cut wire : Nat) (room : cut + 1 < count) (valid : wire < base + count) :
    mode base (swappedPhase count phases cut) (transpose (base + cut) wire) = mode base phases wire := by
  by_cases raw : wire < base
  · rw [transpose_early (by omega : wire < base + cut)]
    simp [mode, show ¬ base ≤ wire by omega]
  · obtain ⟨i,rfl⟩ : ∃ i, wire = base + i := ⟨wire - base,by omega⟩
    rw [transpose_wire, mode_here, mode_here, swapped_test _ _ _ _ (transpose_bound room (by omega)), transpose_twice]

private theorem neg_moved {base count phases cut port : Nat} (here : Bool)
    (room : cut + 1 < count) (valid : port / 2 < base + count) :
    readNegative (mode base (swappedPhase count phases cut)) here (moveLiteral base cut port) =
      readNegative (mode base phases) here port := by
  simp only [readNegative, negative, move_sign, move_base, mode_moved base count phases cut _ room valid]

private theorem place_moved (cut a w : Nat) : transpose cut a = w ↔ a = transpose cut w := by
  constructor <;> intro h
  · rw [← h, transpose_twice]
  · rw [h, transpose_twice]

private theorem indexed_charge {base count : Nat} {nodes : List PortPair} (length : nodes.length = count)
    (phase out wire : Nat) :
    (charges base (mode base phase) nodes out).testBit wire = true ↔
      (out / 2 = wire ∧ readNegative (mode base phase) false out = true) ∨
      ∃ i < count, Owes base (mode base phase) wire (atNode nodes i,i) := by
  rw [charged]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨gate,i⟩, mem, owed⟩
    have atI := List.mem_zipIdx_iff_getElem?.mp mem
    have cap : i < count := length ▸ (List.getElem?_eq_some_iff.mp atI).1
    exact ⟨i,cap,by simpa [atNode,atI] using owed⟩
  · rintro ⟨i,cap,owed⟩
    exact ⟨(atNode nodes i,i),List.mem_zipIdx_iff_getElem?.mpr (at_exists (length ▸ cap)),owed⟩

private theorem moved_gate {base count cut : Nat} {nodes : List PortPair}
    (length : nodes.length = count) (order : ordered base nodes) (room : cut + 1 < count)
    (phase i wire : Nat) (valid : i < count) :
    Owes base (mode base (swappedPhase count phase cut)) wire (atNode (exchange base count nodes cut) i,i) ↔
      Owes base (mode base phase) (transpose (base + cut) wire) (atNode nodes (transpose cut i),transpose cut i) := by
  have pos := transpose_bound room valid
  have reads := ports order (by simpa [length] using pos)
  have left : (atNode nodes (transpose cut i)).1 / 2 < base + count := by omega
  have right : (atNode nodes (transpose cut i)).2 / 2 < base + count := by omega
  rw [exchange_at nodes cut i valid]
  unfold Owes movePair reorderPair
  simp only [mode_here, swapped_test _ _ _ _ valid]
  split <;> simp [move_base, place_moved, neg_moved _ room, left, right, or_comm]

private theorem moved_output {base count phases cut out wire : Nat} (room : cut + 1 < count)
    (valid : out / 2 < base + count) (fixed : transpose (base + cut) (out / 2) = out / 2) :
    (out / 2 = wire ∧ readNegative (mode base (swappedPhase count phases cut)) false out = true) ↔
      (out / 2 = transpose (base + cut) wire ∧ readNegative (mode base phases) false out = true) := by
  have sign := mode_moved base count phases cut (out/2) room valid
  rw [fixed] at sign
  rw [readNegative, readNegative, sign, ← place_moved, fixed]

theorem price_reindexed {base count cut : Nat} {nodes : List PortPair}
    (length : nodes.length = count) (order : ordered base nodes) (room : cut + 1 < count)
    (phase out wire : Nat) (valid : out / 2 < base + count) (fixed : transpose (base + cut) (out / 2) = out / 2) :
    (charges base (mode base (swappedPhase count phase cut)) (exchange base count nodes cut) out).testBit wire = true ↔
      (charges base (mode base phase) nodes out).testBit (transpose (base + cut) wire) = true := by
  rw [indexed_charge (exchange_length base count nodes cut), indexed_charge length]
  refine or_congr (moved_output room valid fixed) ⟨?_,?_⟩
  · rintro ⟨i,hi,owed⟩
    exact ⟨transpose cut i, transpose_bound room hi, (moved_gate length order room phase i wire hi).mp owed⟩
  · rintro ⟨i,hi,owed⟩
    have after := transpose_bound room hi
    refine ⟨transpose cut i,after,(moved_gate length order room phase (transpose cut i) wire after).mpr ?_⟩
    simpa only [transpose_twice] using owed

theorem price_count {first limit : Nat} {newer older : Nat → Bool} (room : first + 1 < limit)
    (tracks : ∀ i, newer i = true ↔ older (transpose first i) = true) :
    ((List.range limit).filter newer).length = ((List.range limit).filter older).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter newer),
    ← List.toFinset_card_of_nodup (List.nodup_range.filter older)]
  apply Finset.card_nbij' (transpose first) (transpose first)
  · intro i member
    have old : i < limit ∧ newer i = true := by simpa using (List.mem_toFinset.mp member)
    apply List.mem_toFinset.mpr
    simp only [List.mem_filter, List.mem_range]
    exact ⟨transpose_bound room old.1,(tracks i).mp old.2⟩
  · intro i member
    have old : i < limit ∧ older i = true := by simpa using (List.mem_toFinset.mp member)
    apply List.mem_toFinset.mpr
    simp only [List.mem_filter, List.mem_range]
    exact ⟨transpose_bound room old.1,(tracks _).mpr (by simpa only [transpose_twice] using old.2)⟩
  · intro i _; exact transpose_twice _ _
  · intro i _; exact transpose_twice _ _

end L127597.OrderMove

namespace L127597.Fixed597.CoreSeven

open Lift

def swappedPhase (phases cut : Nat) : Nat := L127597.OrderMove.swappedPhase 7 phases cut

theorem swapped_range (phases cut : Nat) (front : cut < 5) : swappedPhase phases cut < 128 :=
  L127597.OrderMove.swapped_range 7 phases cut (by omega)

theorem exchanged_cost {p : Model} (ok : Valid p) (phase cut : Nat) (before : cut < 5) :
    cost4 (exchange p cut) (swappedPhase phase cut) = cost4 p phase := by
  have out : (20 + p.flip.toNat) / 2 = 10 := by cases p.flip <;> simp [Bool.toNat]
  have fixed : L127597.OrderMove.transpose (4 + cut) ((20 + p.flip.toNat) / 2) = (20 + p.flip.toNat) / 2 := by
    rw [out]
    exact L127597.OrderMove.transpose_fixed (by omega) (by omega)
  simp only [cost4, exchange_length, ok.length]
  apply L127597.OrderMove.price_count (first := 4 + cut) (by omega)
  intro wire
  exact L127597.OrderMove.price_reindexed (base := 4) ok.length ok.ordered (by omega)
    phase (20 + p.flip.toNat) wire (by omega) fixed

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

theorem exclude_via_order (bad : Model → Prop)
    (stable : ∀ {p : Model} {cut : Nat}, Valid p → cut < 5 → Independent p cut →
      bad p → bad (exchange p cut))
    (checked : ∀ {p : Model} {phase : Nat}, Valid p → WeakOrdered p →
      phase < 128 → cost4 p phase ≤ 2 → bad p → False)
    {p : Model} {phase : Nat} (ok : Valid p) (cap : phase < 128)
    (cost : cost4 p phase ≤ 2) (witness : bad p) : False := by
  have go : ∀ n (p : Model) (phase : Nat), frontWeight p = n → Valid p →
      phase < 128 → cost4 p phase ≤ 2 → bad p → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n prior =>
      intro p phase weight ok cap cost witness
      by_cases sorted : WeakOrdered p
      · exact checked ok sorted cap cost witness
      · have descends : ∃ cut < 5, key (nodeAt p (cut + 1)) < key (nodeAt p cut) := by
          simpa [WeakOrdered, not_forall, Nat.not_le] using sorted
        obtain ⟨cut, before, drops⟩ := descends
        have independent := independent_of_decrease ok before drops
        have valid := exchange_valid ok before independent
        have lower := exchange_decreases ok before drops
        rw [weight] at lower
        have nextCost : cost4 (exchange p cut) (swappedPhase phase cut) ≤ 2 := by
          simpa only [exchanged_cost ok phase cut before] using cost
        exact prior _ lower (exchange p cut) (swappedPhase phase cut) rfl valid
          (swapped_range phase cut before) nextCost (stable ok before independent witness)
  exact go _ p phase rfl ok cap cost witness

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597

open L126597.AigCare

def bits (wire : Nat) : Nat := 1 <<< wire

def maskGate (x y : Nat) : Nat :=
  bits (x &&& y) ||| bits (x ||| y) ||| bits (x &&& (127 ^^^ y)) ||| bits ((127 ^^^ x) &&& y)

def binaryMask : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl (fun acc y ↦ acc ||| maskGate x y) (binaryMask xs)

def wireMask (xs : List Nat) : Nat := xs.foldl (fun acc x ↦ acc ||| bits x) 0

def mayComplete (xs : List Nat) (known computed : Nat) : Bool :=
  let first := known ||| computed
  first.testBit 91 || xs.any fun x ↦ (partnerMasks[x]?.getD 0 &&& first) != 0
where
  partnerMasks : Array Nat := #[
    0x80000000000000000000000, 0xc0000000000000000000000, 0xa0000000000000000000000, 0xf0000000000000000000000,
    0x880000000000000000000000, 0, 0, 0,
    0x80800000000000000000000, 0xc0c00000000000000000000, 0xa0a00000000000000000000, 0xf0f00000000000000000000,
    0, 0, 0, 0,
    0x80008000000000000000000, 0xc000c000000000000000000, 0xa000a000000000000000000, 0xf000f000000000000000000,
    0, 0, 0, 0,
    0x80808080000000000000000, 0xc0c0c0c0000000000000000, 0xa0a0a0a0000000000000000, 0xf0f0f0f0000000000000000,
    0, 0, 0, 0,
    0x8000000080000000000000000000000, 0, 0, 0,
    0x88000000880000000000000000000000, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0x80000000000000008000000, 0xc000000000000000c000000, 0xa000000000000000a000000, 0xf000000000000000f000000,
    0, 0, 0, 0,
    0x80800000000000008080000, 0xc0c0000000000000c0c0000, 0xa0a0000000000000a0a0000, 0xf0f0000000000000f0f0000,
    0, 0, 0, 0,
    0x80008000000000008000800, 0xc000c00000000000c000c00, 0xa000a00000000000a000a00, 0xf000f00000000000f000f00,
    0, 0, 0, 0,
    0x80808080000000008080808, 0xc0c0c0c000000000c0c0c0c, 0xa0a0a0a000000000a0a0a0a, 0x880000008f0f0f0f000000110f0f0f1f,
    0, 0, 0, 0x8000000080000000000001000000010,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0x880000000000001100000000,
    0, 0, 0, 0x80000000000001000000000
  ]

def prefixNext (xs : List Nat) : List Nat :=
  let allowed := binaryMask xs
  0 :: ((List.range 128).filter fun x ↦ x != 0 && allowed.testBit x && !(xs.contains x))

def augment (w : Nat) (xs : List Nat) : List Nat := if w = 0 then xs else w :: xs

def rejectLater (xs : List Nat) (computed known : Nat) : Bool :=
  (prefixNext xs).all fun w ↦
    if w = 0 then !(mayComplete xs known computed) else
      let added := xs.foldl (fun acc v ↦ acc ||| maskGate w v) computed
      !(mayComplete (w :: xs) (known ||| bits w) added)

def rejectPrefix : Nat → List Nat → Bool
  | 0, wires => rejectLater wires (binaryMask wires) (wireMask wires)
  | k + 1, wires => (prefixNext wires).all fun w ↦ rejectPrefix k (augment w wires)

end L127597.Fixed597

namespace L126597.AigCare

theorem bounded_op {x y z : Nat} (hx : x < 128) (hy : y < 128) (hz : z ∈ gateOps x y) :
    z < 128 := by
  have cx : (127 ^^^ x) < 128 := Nat.xor_lt_two_pow (n := 7) (by decide) hx
  have cy : (127 ^^^ y) < 128 := Nat.xor_lt_two_pow (n := 7) (by decide) hy
  simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact Nat.and_lt_two_pow x (n := 7) hy
  · exact Nat.or_lt_two_pow (n := 7) hx hy
  · exact Nat.and_lt_two_pow x (n := 7) cy
  · exact Nat.and_lt_two_pow (127 ^^^ x) (n := 7) hy

theorem permute_gateOp {x y z : Nat} (h : z ∈ gateOps x y) : z ∈ gateOps y x := by
  simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl (Nat.and_comm ..)
  · exact Or.inr (Or.inl (Nat.or_comm ..))
  · exact Or.inr (Or.inr (Or.inr (Nat.and_comm ..)))
  · exact Or.inr (Or.inr (Or.inl (Nat.and_comm ..)))

end L126597.AigCare

namespace L127597.Fixed597

open L126597.AigCare

def base : List Nat := [101, 70, 118, 120]

inductive Prefix : Nat → List Nat → Prop
  | zero : Prefix 0 base
  | step {k wires w} : Prefix k wires → w ∈ prefixNext wires → Prefix (k + 1) (augment w wires)

theorem bits_test {x z : Nat} : (bits x).testBit z = decide (x = z) := by
  simp [bits, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem gate_test {x y z : Nat} : (maskGate x y).testBit z = true ↔ z ∈ gateOps x y := by
  simp only [maskGate, gateOps, Nat.testBit_or, bits_test, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> intro h
  · rcases h with (((h | h) | h) | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · rcases h with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h.symm))
    · exact Or.inl (Or.inl (Or.inr h.symm))
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inr h.symm

theorem wire_test {xs : List Nat} {start z : Nat} :
    (xs.foldl (fun acc x ↦ acc ||| bits x) start).testBit z = true ↔
      start.testBit z = true ∨ z ∈ xs := by
  induction xs generalizing start with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, bits_test, decide_eq_true_eq,
      List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr h

theorem binary_fold_test {a : Nat} {xs : List Nat} {start z : Nat} :
    (xs.foldl (fun acc y ↦ acc ||| maskGate a y) start).testBit z = true ↔
      start.testBit z = true ∨ ∃ y ∈ xs, z ∈ gateOps a y := by
  induction xs generalizing start with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, gate_test, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inl rfl, h⟩
      · obtain ⟨y, hy, h⟩ := h
        exact Or.inr ⟨y, Or.inr hy, h⟩
    · rintro (h | ⟨y, h | h, hy⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (h ▸ hy))
      · exact Or.inr ⟨y, h, hy⟩

theorem binary_test {xs : List Nat} {a b z : Nat} (ha : a ∈ xs) (hb : b ∈ xs)
    (distinct : a ≠ b) (hop : z ∈ gateOps a b) : (binaryMask xs).testBit z = true := by
  induction xs with
  | nil => simp at ha
  | cons x l ih =>
    rw [binaryMask, binary_fold_test]
    rcases List.mem_cons.mp ha with rfl | h₁ <;> rcases List.mem_cons.mp hb with rfl | h₂
    · contradiction
    · exact Or.inr ⟨b, h₂, hop⟩
    · exact Or.inr ⟨a, h₁, permute_gateOp hop⟩
    · exact Or.inl (ih h₁ h₂)

private theorem zero_bounded (x : Fin 128) : ∀ z ∈ gateOps 0 x, z = 0 ∨ z = x := by
  revert x
  decide +kernel

private theorem same_bounded (x : Fin 128) : ∀ z ∈ gateOps x x, z = 0 ∨ z = x := by
  revert x
  decide +kernel

theorem prefix_has_bound {k wires} (h : Prefix k wires) : ∀ x ∈ wires, x < 128 := by
  induction h with
  | zero => simp [base]
  | @step k wires w shown hw ih =>
    intro x hx
    by_cases hw0 : w = 0
    · exact ih _ (by simpa [augment, hw0] using hx)
    rw [augment, ite_eq_right hw0, List.mem_cons] at hx
    rcases hx with rfl | h
    · exact List.mem_range.mp ((List.mem_filter.mp
        ((List.mem_cons.mp hw).resolve_left hw0)).1)
    · exact ih _ h

private theorem bounded_reachable {k wires} (reach : Reach base k wires) :
    ∀ x ∈ wires, x < 128 := by
  induction reach with
  | zero => simp [base]
  | @step k state x y z h hx hy hz ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hm
    · exact bounded_op (ih x hx) (ih y hy) hz
    · exact ih w hm

theorem prefix_normalization {k wires} (h : Reach base k wires) :
    ∃ state, Prefix k state ∧ ∀ w ∈ wires, w = 0 ∨ w ∈ state := by
  induction h with
  | zero => exact ⟨base, Prefix.zero, fun _ h ↦ Or.inr h⟩
  | @step k wires x y z h hx hy hz ih =>
    obtain ⟨state, hst, hr⟩ := ih
    by_cases fresh : z ≠ 0 ∧ z ∉ state
    · have xb := bounded_reachable h _ hx
      have yb := bounded_reachable h _ hy
      have hne : x ≠ y := by
        intro e
        subst y
        rcases same_bounded ⟨x, xb⟩ z hz with h0 | h1
        · exact fresh.1 h0
        · rcases hr x hx with h0 | ha
          · exact fresh.1 (h1.trans h0)
          · exact fresh.2 (h1 ▸ ha)
      have sx : x ∈ state := by
        rcases hr x hx with rfl | already
        · rcases zero_bounded ⟨y, yb⟩ z hz with h0 | e
          · exact (fresh.1 h0).elim
          · rcases hr y hy with h0 | already
            · exact (fresh.1 (e.trans h0)).elim
            · exact (fresh.2 (e ▸ already)).elim
        · exact already
      have sy : y ∈ state := by
        rcases hr y hy with rfl | already
        · rcases zero_bounded ⟨x, xb⟩ z (permute_gateOp hz) with h0 | e
          · exact (fresh.1 h0).elim
          · exact (fresh.2 (e ▸ sx)).elim
        · exact already
      have new : z ∈ prefixNext state := by
        apply List.mem_cons_of_mem
        apply List.mem_filter.mpr
        exact ⟨List.mem_range.mpr (bounded_op xb yb hz), by
          simp [fresh.1, fresh.2, binary_test sx sy hne hz]⟩
      have advanced := Prefix.step hst new
      rw [augment, ite_eq_right fresh.1] at advanced
      refine ⟨z :: state, advanced, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr List.mem_cons_self
      · exact (hr w hw).imp id (List.mem_cons_of_mem _)
    · have advanced := Prefix.step (w := 0) hst (by simp [prefixNext])
      refine ⟨state, by simpa [augment] using advanced, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · tauto
      · exact hr w hw

theorem prefix_pad {k wires} (h : Prefix k wires) (extra : Nat) : Prefix (k + extra) wires := by
  induction extra with
  | zero => exact h
  | succ j ih =>
    have advanced := Prefix.step (w := 0) ih (by simp [prefixNext])
    simpa [augment, Nat.add_assoc] using advanced

theorem checked_at_prefix {k wires} (checked : rejectPrefix 2 base = true)
    (h : Prefix k wires) (small : k ≤ 2) : rejectPrefix (2 - k) wires = true := by
  induction h with
  | zero => exact checked
  | @step k wires w shown hw ih =>
    have previous := ih (by omega)
    have eq : 2 - k = (2 - (k + 1)) + 1 := by omega
    rw [eq, rejectPrefix] at previous
    exact List.all_eq_true.mp previous w hw

theorem chosen_bit {wires : List Nat} {w : Nat} (hw : w ∈ prefixNext wires) (hn : w ≠ 0) :
    (binaryMask wires).testBit w = true := by
  have h := (List.mem_filter.mp ((List.mem_cons.mp hw).resolve_left hn)).2
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem two_reject
    (mate : ∀ x y : Fin 128,
      (mayComplete.partnerMasks[x.val]?.getD 0).testBit y.val = (gateOps x.val y.val).contains 91)
    {wires : List Nat} {known : Nat} {w v : Nat} (bounded : ∀ x ∈ wires, x < 128)
    (covered : ∀ x ∈ wires, known.testBit x = true)
    (rejected : mayComplete wires known (binaryMask wires) = false)
    (hw : w ∈ prefixNext wires) (hv : v ∈ prefixNext (augment w wires)) :
    91 ∉ augment v (augment w wires) := by
  intro hit
  have found (bit : (known ||| binaryMask wires).testBit 91 = true) : False := by
    simp [mayComplete, bit] at rejected
  have absent : 91 ∉ wires := fun h ↦ found (by simp [covered 91 h])
  have unavailable : (binaryMask wires).testBit 91 = false := by
    cases h : (binaryMask wires).testBit 91
    · rfl
    · exact (found (by simp [h])).elim
  have prev : 91 ∉ augment w wires := by
    by_cases n : w = 0
    · simpa [augment, n] using absent
    rw [augment, ite_eq_right n, List.mem_cons]
    rintro (equal | h)
    · subst w
      exact found (by simp [chosen_bit hw (by decide : 91 ≠ 0)])
    · exact absent h
  have vtarget : v = 91 := by
    by_cases n : v = 0
    · exact (prev (by simpa [augment, n] using hit)).elim
    rw [augment, ite_eq_right n, List.mem_cons] at hit
    exact (hit.resolve_right prev).symm
  subst v
  have final_bit := chosen_bit hv (by decide : 91 ≠ 0)
  by_cases n : w = 0
  · rw [augment, ite_eq_left n, unavailable] at final_bit
    exact Bool.false_ne_true final_bit
  rw [augment, ite_eq_right n, binaryMask, binary_fold_test] at final_bit
  obtain ⟨a, ha, hop⟩ := final_bit.resolve_left (by simp [unavailable])
  have wb : w < 128 := List.mem_range.mp ((List.mem_filter.mp
    ((List.mem_cons.mp hw).resolve_left n)).1)
  have partner := mate ⟨a, bounded a ha⟩ ⟨w, wb⟩
  rw [List.contains_iff_mem.mpr (permute_gateOp hop)] at partner
  have present : (known ||| binaryMask wires).testBit w = true := by simp [chosen_bit hw n]
  have nonzero : (mayComplete.partnerMasks[a]?.getD 0 &&& (known ||| binaryMask wires)) ≠ 0 := by
    intro hz
    have hb := Nat.testBit_and (mayComplete.partnerMasks[a]?.getD 0) (known ||| binaryMask wires) w
    rw [hz] at hb
    simp [partner, present] at hb
  have hitPair : (wires.any fun x ↦ (mayComplete.partnerMasks[x]?.getD 0 &&&
      (known ||| binaryMask wires)) != 0) = true :=
    List.any_eq_true.mpr ⟨a, ha, by simp [nonzero]⟩
  simp [mayComplete, hitPair] at rejected

theorem at_three (checked : rejectPrefix 2 base = true) {state w}
    (firstTwo : Prefix 2 state) (step : w ∈ prefixNext state) :
    ∃ known, (∀ a ∈ augment w state, known.testBit a = true) ∧
      mayComplete (augment w state) known (binaryMask (augment w state)) = false := by
  have audited : rejectLater state (binaryMask state) (wireMask state) = true :=
    checked_at_prefix checked firstTwo (by decide)
  have claim := List.all_eq_true.mp audited w step
  by_cases zero : w = 0
  · refine ⟨wireMask state, ?_, ?_⟩
    · intro a ha
      rw [augment, ite_eq_left zero] at ha
      exact wire_test.mpr (Or.inr ha)
    · rw [augment, ite_eq_left zero]
      simpa [zero] using claim
  refine ⟨wireMask state ||| bits w, ?_, ?_⟩
  · intro a ha
    rw [augment, ite_eq_right zero, List.mem_cons] at ha
    rcases ha with rfl | old
    · simp [bits_test]
    · have bit : (wireMask state).testBit a = true := wire_test.mpr (Or.inr old)
      simp [bit]
  · rw [augment, ite_eq_right zero, binaryMask]
    simpa [zero] using claim

theorem take_prefix {k wires} (h : Prefix (k + 1) wires) :
    ∃ state w, Prefix k state ∧ w ∈ prefixNext state ∧ wires = augment w state := by
  cases h with
  | step h hw => exact ⟨_, _, h, hw, rfl⟩

theorem exclude_if_verified
    (checked : rejectPrefix 2 base = true)
    (mate : ∀ x y : Fin 128,
      (mayComplete.partnerMasks[x.val]?.getD 0).testBit y.val = (gateOps x.val y.val).contains 91)
    {k wires} (size : k ≤ 5) (build : Reach base k wires) : 91 ∉ wires := by
  intro h
  obtain ⟨last, lastBuild, transfer⟩ := prefix_normalization build
  have padded := prefix_pad lastBuild (5 - k)
  rw [show k + (5 - k) = 5 by omega] at padded
  have hmem := (transfer 91 h).resolve_left (by decide)
  obtain ⟨s4, v, p4, hv, rfl⟩ := take_prefix padded
  obtain ⟨s3, w, p3, hw, rfl⟩ := take_prefix p4
  obtain ⟨s2, u, p2, hu, rfl⟩ := take_prefix p3
  obtain ⟨known, covered, rejected⟩ := at_three checked p2 hu
  exact two_reject mate (prefix_has_bound (Prefix.step p2 hu)) covered rejected hw hv hmem

end L127597.Fixed597

namespace L127597.Fixed597

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem first_choices : prefixNext base = [0, 1, 2, 5, 6, 8, 18, 24, 33, 48, 56, 64, 68, 96, 100, 103, 112, 119, 125, 126] := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checked : rejectPrefix 2 base = true := by
  change (prefixNext base).all (fun w => rejectPrefix 1 (augment w base)) = true
  rw [first_choices]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mates_checked : ∀ x y : Fin 128,
    (mayComplete.partnerMasks[x.val]?.getD 0).testBit y.val =
      (L126597.AigCare.gateOps x.val y.val).contains 91 := by
  decide +kernel

theorem excluded {k state} (bound : k ≤ 5)
    (reach : L126597.AigCare.Reach [101, 70, 118, 120] k state) : 91 ∉ state :=
  exclude_if_verified checked mates_checked bound reach

end L127597.Fixed597

namespace L127597.Fixed597.CoreSix

open Lift L126597.CircuitMasks

def careRow (r : Fin 8) : Nat := ([0,1,6,7,8,12,13,15] : List Nat).getD r.val 0

private theorem care_rows_small : ∀ r, careRow r < 16 := by decide +kernel

def projectRow (r : Fin 8) : Fin 16 := ⟨careRow r, care_rows_small r⟩

private theorem selected_care_bit (w : Nat) (i : Fin 7) :
    (((w >>> 1) &&& 1) ||| ((w >>> 5) &&& 14) ||| ((w >>> 8) &&& 48) ||| ((w >>> 9) &&& 64)).testBit i.val =
      w.testBit (careRow i.succ) := by
  fin_cases i <;>
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight] <;>
    norm_num [careRow, Nat.testBit_eq_decide_div_mod_eq]

private theorem care_word_bit (w : Nat) (i : Fin 7) :
    (careWord w).testBit i.val = (w.testBit (careRow i.succ) ^^ w.testBit 0) := by
  have lower := selected_care_bit w i
  have one : (127 : Nat).testBit i.val = true :=
    (Nat.testBit_two_pow_sub_one 7 _).trans (decide_eq_true i.isLt)
  cases h : w.testBit 0
  · simp only [careWord, h, Bool.false_eq_true, ite_false, lower, Bool.xor_false]
  · simp only [careWord, h, ite_true, Nat.testBit_xor, lower, one]

private theorem care_ratio {a b : Nat} (aliases : careWord a = careWord b) (row : Fin 8) :
    a.testBit (careRow row) = (b.testBit (careRow row) ^^ (a.testBit 0 ^^ b.testBit 0)) := by
  refine Fin.cases ?_ (fun i => ?_) row
  · change a.testBit 0 = (b.testBit 0 ^^ (a.testBit 0 ^^ b.testBit 0))
    cases a.testBit 0 <;> cases b.testBit 0 <;> rfl
  · have eq := congrArg (fun z : Nat => z.testBit i.val) aliases
    simp only [care_word_bit] at eq
    cases ha : a.testBit 0 <;> cases hb : b.testBit 0 <;>
      cases hx : a.testBit (careRow i.succ) <;> cases hy : b.testBit (careRow i.succ) <;> simp_all

private theorem care_mask_flip (f : Fin 8 → Bool) (bit : Bool) :
    mask (fun r => f r ^^ bit) = mask f := by
  cases bit
  · simp
  · simp only [Bool.xor_true]
    exact congrArg BitVec.toNat (L126597.CircuitMasks.complement f)

private theorem care_literal (nodes : List PortPair) (port : Nat) (r : Fin 8) :
    (wordRead (leftWords nodes) port).testBit (careRow r) =
      readBit (observedSignals nodes r) port := by
  have read := read_bits (leftWords nodes) port (projectRow r)
  have bits := fold_word_bits nodes rawWords (projectRow r)
  rw [raw_input_bits] at bits
  change (leftWords nodes).map (fun w => w.testBit (careRow r)) = observedSignals nodes r at bits
  simpa [projectRow, bits] using read

private theorem care_value (nodes : List PortPair) (wire : Nat) (r : Fin 8) :
    ((leftWords nodes).getD wire 0).testBit (careRow r) =
      (observedSignals nodes r).getD wire false :=
  left_bit nodes (projectRow r) wire

private theorem care_gate (nodes : List PortPair) (gate : PortPair) (r : Fin 8) :
    ((wordRead (leftWords nodes) gate.1 &&& wordRead (leftWords nodes) gate.2).testBit (careRow r)) =
      (readBit (observedSignals nodes r) gate.1 && readBit (observedSignals nodes r) gate.2) := by
  rw [Nat.testBit_and, care_literal, care_literal]

theorem care_collision (front : List PortPair) (gate : PortPair) :
    let word := wordRead (leftWords front) gate.1 &&& wordRead (leftWords front) gate.2
    (careWord word = 0 ∨ ∃ previous ∈ leftWords front, careWord word = careWord previous) →
      gateMask front gate = 0 ∨ ∃ i, gateMask front gate = knownMask front i := by
  let word := wordRead (leftWords front) gate.1 &&& wordRead (leftWords front) gate.2
  change (careWord word = 0 ∨ ∃ previous ∈ leftWords front, careWord word = careWord previous) → _
  intro collisionCases
  rcases collisionCases with constantValue | ⟨previous,member,collision⟩
  · left
    have normalized : careWord word = careWord 0 := constantValue
    have eq (r : Fin 8) :
        (readBit (observedSignals front r) gate.1 && readBit (observedSignals front r) gate.2) = word.testBit 0 := by
      rw [← care_gate]
      simpa [word] using care_ratio normalized r
    unfold gateMask
    rw [show (fun r => readBit (observedSignals front r) gate.1 && readBit (observedSignals front r) gate.2) =
      (fun _ => word.testBit 0) from funext eq]
    exact congrArg BitVec.toNat (L126597.CircuitMasks.constant _)
  · obtain ⟨wire, inside, atWire⟩ := List.getElem_of_mem member
    refine Or.inr ⟨wire,?_⟩
    have old : (leftWords front).getD wire 0 = previous := by rw [List.getD_eq_getElem _ _ inside, atWire]
    have eq (r : Fin 8) :
        (readBit (observedSignals front r) gate.1 && readBit (observedSignals front r) gate.2) =
          ((observedSignals front r).getD wire false ^^ (word.testBit 0 ^^ previous.testBit 0)) := by
      rw [← care_gate, ← care_value, old]
      exact care_ratio collision r
    unfold gateMask knownMask
    rw [show (fun r => readBit (observedSignals front r) gate.1 && readBit (observedSignals front r) gate.2) =
      (fun r => (observedSignals front r).getD wire false ^^ (word.testBit 0 ^^ previous.testBit 0)) from funext eq]
    exact care_mask_flip _ _

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.CoreSeven.CareTrace

open Lift

theorem trace_seen (nodes : List PortPair) (w : Nat) :
    (trace nodes).seen.testBit w = true ↔ w ∈ (trace nodes).words.map signature := by
  induction nodes using List.reverseRecOn with
  | nil =>
    change CoreSix.rawCare.testBit w = true ↔ w ∈ CoreSeven.rawWords.map signature
    rw [show CoreSeven.rawWords.map signature = [101,70,118,120] from by decide +kernel]
    simp only [CoreSix.rawCare, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    omega
  | append_singleton front gate ih =>
    rw [trace_snoc]
    let word := wordRead (trace front).words gate.1 &&& wordRead (trace front).words gate.2
    change ((trace front).seen ||| (1 <<< signature word)).testBit w = true ↔
      w ∈ ((trace front).words ++ [word]).map signature
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
    exact or_congr Iff.rfl eq_comm

private def recurring (nodes : List PortPair) (gate : PortPair) : Bool :=
  let s := trace nodes
  blocked s.seen (wordRead s.words gate.1 &&& wordRead s.words gate.2)

theorem repeat_floor {p : Model}
    (correct : ∀ x : Fin 4 → Bool, eval p (List.ofFn x) = target20ad x) :
    repeats p.nodes + 6 ≤ p.nodes.length := by
  refine core_repeat_bound excluded recurring repeats rfl ?_ ?_ correct
  · intro front gate
    unfold repeats recurring
    rw [trace_snoc]
    rfl
  · intro front gate confirmed
    unfold recurring blocked at confirmed
    apply CoreSix.care_collision
    have source : (trace front).words = CoreSix.leftWords front := trace_words front
    simp only [Bool.or_eq_true] at confirmed
    rcases confirmed with zero | present
    · exact Or.inl (by simpa [source] using zero)
    · obtain ⟨w,mem,eq⟩ := List.mem_map.mp ((trace_seen front _).mp present)
      exact Or.inr ⟨w, by simpa [source] using mem, by simpa [source] using eq.symm⟩

theorem repeat_bound {p : Model} (ok : CoreSeven.Valid p) : repeats p.nodes ≤ 1 := by
  have enough := repeat_floor ok.computes
  rw [ok.length] at enough
  omega

end L127597.Fixed597.CoreSeven.CareTrace

namespace L127597.Fixed597.TailPack

open Lift

variable {large : Bool} {words : List Nat} {accepts : PortPair → PortPair → PortPair → Bool}

private theorem bool_options (value : Bool) : value ∈ [false,true] := by cases value <;> decide

theorem chain_match {flip nP nQ : Bool} {p : PortPair} {x y : Nat}
    (terms : bounded words) (fit : p ∈ gateChoices (width large)) (xBefore : x/2 < width large) (yBefore : y/2 < width large)
    (result : supply words x &&& flipWord nQ (supply words y &&& flipWord nP (meet words p)) = goalWord flip)
    (checked : tailChain large words accepts (packed large words) (goalWord flip) = true) :
    accepts p (y,2 * width large + nP.toNat) (x,2 * width large + 2 + nQ.toNat) = true := by
  let xv := supply words x
  let yv := supply words y
  let goal := goalWord flip
  let need := if nQ then xv ^^^ goal else goal
  let mask := xv &&& yv
  have maskSmall : mask < 2 ^ 16 := Nat.and_lt_two_pow _ (supply_small terms y)
  have qValue : (yv &&& flipWord nP (meet words p)) &&& xv = need :=
    match_unflip nQ (supply_small terms x) result
  have pValue : mask &&& flipWord nP (meet words p) = need := by
    rw [← qValue]
    change (xv &&& yv) &&& flipWord nP (meet words p) = _
    rw [Nat.and_comm _ xv, Nat.and_assoc]
  have first := belongs_ready xBefore (covering_left result)
  have yCover : yv &&& need = need := by
    apply covering_left (b := flipWord nP (meet words p) &&& xv)
    exact (Nat.and_assoc ..).symm.trans qValue
  have second := belongs_ready yBefore yCover
  have branch := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked x first) nQ (bool_options nQ)) y second
  have raw := match_unflip nP maskSmall pValue
  change (forMatches large (packed large words) mask need (fun a => accepts a (y,2 * width large) (x,2 * width large + 2+nQ.toNat)) &&
    forMatches large (packed large words) mask (mask ^^^ need) (fun a => accepts a (y,2 * width large + 1) (x,2 * width large + 2+nQ.toNat))) = true
    at branch
  have checks := Bool.and_eq_true_iff.mp branch
  cases nP
  · exact matched_pair (pair := p) (check := fun a => accepts a (y,2 * width large) (x,2 * width large + 2+nQ.toNat))
      terms fit maskSmall raw checks.1
  · exact matched_pair (pair := p) (check := fun a => accepts a (y,2 * width large + 1) (x,2 * width large + 2+nQ.toNat))
      terms fit maskSmall raw checks.2

theorem parallel_match {flip nP nQ : Bool} {p q : PortPair}
    (terms : bounded words) (first : p ∈ gateChoices (width large)) (second : q ∈ gateChoices (width large))
    (result : flipWord nP (meet words p) &&& flipWord nQ (meet words q) = goalWord flip)
    (checked : tailParallel large words accepts (packed large words) (goalWord flip) = true) :
    accepts p q (2 * width large + nP.toNat,2 * width large + 2 + nQ.toNat) = true := by
  let xv := flipWord nQ (meet words q)
  let goal := goalWord flip
  have qMask : meet words q &&& goal = if nQ then 0 else goal := by
    have both : goal &&& xv = goal := (Nat.and_comm ..).trans (covering_right result)
    have h := match_unflip nQ (goal_small flip) both
    cases nQ <;> simpa [goal] using h
  have branch := List.all_eq_true.mp checked nQ (bool_options nQ)
  let root : Nat := 2 * width large + 2+nQ.toNat
  have here := matched_pair terms second (goal_small flip) qMask branch
  change (forMatches large (packed large words) xv goal (fun a => accepts a q (2 * width large,root)) &&
    forMatches large (packed large words) xv (xv ^^^ goal) (fun a => accepts a q (2 * width large + 1,root))) = true at here
  have checks := Bool.and_eq_true_iff.mp here
  have small := flip_small (meet_small terms q) nQ
  have raw := match_unflip nP small ((Nat.and_comm ..).trans result)
  cases nP
  · exact matched_pair (pair := p) (check := fun a => accepts a q (2 * width large,root))
      terms first small raw checks.1
  · exact matched_pair (pair := p) (check := fun a => accepts a q (2 * width large + 1,root))
      terms first small raw checks.2

private theorem triangle_value (p y : Nat) (left middle right : Bool) (bounded : p < 2^16) :
    flipWord left p &&& flipWord right (flipWord middle p &&& y) =
      (if left = middle then flipWord left p &&& flipWord right y else if right then flipWord left p else 0) := by
  apply Nat.eq_of_testBit_eq
  intro bit
  have ones : (0xffff : Nat).testBit bit = decide (bit < 16) := Nat.testBit_two_pow_sub_one 16 bit
  by_cases low : bit < 16
  · cases left <;> cases middle <;> cases right <;>
      cases hp : p.testBit bit <;> cases hy : y.testBit bit <;>
      simp [flipWord,widthMask,Nat.testBit_and,Nat.testBit_xor,ones,low,hp,hy]
  · have clear : p.testBit bit = false := Nat.testBit_lt_two_pow
      (bounded.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt low)))
    cases left <;> cases middle <;> cases right <;>
      simp [flipWord,widthMask,Nat.testBit_and,Nat.testBit_xor,ones,low,clear]

private theorem opposite_base (port : Nat) : oppositePort port / 2 = port / 2 := by
  simp [oppositePort,Nat.xor_div_two]

private theorem supply_opposite (words : List Nat) (port : Nat) :
    supply words (oppositePort port) = supply words port ^^^ widthMask := by
  unfold supply wordRead
  rw [opposite_base]
  unfold oppositePort widthMask
  have parity : (port ^^^ 1) % 2 = 1 ↔ port % 2 ≠ 1 := by
    rw [Nat.xor_mod_two_eq_one]
    simp
  simp only [beq_iff_eq,parity]
  by_cases odd : port % 2 = 1 <;> simp [odd]

theorem triangle_match {flip nL nP nQ : Bool} {p : PortPair} {y : Nat}
    (terms : bounded words) (first : p ∈ gateChoices (width large)) (before : y/2 < width large)
    (result : flipWord nL (meet words p) &&&
      flipWord nQ (flipWord nP (meet words p) &&& supply words y) = goalWord flip)
    (checked : tailTriangle large words accepts (packed large words) (goalWord flip) = true) :
    accepts p (y,2 * width large+nP.toNat) (2 * width large + nL.toNat,2 * width large + 2 + nQ.toNat) = true := by
  have branch := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked nL (bool_options nL))
  rw [triangle_value _ _ _ _ _ (meet_small terms p)] at result
  by_cases same : nL = nP
  · subst nP
    let port := if nQ then oppositePort y else y
    have within : port / 2 < width large := by cases nQ <;> simp [port,opposite_base,before]
    have supplyPort : supply words port = flipWord nQ (supply words y) := by
      cases nQ <;> simp [port,flipWord,supply_opposite]
    have hit : flipWord nL (meet words p) &&& supply words port = goalWord flip := by
      rw [supplyPort]
      simpa using result
    have wasReady := belongs_ready within (covering_right hit)
    have row := List.all_eq_true.mp branch.1 port wasReady
    have mask := match_unflip nL (supply_small terms port) ((Nat.and_comm ..).trans hit)
    have selected := Bool.and_eq_true_iff.mp (matched_pair terms first (supply_small terms port) mask row)
    cases nQ
    · simpa [port] using selected.1
    · simpa [port,oppositePort,Nat.xor_assoc] using selected.2
  · have other : nP = !nL := by cases nP <;> cases nL <;> simp_all
    cases nQ
    · have nonzero : goalWord flip ≠ 0 := by cases flip <;> decide
      exact (nonzero (by simpa [same] using result.symm)).elim
    · have out : flipWord nL (meet words p) = goalWord flip := by simpa [same] using result
      have width : widthMask < 2 ^ 16 := by decide
      have cap : flipWord nL (meet words p) < 2 ^ 16 := flip_small (meet_small terms p) nL
      have whole : widthMask &&& flipWord nL (meet words p) = goalWord flip := by
        rw [Nat.and_comm, show widthMask = 2^16-1 from rfl, Nat.and_two_pow_sub_one_of_lt_two_pow cap, out]
      have mask := match_unflip nL width whole
      have exactMask : meet words p &&& widthMask = (if nL then goalWord flip ^^^ widthMask else goalWord flip) := by
        cases nL <;> simpa [Nat.xor_comm] using mask
      have found := matched_pair terms first width exactMask branch.2
      simpa only [other,Bool.toNat_true] using List.all_eq_true.mp found y (List.mem_range.mpr (by omega))

end L127597.Fixed597.TailPack

namespace L127597.Fixed597.TailPack

open Lift

private theorem before_end {nodes front : List PortPair} {a b c : PortPair} {wire : Nat}
    (shape : nodes = front ++ [a,b,c]) (order : ordered 4 nodes) (usedAll : live 4 nodes)
    (fresh : 4 + front.length ≤ wire) (before : wire < 4 + front.length + 2) :
    wire ∈ [a.1/2,a.2/2,b.1/2,b.2/2,c.1/2,c.2/2] := by
  have inside : wire + 1 < 4 + nodes.length := by simp [shape]; omega
  have found := used_iff.mp (usedAll wire inside)
  rw [shape, reads_append, List.mem_append] at found
  exact (by simpa [prerequisiteWires] using found.resolve_left (fun usedBefore => by
    have prior := prior_last_unused shape order (used_iff.mpr usedBefore)
    omega))

private theorem read_old {words : List Nat} {word port : Nat} (prior : port / 2 < words.length) :
    wordRead (words ++ [word]) port = wordRead words port := by
  unfold wordRead
  rw [List.getD_append _ _ _ _ prior]

private theorem read_new {words : List Nat} {word port : Nat} (next : port / 2 = words.length) :
    wordRead (words ++ [word]) port = flipWord (sign port) word := by
  unfold wordRead flipWord sign
  rw [List.getD_append_right _ _ _ _ (by omega), next, Nat.sub_self, List.getD_cons_zero]
  split <;> simp_all [widthMask]

private theorem signed_at {port base : Nat} (same : port / 2 = base) :
    port = 2 * base + (sign port).toNat := by
  calc
    port = 2 * (port / 2) + (sign port).toNat := signed_port port
    _ = 2 * base + (sign port).toNat := by rw [same]

theorem terminal_accepts {large flip : Bool} {words : List Nat} {accepts : PortPair → PortPair → PortPair → Bool}
    {nodes front : List PortPair} {a b c : PortPair}
    (shape : nodes = front ++ [a,b,c]) (frontSize : 4 + front.length = width large)
    (order : ordered 4 nodes) (usedAll : live 4 nodes) (size : words.length = width large)
    (terms : bounded words)
    (value : ([a,b,c].foldl wordStep words).getLastD 0 = goalWord flip)
    (chain : tailChain large words accepts (packed large words) (goalWord flip) = true)
    (parallel : tailParallel large words accepts (packed large words) (goalWord flip) = true)
    (triangle : tailTriangle large words accepts (packed large words) (goalWord flip) = true) :
    accepts a b c = true := by
  have aAt : nodes[front.length]? = some a := by simp [shape]
  have bAt : nodes[front.length + 1]? = some b := by
    rw [shape, List.getElem?_append_right (by omega)]
    simp
  have cAt : nodes[front.length + 2]? = some c := by
    rw [shape, List.getElem?_append_right (by omega)]
    simp
  obtain ⟨aLeft,aRight⟩ := order _ a.1 a.2 (by simpa using aAt)
  obtain ⟨bLeft,bRight⟩ := order _ b.1 b.2 (by simpa using bAt)
  obtain ⟨cLeft,cRight⟩ := order _ c.1 c.2 (by simpa using cAt)
  have last : c.2 / 2 = width large + 1 := by
    have found := before_end shape order usedAll (wire := width large + 1) (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with h | h | h | h | h | h <;> omega
  have connect : b.2 / 2 = width large ∨ c.1 / 2 = width large := by
    have found := before_end shape order usedAll (wire := width large) (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with h | h | h | h | h | h <;> omega
  have first := gate_choice_mem aLeft (by omega : a.2 / 2 < width large)
  let u := words ++ [meet words a]
  let q := wordRead u b.1 &&& wordRead u b.2
  let v := u ++ [q]
  have uSize : u.length = width large + 1 := by simp [u,size]
  have vSize : v.length = width large + 2 := by simp [v,uSize]
  have tape : [a,b,c].foldl wordStep words = v ++ [wordRead v c.1 &&& wordRead v c.2] := rfl
  rw [tape, List.getLastD_concat] at value
  have rootRight : wordRead v c.2 = flipWord (sign c.2) q := read_new (by omega)
  rw [rootRight] at value
  have endPort : c.2 = 2 * width large + 2 + (sign c.2).toNat := (signed_at last).trans (by omega)
  by_cases bOld : b.2 / 2 < width large
  · have still : c.1 / 2 = width large := connect.resolve_left (by omega)
    have bWord : q = meet words b := by
      unfold q u meet supply
      rw [read_old (by omega), read_old (by omega)]
    have rootLeft : wordRead v c.1 = flipWord (sign c.1) (meet words a) := by
      rw [show v = u ++ [q] from rfl, read_old (by omega)]
      exact read_new (by omega)
    rw [rootLeft,bWord] at value
    have out : c = (2 * width large + (sign c.1).toNat,2 * width large + 2 + (sign c.2).toNat) :=
      Prod.ext (signed_at still) endPort
    simpa only [← out] using parallel_match terms first (gate_choice_mem bLeft bOld) value parallel
  · have bNew : b.2 / 2 = width large := by omega
    have bBefore : b.1 / 2 < width large := by omega
    have bWord : q = supply words b.1 &&& flipWord (sign b.2) (meet words a) := by
      unfold q u supply
      rw [read_old (by omega), read_new (by omega)]
    rw [bWord] at value
    have mid : b = (b.1,2 * width large + (sign b.2).toNat) := Prod.ext rfl (signed_at bNew)
    by_cases small : c.1 / 2 < width large
    · have rootLeft : wordRead v c.1 = supply words c.1 := by
        rw [show v = u ++ [q] from rfl, read_old (by omega)]
        exact read_old (by omega)
      rw [rootLeft] at value
      have out : c = (c.1,2 * width large + 2 + (sign c.2).toNat) := Prod.ext rfl endPort
      simpa only [← mid, ← out] using chain_match terms first small bBefore value chain
    · have still : c.1 / 2 = width large := by omega
      have rootLeft : wordRead v c.1 = flipWord (sign c.1) (meet words a) := by
        rw [show v = u ++ [q] from rfl, read_old (by omega)]
        exact read_new (by omega)
      rw [rootLeft, Nat.and_comm (supply words b.1)] at value
      have out : c = (2 * width large + (sign c.1).toNat,2 * width large + 2 + (sign c.2).toNat) :=
        Prod.ext (signed_at still) endPort
      simpa only [← mid, ← out] using triangle_match terms first bBefore value triangle

end L127597.Fixed597.TailPack

namespace L127597.Fixed597.CoreSeven

private def laneOnesTen : Nat → Nat
  | 0 => 0
  | n + 1 => (laneOnesTen n <<< 10) + 1

private theorem repeatTen (length value : Nat) (small : value < 2 ^ 10) :
    laneOnesTen length * value = packTen (List.replicate length value) := by
  induction length with
  | zero => simp [laneOnesTen, packTen]
  | succ n ih =>
    rw [laneOnesTen, Nat.add_mul, Nat.one_mul, Nat.shiftLeft_eq, Nat.mul_right_comm, ih,
      ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt small]
    rfl

private theorem packTen_at (words : List Nat) (small : ∀ x ∈ words, x < 2 ^ 10)
    {i bit value : Nat} (atI : words[i]? = some value) (inside : bit < 10) :
    (packTen words).testBit (10 * i + bit) = value.testBit bit := by
  induction words generalizing i with
  | nil => simp at atI
  | cons x rest ih =>
    have xSmall := small x (by simp)
    cases i with
    | zero =>
      have eq : x = value := by simpa using atI
      subst value
      simp [packTen, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.not_le_of_lt inside]
    | succ i =>
      have before : 10 ≤ 10 * (i + 1) + bit := by omega
      have larger : x.testBit (10 * (i + 1) + bit) = false :=
        Nat.testBit_lt_two_pow (xSmall.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two before))
      simp only [packTen, Nat.testBit_or, Nat.testBit_shiftLeft, before, decide_true, Bool.true_and,
        larger, Bool.or_false]
      rw [show 10 * (i + 1) + bit - 10 = 10 * i + bit by omega]
      exact ih (fun y mem => small y (List.mem_cons_of_mem _ mem)) (by simpa using atI)

private theorem packTen_bound (words : List Nat) (small : ∀ x ∈ words, x < 2 ^ 10) :
    packTen words < 2 ^ (10 * words.length) := by
  induction words with
  | nil => decide
  | cons w rest ih =>
    have bound := ih (fun v inside => small v (List.mem_cons_of_mem _ inside))
    have here := small w (by simp)
    have next : 2 ^ (10 * rest.length) * 2 ^ 10 = 2 ^ (10 * (w :: rest).length) := by
      rw [← Nat.pow_add]
      congr 1
    change (packTen rest <<< 10) ||| w < 2 ^ (10 * (w :: rest).length)
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq, ← next]
      exact Nat.mul_lt_mul_of_pos_right bound (by decide)
    · exact here.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by simp))

def goodRow (i : Fin 6) : Nat := targetOnes.getD i.val 0
def badRow (i : Fin 10) : Nat := targetZeros.getD i.val 0

theorem good_row : ∀ i : Fin 6, goodRow i < 16 ∧ (0x20ad : Nat).testBit (goodRow i) = true := by
  decide +kernel

theorem bad_row : ∀ i : Fin 10, badRow i < 16 ∧ (0x20ad : Nat).testBit (badRow i) = false := by
  decide +kernel

private theorem zeros_bound (word : Nat) : zerosOf word < 2 ^ 10 := by
  unfold zerosOf
  repeat' apply Nat.or_lt_two_pow
  all_goals exact Nat.and_lt_two_pow _ (by decide)

private theorem zero_at (word : Nat) (slot : Fin 10) :
    (zerosOf word).testBit slot.val = word.testBit (badRow slot) := by
  have masks : ∀ j : Fin 10,
      (1 : Nat).testBit j.val = decide (j.val = 0) ∧
      (2 : Nat).testBit j.val = decide (j.val = 1) ∧
      (4 : Nat).testBit j.val = decide (j.val = 2) ∧
      (248 : Nat).testBit j.val = decide (3 ≤ j.val ∧ j.val ≤ 7) ∧
      (768 : Nat).testBit j.val = decide (8 ≤ j.val) := by decide +kernel
  obtain ⟨one, two, four, middle, high⟩ := masks slot
  simp only [zerosOf, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    one, two, four, middle, high]
  fin_cases slot <;> simp [badRow, targetZeros]

private theorem small_ones (word x : Nat)
    (found : x ∈ targetOnes.map (fun row => if word.testBit row then 1023 else 0)) :
    x < 2 ^ 10 := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp found
  split <;> decide

private theorem one_at (word : Nat) (i : Fin 6) (j : Fin 10) :
    (onesOf word).testBit (10 * i.val + j.val) = word.testBit (goodRow i) := by
  have found : (targetOnes.map (fun r => if word.testBit r then 1023 else 0))[i.val]? =
      some (if word.testBit (goodRow i) then 1023 else 0) := by fin_cases i <;> rfl
  rw [onesOf, packTen_at _ (small_ones word) found j.isLt]
  have ones : (1023 : Nat).testBit j.val = true := by
    rw [show (1023 : Nat) = 2 ^ 10 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true j.isLt
  cases h : word.testBit (goodRow i) <;> simp [h, ones]

private theorem repeated_zero (word : Nat) :
    zerosOf word * 1127000493261825 = packTen (List.replicate 6 (zerosOf word)) := by
  rw [Nat.mul_comm]
  exact repeatTen 6 _ (zeros_bound word)

private theorem repeated_at (word : Nat) (i : Fin 6) (j : Fin 10) :
    (zerosOf word * 1127000493261825).testBit (10 * i.val + j.val) =
      word.testBit (badRow j) := by
  rw [repeated_zero, packTen_at _ (by simpa using zeros_bound word)
    (show (List.replicate 6 (zerosOf word))[i.val]? = some (zerosOf word) by fin_cases i <;> rfl)
    j.isLt]
  exact zero_at word j

private theorem allPair_at {i : Nat} (bound : i < 60) : allPairs.testBit i = true := by
  rw [show allPairs = 2 ^ 60 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true bound

theorem directed_at (word : Nat) (s : Bool) (i : Fin 6) (j : Fin 10) :
    (directedMode word s).testBit (10 * i.val + j.val) =
      ((word.testBit (goodRow i) ^^ s) && !(word.testBit (badRow j) ^^ s)) := by
  have bit : 10 * i.val + j.val < 60 := by
    have iBound := i.isLt
    have jBound := j.isLt
    omega
  cases s <;> simp only [directedMode, edgeModes, Nat.testBit_and, Nat.testBit_xor, one_at,
    repeated_at, allPair_at bit] <;>
    cases word.testBit (goodRow i) <;> cases word.testBit (badRow j) <;> rfl

theorem difference_at (word : Nat) (i : Fin 6) (j : Fin 10) :
    (unionModes (edgeModes word)).testBit (10 * i.val + j.val) =
      (word.testBit (goodRow i) ^^ word.testBit (badRow j)) := by
  unfold unionModes
  change ((directedMode word false) ||| (directedMode word true)).testBit _ = _
  rw [Nat.testBit_or, directed_at, directed_at]
  cases word.testBit (goodRow i) <;> cases word.testBit (badRow j) <;> rfl

theorem directed_small (word : Nat) (s : Bool) : directedMode word s < 2 ^ 60 := by
  have ones : onesOf word < 2 ^ 60 := by
    have size := packTen_bound _ (small_ones word)
    simpa only [onesOf, List.length_map, show targetOnes.length = 6 from rfl] using size
  have zeros : zerosOf word * 1127000493261825 < 2 ^ 60 := by
    rw [repeated_zero]
    have size := packTen_bound (List.replicate 6 (zerosOf word)) (by simpa using zeros_bound word)
    simpa only [List.length_replicate] using size
  cases s <;> simp only [directedMode, edgeModes] <;>
    rw [Nat.and_comm] <;> exact Nat.and_lt_two_pow _ (by assumption)

theorem difference_small (word : Nat) : unionModes (edgeModes word) < 2 ^ 60 :=
  Nat.or_lt_two_pow (directed_small word false) (directed_small word true)

theorem or_fold_bit (values : List α) (f : α → Nat) (start bit : Nat) :
    (values.foldl (fun acc v => acc ||| f v) start).testBit bit =
      (start.testBit bit || values.any (fun v => (f v).testBit bit)) := by
  induction values generalizing start with
  | nil => simp
  | cons x rest ih => simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]

theorem all_differences {wires : List Nat} {mask : Nat → Nat}
    (bounded : ∀ w, mask w < 2 ^ 60)
    (separates : ∀ i : Fin 6, ∀ j : Fin 10, ∃ w ∈ wires, (mask w).testBit (10*i.val+j.val) = true) :
    wires.foldl (fun s w => s ||| mask w) 0 = allPairs := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [or_fold_bit]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases small : bit < 60
  · let i : Fin 6 := ⟨bit / 10, by omega⟩
    let j : Fin 10 := ⟨bit % 10, Nat.mod_lt _ (by decide)⟩
    rw [allPair_at small]
    have pos : bit = 10 * i.val + j.val := by dsimp [i,j]; omega
    rw [pos]
    exact List.any_eq_true.mpr (separates i j)
  · have big : 2 ^ 60 ≤ 2 ^ bit := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    rw [Nat.testBit_lt_two_pow (i := bit) ((show allPairs < 2 ^ 60 from by decide).trans_le big)]
    apply List.any_eq_false.mpr
    intro w _
    rw [Nat.testBit_lt_two_pow ((bounded w).trans_le big)]
    decide

theorem checkModes_complete (words : List Nat) (wires : List Nat) (sign : Nat → Bool)
    {covered : Nat} (all : wires.foldl (fun acc w =>
      acc ||| directedMode (words.getD w 0) (sign w)) covered = allPairs) :
    checkModes (wires.map fun w => edgeModes (words.getD w 0)) covered = true := by
  induction wires generalizing covered with
  | nil => simpa [checkModes] using all
  | cons w rest ih =>
    simp only [List.map_cons, checkModes]
    by_cases done : covered = allPairs
    · simp [done]
    have step := ih (covered := covered ||| directedMode (words.getD w 0) (sign w)) all
    simp only [done, beq_iff_eq, ite_false]
    cases flag : sign w
    · exact Bool.or_eq_true_iff.mpr (Or.inl (by simpa [directedMode, flag] using step))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (by simpa [directedMode, flag] using step))

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift PEqualNP.MetaComplexity

private theorem tree_or_merge (extra : List Nat) (f : Nat → Nat) (a b : Nat) :
    extra.foldl (fun s w => s ||| f w) (a ||| b) =
      extra.foldl (fun s w => s ||| f w) a ||| b := by
  induction extra generalizing a with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.foldl_cons]
    rw [show (a ||| b) ||| f w = (a ||| f w) ||| b by ac_rfl]
    exact ih _

private theorem tree_or_members (extra : List Nat) (f : Nat → Nat) (start bit : Nat) :
    (extra.foldl (fun acc v => acc ||| f v) start).testBit bit =
      (start.testBit bit || extra.any (fun v => (f v).testBit bit)) := by
  induction extra generalizing start with
  | nil => simp
  | cons x rest ih => simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]

private theorem coverTree_complete {words : List Nat} {extra chosen : List Nat} {budget covered : Nat}
    {options : List (Nat × Nat)} {f : Nat → Nat}
    (count : extra.length ≤ budget) (optionsCover : ∀ w ∈ extra, (f w, w) ∈ options)
    (enough : extra.foldl (fun acc w => acc ||| f w) covered = allPairs)
    (saturated : extra.length = budget → ∀ selected : List Nat,
      (∀ w, w ∈ selected ↔ w ∈ chosen ++ extra) → directs words selected = true) :
    coverTree words budget covered chosen options = true := by
  induction budget generalizing extra covered chosen with
  | zero =>
    have empty : extra = [] := List.length_eq_zero_iff.mp (by omega)
    subst extra
    have accepted := saturated rfl chosen (by simp)
    simpa [coverTree, accepted] using enough
  | succ budget ih =>
    by_cases done : covered = allPairs
    · simp [coverTree, done]
    have δ : allPairs ^^^ covered ≠ 0 := by
      intro eq
      have both := congrArg (fun v => v ^^^ covered) eq
      exact done (by simpa [Nat.xor_assoc] using both.symm)
    let k := (allPairs ^^^ covered).log2
    have differs : (allPairs.testBit k ^^ covered.testBit k) = true := by
      rw [← Nat.testBit_xor]
      exact Nat.testBit_log2 δ
    have total := congrArg (fun w : Nat => w.testBit k) enough
    rw [tree_or_members] at total
    have may : extra.any (fun w => (f w).testBit k) = true := by
      cases e : covered.testBit k <;> cases g : allPairs.testBit k
      · simp [e, g] at differs
      · simpa [e, g] using total
      · simp [e, g] at total
      · simp [e, g] at differs
    obtain ⟨picked, member, yes⟩ := List.any_eq_true.mp may
    obtain ⟨front, back, shape⟩ := List.append_of_mem member
    have smaller : (front ++ back).length ≤ budget := by
      rw [shape] at count
      simp only [List.length_append, List.length_cons] at count ⊢
      omega
    have allowed : ∀ v ∈ front ++ back, (f v, v) ∈ options := by
      intro v mem
      apply optionsCover v
      rw [shape]
      rcases List.mem_append.mp mem with hv | hv
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
    have still : (front ++ back).foldl (fun acc w => acc ||| f w) (covered ||| f picked) = allPairs := by
      rw [List.foldl_append, tree_or_merge]
      simpa only [shape, List.foldl_append, List.foldl_cons] using enough
    have nextCert : (front ++ back).length = budget → ∀ selected : List Nat,
        (∀ w, w ∈ selected ↔ w ∈ (picked :: chosen) ++ (front ++ back)) →
        directs words selected = true := by
      intro exactLength selected members
      have full : extra.length = budget + 1 := by
        rw [shape]
        simp only [List.length_append, List.length_cons] at exactLength ⊢
        omega
      apply saturated full selected
      intro v
      rw [members, shape]
      simp only [List.mem_append, List.mem_cons]
      tauto
    have fail : (covered == allPairs) = false :=
      Bool.eq_false_iff.mpr fun ok => done (Nat.eq_of_beq_eq_true ok)
    simp only [coverTree, fail, Bool.false_eq_true, ite_false]
    exact List.any_eq_true.mpr ⟨(f picked, picked), optionsCover _ member,
      Bool.and_eq_true_iff.mpr ⟨yes, ih smaller allowed still nextCert⟩⟩

theorem support_of_ports {state : Prefix} {ports : List Nat}
    (data : state.edges = state.words.map differenceMask)
    (few : ports.toFinset.card ≤ 12 - state.words.length)
    (before : ∀ w ∈ ports, w < state.words.length) (included : unread state ⊆ ports)
    (separates : ∀ i : Fin 6, ∀ j : Fin 10, ∃ w ∈ ports,
      ((state.words.getD w 0).testBit (goodRow i)) ≠ ((state.words.getD w 0).testBit (badRow j)))
    (saturated : ports.toFinset.card = 12 - state.words.length → ∀ chosen : List Nat,
      (∀ w, w ∈ chosen ↔ w ∈ ports) → directs state.words chosen = true) :
    supportTest state = true := by
  let must := unread state
  let extra := (ports.toFinset \ must.toFinset).toList
  have subset : must.toFinset ⊆ ports.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (included (List.mem_toFinset.mp hw))
  have cardMust : must.toFinset.card = must.length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  have keep : must.length ≤ ports.toFinset.card := by
    rw [← cardMust]
    exact Finset.card_le_card subset
  have miss : must.length ≤ 12 - state.words.length := by
    rw [← cardMust]
    exact (Finset.card_le_card subset).trans few
  have extraSize : extra.length = ports.toFinset.card - must.length := by
    simp [extra, Finset.card_sdiff_of_subset subset, cardMust]
  have inPorts (w : Nat) : w ∈ must ++ extra ↔ w ∈ ports := by
    by_cases h : w ∈ must
    · simp [h, included h]
    · simp [extra, h]
  have covered : (must ++ extra).foldl (fun acc w => acc ||| differenceMask (state.words.getD w 0)) 0 =
      allPairs := by
    apply all_differences (fun _ => difference_small _)
    intro i j
    obtain ⟨w, mem, diff⟩ := separates i j
    refine ⟨w, (inPorts w).mpr mem, ?_⟩
    change (unionModes (edgeModes (state.words.getD w 0))).testBit _ = true
    rw [difference_at]
    cases h₁ : (state.words.getD w 0).testBit (goodRow i) <;>
      cases h₂ : (state.words.getD w 0).testBit (badRow j) <;> simp_all
  have cached (w : Nat) (small : w < state.words.length) :
      state.edges[w]? = some (differenceMask (state.words.getD w 0)) := by
    rw [data, List.getElem?_map, List.getElem?_eq_getElem small, List.getD_eq_getElem _ _ small]
    rfl
  have unfolds (xs : List Nat) (all : ∀ w ∈ xs, w < state.words.length) (start : Nat) :
      xs.foldl (fun acc w => acc ||| state.edges[w]?.getD 0) start =
      xs.foldl (fun acc w => acc ||| differenceMask (state.words.getD w 0)) start := by
    induction xs generalizing start with
    | nil => rfl
    | cons w rest ih =>
      simp only [List.foldl_cons, cached w (all w (by simp)), Option.getD_some]
      exact ih (fun v hv => all v (List.mem_cons_of_mem _ hv)) _
  unfold supportTest
  change (if must.length > 12 - state.words.length then false else
    coverTree state.words (12 - state.words.length - must.length)
      (must.foldl (fun acc w => acc ||| state.edges[w]?.getD 0) 0) must
      state.edges.zipIdx) = true
  rw [ite_eq_right (Nat.not_lt_of_ge miss),
    unfolds must (fun w hw => List.mem_range.mp (List.mem_filter.mp hw).1)]
  apply coverTree_complete (extra := extra) (f := fun w => differenceMask (state.words.getD w 0))
  · omega
  · intro w mem
    have small := before w ((inPorts w).mp (List.mem_append_right _ mem))
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (cached w small)
  · simpa [List.foldl_append] using covered
  · intro full selected listing
    apply saturated (by omega) selected
    intro w
    exact (listing w).trans (inPorts w)

theorem common_suffix (nodes : List (PortPair)) {x y : List Bool} (size : x.length = y.length)
    (agreement : ∀ w < x.length, w ∈ readers nodes → x.getD w false = y.getD w false) :
    ∃ ext : List Bool, ext.length = nodes.length ∧
      nodes.foldl evalStep x = x ++ ext ∧ nodes.foldl evalStep y = y ++ ext := by
  induction nodes generalizing x y with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons g tail ih =>
    have readSame {l : Nat} (use : l / 2 ∈ readers (g :: tail)) :
        readBit x l = readBit y l := by
      unfold readBit
      by_cases available : l / 2 < x.length
      · rw [agreement _ available use]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    have ports := pair_readers (by simp : g ∈ g :: tail)
    let bit := readBit x g.1 && readBit x g.2
    have yStep : evalStep y g = y ++ [bit] := by
      simp [evalStep, bit, ← readSame ports.1, ← readSame ports.2]
    have xStep : evalStep x g = x ++ [bit] := rfl
    have extSize : (x ++ [bit]).length = (y ++ [bit]).length := by simp [size]
    have agrees (w : Nat) (before : w < (x ++ [bit]).length) (use : w ∈ readers tail) :
        (x ++ [bit]).getD w false = (y ++ [bit]).getD w false := by
      by_cases older : w < x.length
      · rw [List.getD_append _ _ _ _ older, List.getD_append _ _ _ _ (by omega)]
        apply agreement w older
        rcases g with ⟨a, b⟩
        change w ∈ [a / 2, b / 2] ++ readers tail
        exact List.mem_append_right _ use
      · have last : w = x.length := by simp at before; omega
        subst w
        simp [size]
    obtain ⟨ext, len, sameX, sameY⟩ := ih extSize agrees
    refine ⟨bit :: ext, by simp [len], ?_, ?_⟩
    · simpa [List.foldl_cons, xStep, List.append_assoc] using sameX
    · simpa [List.foldl_cons, yStep, List.append_assoc] using sameY

theorem read_fold (front : List PortPair) (initial w : Nat) :
    (front.foldl markUsed initial).testBit w = true ↔ initial.testBit w = true ∨ w ∈ readers front := by
  induction front generalizing initial with
  | nil => simp [readers]
  | cons g rest ih =>
    rcases g with ⟨a,b⟩
    rw [List.foldl_cons, ih]
    simp only [markUsed, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, readers, List.flatMap_cons, List.cons_append, List.nil_append,
      List.mem_cons]
    tauto

theorem unsigned_separates {p : Model} (ok : Valid p) {front tail : List PortPair}
    (split : p.nodes = front ++ tail) (strict : front.length < 7) {a b : Fin 16}
    (different : eval p (List.ofFn (atRow a.val)) ≠ eval p (List.ofFn (atRow b.val))) :
    ∃ w ∈ support (4 + front.length) tail,
      ((tape front).getD w 0).testBit a.val ≠ ((tape front).getD w 0).testBit b.val := by
  by_contra! no
  let x := wires front (List.ofFn (atRow a.val))
  let y := wires front (List.ofFn (atRow b.val))
  have hX : x.length = 4 + front.length := by simp [x, wires, length_fold]
  have hY : y.length = 4 + front.length := by simp [y, wires, length_fold]
  have agree (w : Nat) (within : w < x.length) (read : w ∈ readers tail) :
      x.getD w false = y.getD w false := by
    have saved := no w (mem_support.mpr ⟨read, hX ▸ within⟩)
    simpa only [wire_bits] using saved
  obtain ⟨ext, count, sx, sy⟩ := common_suffix tail (hX.trans hY.symm) agree
  have sx' : wires p.nodes (List.ofFn (atRow a.val)) = x ++ ext := by
    simpa only [wires, split, List.foldl_append, x] using sx
  have sy' : wires p.nodes (List.ofFn (atRow b.val)) = y ++ ext := by
    simpa only [wires, split, List.foldl_append, y] using sy
  have total : front.length + tail.length = 7 := by simpa [split] using ok.length
  apply different
  unfold eval
  rw [sx', sy', last_getD, last_getD]
  simp only [List.length_append, hX, hY, count]
  rw [List.getD_append_right _ _ _ _ (by rw [hX]; omega),
    List.getD_append_right _ _ _ _ (by rw [hY]; omega), hX, hY]

theorem actual_support {p : Model} (ok : Valid p) {front tail : List PortPair} {state : Prefix}
    (split : p.nodes = front ++ tail) (strict : front.length < 7)
    (words : state.words = tape front) (seen : state.edges = state.words.map differenceMask)
    (read : state.read = front.foldl markUsed 0) :
    supportTest state = true := by
  let s := support (4 + front.length) tail
  let ports := s.toList
  have width : state.words.length = 4 + front.length := by rw [words, tape_length]
  have length : front.length + tail.length = 7 := by simpa [split] using ok.length
  have full : ports.toFinset = s := by simp [ports]
  have cap : ports.toFinset.card ≤ 12 - state.words.length := by
    rw [full]
    exact (support_bounds ok split strict).1.trans (by simp only [width]; omega)
  have inside : ∀ w ∈ ports, w < state.words.length := by
    intro w mem
    exact width.symm ▸ (mem_support.mp (Finset.mem_toList.mp mem)).2
  have includes : unread state ⊆ ports := by
    intro wire mem
    have older := List.mem_range.mp (List.mem_filter.mp mem).1
    have absent := (List.mem_filter.mp mem).2
    have noRead : wire ∉ readers front := by
      intro used
      have has := (read_fold front 0 wire).mpr (Or.inr used)
      rw [read, has] at absent
      cases absent
    exact Finset.mem_toList.mpr (unread_support ok split strict (width ▸ older) noRead)
  apply support_of_ports seen cap inside includes
  · intro i j
    obtain ⟨a, ha⟩ := good_row i
    obtain ⟨b, hb⟩ := bad_row j
    have av : eval p (List.ofFn (atRow (goodRow i))) = true := by
      rw [ok.computes, target20ad, rowIndex ⟨_, a⟩]
      exact ha
    have bv : eval p (List.ofFn (atRow (badRow j))) = false := by
      rw [ok.computes, target20ad, rowIndex ⟨_, b⟩]
      exact hb
    obtain ⟨w, mem, equiv⟩ := unsigned_separates ok split strict (a := ⟨_,a⟩) (b := ⟨_,b⟩)
      (by rw [av, bv]; decide)
    exact ⟨w, Finset.mem_toList.mpr mem, by simpa only [words] using equiv⟩
  · intro fullSize selected mem
    have size : s.card = tail.length + 1 := by rw [full] at fullSize; omega
    obtain ⟨sign, directed⟩ := saturated_separates ok split strict size
    apply checkModes_complete state.words selected sign
    apply all_differences (fun w => directed_small _ _)
    intro i j
    obtain ⟨a, ha⟩ := good_row i
    obtain ⟨b, hb⟩ := bad_row j
    have av : eval p (List.ofFn (atRow (goodRow i))) = true := by
      rw [ok.computes, target20ad, rowIndex ⟨_, a⟩]
      exact ha
    have bv : eval p (List.ofFn (atRow (badRow j))) = false := by
      rw [ok.computes, target20ad, rowIndex ⟨_, b⟩]
      exact hb
    obtain ⟨w, port, positive, negative⟩ := directed _ _ av bv
    refine ⟨w, (mem w).mpr (Finset.mem_toList.mpr port), ?_⟩
    rw [directed_at, words, wire_bits front w ⟨_, a⟩, wire_bits front w ⟨_, b⟩]
    simp only [positive, negative, Bool.not_false, Bool.and_self]

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift
open L127597.Aig.BinaryOrder.Check
  (allLanes_covers laneOnes packWords pack_take_and pack_append matchingLane_of_match)

def bounded (state : Prefix) : Prop := TailPack.bounded state.words

def flipWord (neg : Bool) (word : Nat) : Nat := if neg then word ^^^ widthMask else word

def sign (port : Nat) : Bool := port % 2 == 1

theorem signed_port (port : Nat) : port = 2 * (port/2) + (sign port).toNat := TailPack.signed_port port

abbrev gate_choice_mem := @TailPack.gate_choice_mem

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

private theorem bool_options (value : Bool) : value ∈ [false,true] := by cases value <;> decide

theorem terminal_checks {roster : List Model} {state : Prefix} {flip : Bool}
    (checked : checkTail roster state = true) :
    tailChain roster state (packed state) (goalWord flip) flip = true ∧
    tailParallel roster state (packed state) (goalWord flip) flip = true ∧
    tailTriangle roster state (packed state) (goalWord flip) flip = true := by
  have chosen := List.all_eq_true.mp checked flip (bool_options flip)
  simp only [goalWord, Bool.and_eq_true] at chosen ⊢
  exact ⟨chosen.1.1, chosen.1.2, chosen.2⟩

theorem chain_match {roster : List Model} {state : Prefix} {flip nP nQ : Bool} {p : PortPair} {x y : Nat}
    (terms : bounded state) (fit : p ∈ gateChoices 8) (xBefore : x/2 < 8) (yBefore : y/2 < 8)
    (result : supply state x &&& flipWord nQ (supply state y &&& flipWord nP (meet state p)) = goalWord flip)
    (checked : tailChain roster state (packed state) (goalWord flip) flip = true) :
    admitted roster state flip p (y,16 + nP.toNat) (x,18 + nQ.toNat) = true :=
  TailPack.chain_match (large := true) (words := state.words)
    (accepts := admitted roster state flip) terms fit xBefore yBefore result checked

theorem parallel_match {roster : List Model} {state : Prefix} {flip nP nQ : Bool} {p q : PortPair}
    (terms : bounded state) (first : p ∈ gateChoices 8) (second : q ∈ gateChoices 8)
    (result : flipWord nP (meet state p) &&& flipWord nQ (meet state q) = goalWord flip)
    (checked : tailParallel roster state (packed state) (goalWord flip) flip = true) :
    admitted roster state flip p q (16 + nP.toNat,18 + nQ.toNat) = true :=
  TailPack.parallel_match (large := true) (words := state.words)
    (accepts := admitted roster state flip) terms first second result checked

theorem triangle_match {roster : List Model} {state : Prefix} {flip nL nP nQ : Bool} {p : PortPair} {y : Nat}
    (terms : bounded state) (first : p ∈ gateChoices 8) (before : y/2 < 8)
    (result : flipWord nL (meet state p) &&&
      flipWord nQ (flipWord nP (meet state p) &&& supply state y) = goalWord flip)
    (checked : tailTriangle roster state (packed state) (goalWord flip) flip = true) :
    admitted roster state flip p (y,16+nP.toNat) (16 + nL.toNat,18 + nQ.toNat) = true :=
  TailPack.triangle_match (large := true) (words := state.words)
    (accepts := admitted roster state flip) terms first before result checked

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

structure PriceTracks (full paid depth : Nat) (p : Prices) : Prop where
  bound : p.phases < 2 ^ depth
  agrees : ∀ i < depth, p.phases.testBit i = full.testBit i
  first : p.first = noPrice ∨ p.first < 4 + depth ∧ paid.testBit p.first = true
  second : p.second = noPrice ∨ p.second < 4 + depth ∧ paid.testBit p.second = true
  distinct : p.first = p.second → p.first = noPrice
  sequence : p.first = noPrice → p.second = noPrice

theorem initially_tracked (full paid : Nat) : PriceTracks full paid 0 ⟨0, noPrice, noPrice⟩ := by
  exact ⟨by decide, by omega, Or.inl rfl, Or.inl rfl, fun _ => rfl, fun _ => rfl⟩

theorem phase_tracks {full paid d : Nat} {p : Prices} (tracks : PriceTracks full paid d p)
    {wire : Nat} (before : wire < 4 + d) : coreMode p.phases wire = coreMode full wire := by
  by_cases raw : 4 ≤ wire
  · have eq := tracks.agrees (wire - 4) (by omega)
    simp [coreMode, raw, eq]
  · simp [coreMode, raw]

private theorem mark_has_room {paid a b c : Nat}
    (budget : ((List.range 11).filter paid.testBit).length ≤ 2)
    (aSmall : a < 11) (bSmall : b < 11) (cSmall : c < 11)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (aPaid : paid.testBit a = true) (bPaid : paid.testBit b = true)
    (cPaid : paid.testBit c = true) : False := by
  let used := (List.range 11).filter paid.testBit
  have all : ({a,b,c} : Finset Nat) ⊆ used.toFinset := by
    intro w member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl <;> simp [used, *]
  have count : ({a,b,c} : Finset Nat).card = 3 := by
    simp [Finset.card_insert_of_notMem, ab, ac, bc]
  have bound := (Finset.card_le_card all).trans (List.toFinset_card_le used)
  change used.length ≤ 2 at budget
  omega

theorem paid_only_pair {p : Prices} {full paid depth w : Nat}
    (budget : ((List.range 11).filter paid.testBit).length ≤ 2)
    (tracked : PriceTracks full paid depth p) (fullPair : p.second ≠ noPrice)
    (width : 4 + depth ≤ 11) (wire : w < 11)
    (other : w ≠ p.first ∧ w ≠ p.second) : paid.testBit w = false := by
  apply Bool.eq_false_iff.mpr
  intro mark
  have first := tracked.first.resolve_left (fun none => fullPair (tracked.sequence none))
  have second := tracked.second.resolve_left fullPair
  exact mark_has_room budget (first.1.trans_le width) (second.1.trans_le width) wire
    (fun eq => fullPair (eq ▸ tracked.distinct eq)) (Ne.symm other.1) (Ne.symm other.2)
    first.2 second.2 mark

private theorem enter_price_sound {p : Prices} {full paid depth w : Nat}
    (budget : ((List.range 11).filter paid.testBit).length ≤ 2)
    (tracked : PriceTracks full paid depth p) (width : 4 + depth ≤ 11)
    (before : w < 4 + depth) (added : paid.testBit w = true) :
    ∃ q, enterPrice p w = some q ∧ PriceTracks full paid depth q ∧ q.phases = p.phases := by
  by_cases firstKnown : w = p.first
  · exact ⟨p, by simp [enterPrice, firstKnown], tracked, rfl⟩
  by_cases secondKnown : w = p.second
  · exact ⟨p, by simp [enterPrice, secondKnown], tracked, rfl⟩
  have notSentinel : w ≠ noPrice := by unfold noPrice; omega
  by_cases firstFree : p.first = noPrice
  · have secondFree := tracked.sequence firstFree
    refine ⟨{p with first := w}, ?_, ?_, rfl⟩
    · simp [enterPrice, secondKnown, firstFree, notSentinel]
    · exact ⟨tracked.bound, tracked.agrees, Or.inr ⟨before, added⟩, Or.inl secondFree,
        fun h => False.elim (secondKnown h), fun _ => secondFree⟩
  by_cases secondFree : p.second = noPrice
  · refine ⟨{p with second := w}, ?_, ?_, rfl⟩
    · simp [enterPrice, firstKnown,
        firstFree, secondFree, notSentinel]
    · exact ⟨tracked.bound, tracked.agrees, tracked.first, Or.inr ⟨before, added⟩,
        fun h => False.elim (firstKnown h.symm), fun h => False.elim (firstFree h)⟩
  have zero := paid_only_pair budget tracked secondFree width (before.trans_le width)
    ⟨firstKnown, secondKnown⟩
  exact (Bool.false_ne_true (zero.symm.trans added)).elim

private def bill (p : Model) (phase : Nat) : Nat :=
  charges 4 (coreMode phase) p.nodes (20 + p.flip.toNat)

private theorem max_bill {p : Model} (ok : Valid p) {phase : Nat} (cost : cost4 p phase ≤ 2) :
    ((List.range 11).filter (bill p phase).testBit).length ≤ 2 := by
  simpa only [cost4, ok.length, bill] using cost

private theorem tracked_pay {p : Model} {phase depth addr : Nat} {choice : Prices} {ord : Bool}
    (ok : Valid p) (cost : cost4 p phase ≤ 2)
    (prior : PriceTracks phase (bill p phase) depth choice) (width : 4 + depth ≤ 11)
    (source : addr/2 < 4 + depth)
    (charged : readNegative (coreMode phase) ord addr = true →
      (bill p phase).testBit (addr/2) = true) :
    ∃ next, payFor choice addr ord = some next ∧
      PriceTracks phase (bill p phase) depth next ∧ next.phases = choice.phases := by
  have oriented := phase_tracks prior source
  by_cases neg : readNegative (coreMode phase) ord addr = true
  · obtain ⟨next, step, tracks, saved⟩ :=
      enter_price_sound (max_bill ok cost) prior width source (charged neg)
    refine ⟨next, ?_, tracks, saved⟩
    simpa [payFor, oriented, readNegative, negative] using
      (show (if readNegative (coreMode phase) ord addr then enterPrice choice (addr/2)
        else some choice) = some next from by simp [neg, step])
  · refine ⟨choice, ?_, prior, rfl⟩
    simpa [payFor, oriented, readNegative, negative] using
      (show (if readNegative (coreMode phase) ord addr then enterPrice choice (addr/2)
        else some choice) = some choice from by simp [neg])

private theorem gate_billed {p : Model} {phase depth l r addr : Nat}
    (atGate : p.nodes[depth]? = some (l,r)) (which : addr = l ∨ addr = r)
    (owed : readNegative (coreMode phase) (phase.testBit depth) addr = true) :
    (bill p phase).testBit (addr/2) = true := by
  unfold bill
  apply (charged 4 _ _ _ _).2
  right
  refine ⟨((l,r),depth), List.mem_zipIdx_iff_getElem?.mpr atGate, ?_⟩
  have orientation : coreMode phase (4 + depth) = phase.testBit depth := by
    simp [coreMode, show 4 ≤ 4 + depth by omega, show 4 + depth - 4 = depth by omega]
  unfold Owes
  dsimp only
  rw [orientation]
  rcases which with rfl | rfl
  · exact Or.inl ⟨rfl,owed⟩
  · exact Or.inr ⟨rfl,owed⟩

theorem nextPrice_complete {p : Model} {full depth l r : Nat} {choice : Prices}
    (ok : Valid p) (cost : cost4 p full ≤ 2) (atGate : p.nodes[depth]? = some (l,r))
    (prior : PriceTracks full (bill p full) depth choice) :
    ∃ next, nextPrice choice (l,r) depth (full.testBit depth) = some next ∧
      PriceTracks full (bill p full) (depth + 1) next := by
  have ports := ok.ordered depth l r atGate
  have here := (List.getElem?_eq_some_iff.mp atGate).1
  rw [ok.length] at here
  have width : 4 + depth ≤ 11 := by omega
  obtain ⟨mid, first, midFit, _⟩ :=
    tracked_pay ok cost prior width (ports.1.trans ports.2) (gate_billed atGate (Or.inl rfl))
  obtain ⟨last, second, lastFit, _⟩ :=
    tracked_pay ok cost midFit width ports.2 (gate_billed atGate (Or.inr rfl))
  let modified := if full.testBit depth then last.phases ||| (1 <<< depth) else last.phases
  let output : Prices := { last with phases := modified }
  refine ⟨output, ?_, ?_⟩
  · simp [nextPrice, first, second, output, modified]
  · refine ⟨?_, ?_, ?_, ?_, lastFit.distinct, lastFit.sequence⟩
    · change modified < 2 ^ (depth + 1)
      have increases : 2 ^ depth < 2 ^ (depth + 1) := by
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos depth
        omega
      dsimp [modified]
      split
      · apply Nat.or_lt_two_pow (lastFit.bound.trans increases)
        simpa [Nat.shiftLeft_eq] using increases
      · exact lastFit.bound.trans increases
    · intro i before
      change modified.testBit i = full.testBit i
      have old (earlier : i < depth) : last.phases.testBit i = full.testBit i := lastFit.agrees _ earlier
      by_cases h : i < depth
      · cases answer : full.testBit depth <;>
          simp [modified, answer, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow, Nat.ne_of_gt h, old h]
      · have here : i = depth := by omega
        subst i
        have zero := Nat.testBit_lt_two_pow lastFit.bound
        cases answer : full.testBit depth
        · simp [modified, answer, zero]
        · simp [modified, answer, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · change last.first = noPrice ∨ last.first < 4 + (depth + 1) ∧ (bill p full).testBit last.first = true
      exact lastFit.first.imp id (fun h => ⟨by omega, h.2⟩)
    · change last.second = noPrice ∨ last.second < 4 + (depth + 1) ∧ (bill p full).testBit last.second = true
      exact lastFit.second.imp id (fun h => ⟨by omega, h.2⟩)

theorem canPayFast_of_cost {p : Model} (ok : Valid p) {phase : Nat} (cost : cost4 p phase ≤ 2) :
    canPayFast p = true := by
  have finish : ∀ (front tail : List PortPair) (state : Prices),
      p.nodes = front ++ tail → PriceTracks phase (bill p phase) front.length state →
      searchPrice (20 + p.flip.toNat) tail front.length state = true := by
    intro front tail
    induction tail generalizing front with
    | nil =>
      intro state shape tracks
      have span : front.length = 7 := by simpa [shape] using ok.length
      let out := 20 + p.flip.toNat
      have port : out/2 = 10 := by cases h : p.flip <;> simp [out,h,Bool.toNat]
      obtain ⟨next, success, _, _⟩ := tracked_pay ok cost tracks (by omega) (by omega)
        (addr := out) (ord := false) (fun h => (charged 4 _ _ _ _).mpr (Or.inl ⟨rfl,h⟩))
      simpa [searchPrice, out, success]
    | cons gate rest ih =>
      intro state shape tracks
      have pos : p.nodes[front.length]? = some (gate.1,gate.2) := by rw [shape]; simp
      obtain ⟨next, advanced, preserved⟩ := nextPrice_complete ok cost pos tracks
      have place : p.nodes = (front ++ [gate]) ++ rest := by simpa [List.append_assoc] using shape
      have now := ih (front ++ [gate]) next place (by simpa using preserved)
      unfold searchPrice
      apply List.any_eq_true.mpr
      refine ⟨phase.testBit front.length, by cases phase.testBit front.length <;> simp, ?_⟩
      rw [show (gate.1,gate.2) = gate from rfl] at advanced
      rw [advanced]
      simpa using now
  exact finish [] p.nodes _ (by simp) (initially_tracked _ _)

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

structure Located (state : Prefix) (front : List PortPair) : Prop where
  words : state.words = tape front
  read : state.read = front.foldl markUsed 0
  edges : state.edges = state.words.map differenceMask
  reverse : state.reversed = front.reverse
  tracks : state.trace = CareTrace.trace front

theorem located_start : Located start [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem located_grow {state : Prefix} {front : List PortPair} (here : Located state front)
    (gate : PortPair) : Located (grow state gate) (front ++ [gate]) := by
  constructor
  · change (CareTrace.step state.trace gate).words = tape (front ++ [gate])
    rw [CareTrace.step_words, show state.trace.words = state.words from rfl,
      here.words, tape_append, List.foldl_cons, List.foldl_nil]
  · simp [grow, here.read, List.foldl_append]
  · change state.edges ++ [differenceMask (wordRead state.words gate.1 &&& wordRead state.words gate.2)] = (wordStep state.words gate).map differenceMask
    rw [here.edges, wordStep, List.map_append]
    rfl
  · simp [grow, here.reverse]
  · simp [grow, here.tracks, CareTrace.trace_snoc]

theorem key_order {p : Model} {front rest : List PortPair} {state : Prefix} {gate : PortPair}
    (ord : WeakOrdered p) (split : p.nodes = front ++ gate :: rest)
    (bound : front.length < 6) (here : Located state front) : prefixOrder state gate = true := by
  induction front using List.reverseRecOn with
  | nil => simp [prefixOrder, here.reverse]
  | append_singleton before previous ih =>
    have split' : p.nodes = before ++ previous :: gate :: rest := by simpa [List.append_assoc] using split
    have beforeBound : before.length < 5 := by
      simp only [List.length_append, List.length_singleton] at bound
      omega
    have a : nodeAt p before.length = previous := by simp [nodeAt, split']
    have b : nodeAt p (before.length + 1) = gate := by
      rw [nodeAt, split', List.getElem?_append_right (by omega)]
      simp
    have constraint := ord before.length beforeBound
    rw [a,b] at constraint
    simp [prefixOrder, here.reverse, constraint]

private theorem all_read_mask {p : Model} (ok : Valid p) : p.nodes.foldl markUsed 0 = 1023 := by
  apply Nat.eq_of_testBit_eq
  intro wire
  have mask : (1023 : Nat).testBit wire = decide (wire < 10) :=
    Nat.testBit_two_pow_sub_one 10 wire
  rw [mask]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, read_fold, Nat.zero_testBit, Bool.false_eq_true, false_or]
  refine ⟨?_, all_read ok⟩
  intro used
  obtain ⟨⟨a,b⟩, inNodes, pick⟩ := List.mem_flatMap.mp used
  obtain ⟨j, smaller, atJ⟩ := List.getElem_of_mem inNodes
  have port := ok.ordered j a b (by simp [List.getElem?_eq_getElem smaller, atJ])
  rw [ok.length] at smaller
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pick
  rcases pick with equality | equality <;> omega

private theorem accepts_model {p : Model} (ok : Valid p) (ord : WeakOrdered p)
    {front : List PortPair} {a b c : PortPair} {state : Prefix} {roster : List Model}
    (split : p.nodes = front ++ [a,b,c]) (length : front.length = 4)
    (here : Located state front) {phase : Nat} (bound : phase < 128) (cost : cost4 p phase ≤ 2)
    (accepted : admitted roster state p.flip a b c = true) : p ∈ roster := by
  have same : (⟨state.reversed.reverse ++ [a,b,c], p.flip⟩ : Model) = p := by
    cases p
    simpa [here.reverse] using split.symm
  have used : markUsed (markUsed (markUsed state.read a) b) c = 1023 := by
    have seen := all_read_mask ok
    rwa [split, List.foldl_append, ← here.read] at seen
  have edge : key a ≤ key b := by
    have order := ord 4 (by decide)
    simpa [nodeAt, split, length, List.getElem?_append_right] using order
  have lastOrder := key_order ord (show p.nodes = front ++ a :: [b,c] from split)
    (by omega) here
  have budget : canPay p = true := canPayFast_of_cost ok cost
  simp only [admitted, same, used, Nat.beq_refl, lastOrder, edge, decide_true,
    budget, Bool.true_and, ite_true] at accepted
  obtain ⟨w, member, eq⟩ := List.any_eq_true.mp accepted
  rwa [← of_decide_eq_true eq]

theorem terminal_member {p : Model} (ok : Valid p) (ord : WeakOrdered p)
    {front : List PortPair} {a b c : PortPair} {state : Prefix} {roster : List Model}
    (split : p.nodes = front ++ [a,b,c]) (length : front.length = 4)
    (here : Located state front) {phase : Nat} (bound : phase < 128) (cost : cost4 p phase ≤ 2)
    (checked : checkTail roster state = true) : p ∈ roster := by
  have width : state.words.length = 8 := by rw [here.words,tape_length,length]
  have terms : bounded state := by rw [bounded,here.words]; exact tape_small front
  have result := last_word ok
  rw [split, tape_append, ← here.words] at result
  obtain ⟨chain,parallel,triangle⟩ := terminal_checks (flip := p.flip) checked
  apply accepts_model ok ord split length here bound cost
  exact TailPack.terminal_accepts (large := true) (accepts := admitted roster state p.flip)
    split (by simp [length,TailPack.width]) ok.ordered ok.live width terms result chain parallel triangle

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

private theorem active_of_prefix {state : Prefix} {p : Model} {front tail : List PortPair}
    (shape : p.nodes = front ++ tail) (cap : CareTrace.repeats p.nodes ≤ 1)
    (here : Located state front) : active state = true := by
  have lower := CareTrace.repeats_prefix front tail
  rw [← shape] at lower
  unfold active
  rw [here.tracks]
  exact decide_eq_true (lower.trans cap)

private theorem follow {p : Model} (ok : Valid p) (ord : WeakOrdered p)
    (saved : CareTrace.repeats p.nodes ≤ 1)
    (extra : List PortPair) {front rest : List PortPair} {state : Prefix}
    (split : p.nodes = (front ++ extra) ++ rest) (here : Located state front)
    (cap : front.length + extra.length ≤ 4)
    (checked : checkPrefix sortedRoster extra.length state = true) :
    ∃ terminal, Located terminal (front ++ extra) ∧ checkTail sortedRoster terminal = true := by
  induction extra generalizing front state with
  | nil =>
    have support := actual_support ok (show p.nodes = front ++ rest by simpa using split)
      (by simp at cap; omega) here.words here.edges here.read
    have enabled := active_of_prefix (show p.nodes = front ++ rest by simpa using split) saved here
    exact ⟨state, by simpa using here, by simpa [checkPrefix, support, enabled] using checked⟩
  | cons gate extra ih =>
    have shape : p.nodes = front ++ gate :: (extra ++ rest) := by
      simpa [List.append_assoc] using split
    have short : front.length < 4 := by simp only [List.length_cons] at cap; omega
    have take := key_order ord shape (by omega) here
    have support := actual_support ok shape (by omega) here.words here.edges here.read
    have atGate : p.nodes[front.length]? = some gate := by rw [shape]; simp
    have old := ok.ordered front.length gate.1 gate.2 (by simpa using atGate)
    have width : state.words.length = 4 + front.length := by rw [here.words, tape_length]
    have member : gate ∈ gateChoices state.words.length := by
      rw [width, ← show (gate.1, gate.2) = gate from rfl]
      exact gate_choice_mem old.1 old.2
    have enabled := active_of_prefix shape saved here
    simp only [List.length_cons, checkPrefix, support, enabled, Bool.not_true, Bool.false_or,
      Bool.and_false, Bool.false_eq_true, ite_false] at checked
    have next := List.all_eq_true.mp checked gate member
    simp only [take, ite_true] at next
    have split' : p.nodes = ((front ++ [gate]) ++ extra) ++ rest := by
      simpa [List.append_assoc] using split
    have cap' : (front ++ [gate]).length + extra.length ≤ 4 := by
      simp only [List.length_cons] at cap
      simp only [List.length_append,List.length_singleton]
      omega
    simpa [List.append_assoc] using ih split' (located_grow here gate) cap' next

theorem classify_of_checks (checks : (gateChoices 4).all (checkFirst sortedRoster) = true)
    {p : Model} (ok : Valid p) (ord : WeakOrdered p) {phase : Nat} (bound : phase < 128)
    (cost : cost4 p phase ≤ 2) (saved : CareTrace.repeats p.nodes ≤ 1) : p ∈ sortedRoster := by
  let front := p.nodes.take 4
  let tail := p.nodes.drop 4
  have len : front.length = 4 := by simp [front, ok.length]
  have tailLen : tail.length = 3 := by simp [tail, ok.length]
  obtain ⟨a,b,c, eq⟩ : ∃ a b c, tail = [a,b,c] := by
    rcases tail with _ | ⟨a, tail⟩
    · simp at tailLen
    rcases tail with _ | ⟨b, tail⟩
    · simp at tailLen
    rcases tail with _ | ⟨c, tail⟩
    · simp at tailLen
    have empty : tail = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at tailLen
      omega
    exact ⟨a,b,c,by rw [empty]⟩
  have split : p.nodes = front ++ [a,b,c] := by
    have sum : p.nodes = front ++ tail := (List.take_append_drop 4 p.nodes).symm
    rwa [eq] at sum
  have startChecked : checkPrefix sortedRoster front.length start = true := by
    rw [len, checkPrefix.eq_2]
    have width : start.words.length = 4 := rfl
    have skip : (decide (6 ≤ start.words.length) && !supportTest start) = false := rfl
    have order (g : PortPair) : prefixOrder start g = true := rfl
    have enabled : active start = true := rfl
    rw [skip, enabled]
    simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, width, order, ite_true]
    apply List.all_eq_true.mpr
    intro gate member
    exact List.all_eq_true.mp checks gate member
  obtain ⟨state, here, passed⟩ := follow ok ord saved front
    (by simpa using split) located_start (by simp [len]) startChecked
  exact terminal_member ok ord split len (by simpa using here) bound cost passed

end L127597.Fixed597.CoreSeven

open PEqualNP.MetaComplexity

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]
theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
end ReaderSupport

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds
variable {n : ℕ}
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp
end ReaderSupport

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)
def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false
def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m
def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)
def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)
def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)
theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]
theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc
theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp
theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)
theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp
theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega
theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h
theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false
theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2
end ReaderSupport

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds
theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]
theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

end ReaderSupport

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g
theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk
theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok
theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x

def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)
theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this
theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)
theorem statAt_length (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1 := by
  simp [statAt]
theorem statAt_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_same]
theorem statAt_above (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_succAbove]
theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool))
      (statAt n i b, []) := by
  refine ⟨by simp [statAt], ?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [statAt_at, getD_ofFn, Fin.insertNth_apply_same]
      exact ⟨trivial, rfl⟩
    · rw [statAt_above, getD_ofFn, Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k : ℕ) < n + 0
        have := k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j, hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)
theorem stF_self (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b i = Stat.const b := by
  show (elim n gs (statAt n i b, [])).1.getD i (Stat.const false) = _
  rw [elim_getD n i _ gs _ (by
    show (i : ℕ) < (statAt n i b).length
    rw [statAt_length]; exact i.isLt)]
  exact statAt_at n i b
theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩
end ReaderSupport

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds

def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false
theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩
theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm
theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (clean_nok _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h

theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]

theorem drop_const (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc

abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y

def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2

theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b, [])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b y)
theorem st_val_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm
theorem st_val_wire (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm

end ReaderSupport

namespace ReaderSupport.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity ReaderSupport

def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (p : Fin m) : Prop :=
  ∃ x : Fin m → Bool, f (Function.update x p (!x p)) ≠ f x

structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL m gs
  hev : ∀ x : Fin m → Bool, vl gs x o = f x
  hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL m gs' → (∀ x : Fin m → Bool, vl gs' x o' = f x) →
    gs.length ≤ gs'.length

def Reads (gs : List Gate) (p w : ℕ) : Prop := ∃ g, gs[p]? = some g ∧ w ∈ g.inputs
theorem dep_nc {m : ℕ} {f : (Fin m → Bool) → Bool} {p : Fin m} (h : Dep f p) :
    ∃ x y : Fin m → Bool, f x ≠ f y := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, _, hx⟩
theorem has_of_clean (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL k gs) :
    HasCircuitSize k (fun y => vl gs y o) gs.length := by
  refine ⟨⟨gs, o⟩, ?_, le_refl _, fun y => rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1
theorem vl_beyond {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
    vl gs u w = false := by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
theorem vl_not {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (j : ℕ) (hop : g.op = GateOp.not) (hin : g.inputs = [j]) :
    vl gs u (k + q) = !vl gs u j := by
  rw [vl_gate gs hcl u q g hq, hop, hin]
  rfl

theorem exists_least (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (h : HasCircuitSize m f s) :
    ∃ (gs : List Gate) (o : ℕ), Least m f gs o ∧ gs.length ≤ s := by
  classical
  have hc := clean_of m f s hnc h
  have hex : ∃ t, HasClean m f t := ⟨s, hc⟩
  obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
  have hfs : Nat.find hex ≤ s := Nat.find_min' hex hc
  refine ⟨gs, o, ⟨hcl, hev, ?_⟩, by omega⟩
  intro gs' o' hc' he'
  have := Nat.find_min' hex ⟨gs', o', hc', le_refl _, he'⟩
  omega

section
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) :
    ∃ y y' : Fin m → Bool, vl gs y o ≠ vl gs y' o := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨x, y, by rw [L.hev, L.hev]; exact h⟩

theorem Least.lower (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (s : ℕ)
    (h : HasCircuitSize m f s) : gs.length ≤ s := by
  obtain ⟨gs', o', hc', hl', he'⟩ := clean_of m f s hnc h
  have := L.hmin gs' o' hc' he'
  omega

theorem Least.no_const (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (c : Bool) : ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = c := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_const m gs L.hcl o p c hp hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

theorem Least.no_alias (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (j : ℕ) (hj : j < m + p) :
    ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = vl gs u j := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_alias m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

end
theorem upd_ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → Bool) :
    Function.update x i b = ins i b (Fin.removeNth i x) :=
  (Fin.insertNth_removeNth i b x).symm
theorem restr_const {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b c : Bool) (h : stF n gs i b o = Stat.const c) (x : Fin (n + 1) → Bool) :
    f (Function.update x i b) = c := by
  rw [upd_ins, ← hev]
  exact st_val_const n gs hcl i b o c h _

theorem Least.save_one {n : Nat} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o q : Nat}
    (least : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool) (reads : Reads gs q i)
    (varies : ∃ x y, f (Function.update x i b) ≠ f (Function.update y i b)) :
    ∃ s, s + 1 ≤ gs.length ∧ HasCircuitSize n (fun x => f (Fin.insertNth i b x)) s := by
  obtain ⟨g,atGate,reader⟩ := reads
  obtain ⟨pre,post,shape,_⟩ := split_at gs q g atGate
  let seed : List Stat × List Gate := (statAt n i b, [])
  let before := elim n pre seed
  have pin : before.1.getD i (Stat.const false) = Stat.const b := by
    rw [show before = elim n pre seed from rfl,
      elim_getD n i _ pre _ (by simpa [seed,statAt_length] using i.isLt)]
    exact statAt_at n i b
  have vanishes := elimStep_none n before g (least.hcl q g atGate).nok i reader b pin
  have preSize : before.2.length ≤ pre.length := by simpa [seed,before] using elim_len n pre seed
  have postSize := elim_len n post (elimStep n before g)
  rw [vanishes] at postSize
  have shorter : (passG n gs i b).length + 1 ≤ gs.length := by
    rw [show passG n gs i b = (elim n gs seed).2 from rfl,shape,elim_append,elim_cons]
    change (elim n post (elimStep n before g)).2.length + 1 ≤ (pre ++ g :: post).length
    simp only [List.length_append,List.length_cons]
    omega
  refine ⟨_,shorter,?_⟩
  cases outcome : stF n gs i b o with
  | const c =>
    obtain ⟨x,y,different⟩ := varies
    exact False.elim (different ((restr_const least.hcl least.hev i b c outcome x).trans
      (restr_const least.hcl least.hev i b c outcome y).symm))
  | wire w =>
    have clean : CleanL n (passG n gs i b) :=
      clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
        (fun gate used => (clean_nok _ gs least.hcl gate used).1) (inv_at n i b _) (by intro p g hg; simp at hg)
    have same : (fun x => f (Fin.insertNth i b x)) = fun x => vl (passG n gs i b) x w := by
      funext x
      rw [← least.hev,st_val_wire n gs least.hcl i b o w outcome]
    rw [same]
    exact has_of_clean n _ w clean

end ReaderSupport.Readers

namespace L126597.ReaderPath

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open ReaderSupport.Readers

theorem has_reader {n : Nat} {f : (Fin (n + 1) → Bool) → Bool}
    {gs : List Gate} {o : Nat} (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (dep : Dep f i)
    (nonconstant : ∃ x y, f (Function.update x i false) ≠ f (Function.update y i false)) :
    ∃ p, Reads gs p i := by
  by_contra! noReader
  have output : o ≠ (i : Nat) := by
    intro ho
    obtain ⟨x, y, different⟩ := nonconstant
    have forced : stF n gs i false o = Stat.const false := by rw [ho, stF_self]
    exact different ((restr_const L.hcl L.hev i false false forced x).trans
      (restr_const L.hcl L.hev i false false forced y).symm)
  obtain ⟨x, hdep⟩ := dep
  let y := Function.update x i (!x i)
  have agrees (w : Nat) (neq : w ≠ (i : Nat)) : vl gs y w = vl gs x w := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases raw : w < n + 1
      · rw [vl_input gs y w raw, vl_input gs x w raw]
        exact Function.update_of_ne (fun eq ↦ neq (congrArg Fin.val eq)) _ _
      obtain ⟨p, rfl⟩ : ∃ p, w = n + 1 + p := ⟨w - (n + 1), by omega⟩
      cases hp : gs[p]? with
      | none =>
        have above := List.getElem?_eq_none_iff.mp hp
        rw [vl_beyond gs y _ (by omega), vl_beyond gs x _ (by omega)]
      | some g =>
        rw [vl_gate gs L.hcl y p g hp, vl_gate gs L.hcl x p g hp]
        congr 1
        apply List.map_congr_left
        intro a ha
        exact ih a ((L.hcl p g hp).lt a ha) (fun eq ↦ noReader p ⟨g, hp, eq ▸ ha⟩)
  have equal := agrees o output
  rw [L.hev, L.hev] at equal
  exact hdep equal

end L126597.ReaderPath

namespace ReaderSupport.Readers

open PEqualNP.CircuitLowerBounds
open ReaderSupport

theorem Least.output_at_end {n : Nat} {f : (Fin n → Bool) → Bool} {gs : List Gate} {out : Nat}
    (least : Least n f gs out) (varies : ∃ a b, f a ≠ f b) (nonempty : 0 < gs.length) :
    out = n + gs.length - 1 := by
  have inside : out < n + gs.length := by
    by_contra! past
    obtain ⟨x,y,unequal⟩ := least.ncv varies
    exact unequal ((vl_beyond gs x out past).trans (vl_beyond gs y out past).symm)
  obtain empty | ⟨pre,last,shape⟩ := List.eq_nil_or_concat gs
  · simp [empty] at nonempty
  have frame : gs = pre ++ [last] := by simpa [List.concat_eq_append] using shape
  by_contra different
  have past : out < n + pre.length := by
    simp only [frame,List.length_append,List.length_singleton] at inside different
    omega
  have clean : CleanL n pre := by
    intro j g entry
    have present := (List.getElem?_eq_some_iff.mp entry).1
    exact least.hcl j g (by rwa [frame,List.getElem?_append_left present])
  have observed (x : Fin n → Bool) : vl pre x out = f x := by
    rw [← least.hev x]
    unfold vl
    rw [frame,wiresFrom_append, getD_wiresFrom [last] (wiresFrom pre (List.ofFn x)) out
      (by simpa [length_wiresFrom] using past)]
  have minimum := least.hmin pre out clean observed
  simp [frame] at minimum

end ReaderSupport.Readers

namespace L127597

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport.Readers

def original (x : Fin 6 → Bool) : Bool := (17153894325314052337 : Nat).testBit (tableIndex x)
def quotientTable (x : Fin 5 → Bool) : Bool := (2726341261 : Nat).testBit (tableIndex x)

def witness : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.or, [6, 4]⟩,
  ⟨.or, [2, 4]⟩,
  ⟨.or, [3, 5]⟩,
  ⟨.or, [7, 9]⟩,
  ⟨.and, [2, 9]⟩,
  ⟨.not, [11]⟩,
  ⟨.or, [3, 12]⟩,
  ⟨.and, [8, 13]⟩,
  ⟨.and, [6, 14]⟩,
  ⟨.not, [10]⟩,
  ⟨.or, [16, 15]⟩], 17⟩

set_option maxRecDepth 8192 in
theorem upper : HasCircuitSize 6 original 12 := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [witness, FanInTwo]

private theorem essential : Dep original (0 : Fin 6) := ⟨fun _ => false, by decide +kernel⟩

private theorem pinned_varies (b : Bool) : ∃ x y : Fin 6 → Bool,
    original (Function.update x (0 : Fin 6) b) ≠ original (Function.update y (0 : Fin 6) b) := by
  cases b
  · exact ⟨fun _ => false, fun i => (2 : Nat).testBit i.val, by decide +kernel⟩
  · exact ⟨fun _ => false, fun i => (4 : Nat).testBit i.val, by decide +kernel⟩

set_option maxRecDepth 8192 in
private theorem pinned_table :
    (fun x : Fin 5 → Bool => original (Fin.insertNth (0 : Fin 6) false x)) = quotientTable := by
  exact funext (show ∀ x : Fin 5 → Bool, _ from by decide +kernel)

theorem lower_from_quotient {k : Nat} (floor : ∀ s, HasCircuitSize 5 quotientTable s → k ≤ s) :
    ∀ s, HasCircuitSize 6 original s → k + 1 ≤ s := by
  intro s fits
  obtain ⟨gs, out, least, size⟩ := exists_least 6 original s (dep_nc essential) fits
  obtain ⟨j, reads⟩ := L126597.ReaderPath.has_reader least (0 : Fin 6) essential (pinned_varies false)
  obtain ⟨t, saves, reduced⟩ := least.save_one (0 : Fin 6) false reads (pinned_varies false)
  rw [pinned_table] at reduced
  have lower := floor t reduced
  omega

end L127597

namespace L126597.NotLower

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def isNot (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

private def WireLE (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

private def readGate (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private def step (w : List Bool) (g : Gate) : List Bool := w ++ [readGate w g]

private theorem getD_snoc_ne (w : List Bool) (b : Bool) (i : ℕ) (h : i ≠ w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  by_cases hi : i < w.length
  · exact List.getD_append _ _ _ _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem step_le {x y : List Bool} (h : WireLE x y) {g : Gate}
    (hg : readGate x g = true → readGate y g = true) : WireLE (step x g) (step y g) := by
  rcases h with ⟨hl, hw⟩
  refine ⟨by simp [step, hl], ?_⟩
  intro i
  by_cases hi : i = x.length
  · subst i
    have hy : (step y g).getD x.length false = readGate y g := by rw [hl]; simp [step]
    simpa only [hy, show (step x g).getD x.length false = readGate x g by simp [step]] using hg
  · have hy : i ≠ y.length := by rwa [← hl]
    simpa only [step, getD_snoc_ne x _ i hi, getD_snoc_ne y _ i hy] using hw i

private theorem readGate_mono {x y : List Bool} (h : WireLE x y) {g : Gate}
    (hg : g.op = .and ∨ g.op = .or) : readGate x g = true → readGate y g = true := by
  rcases hg with ha | ho
  · simp only [readGate, ha, GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    rintro hx _ ⟨i, hi, rfl⟩
    exact h.2 i (hx _ ⟨i, hi, rfl⟩)
  · simp only [readGate, ho, GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨_, ⟨i, hi, rfl⟩, h.2 i hx⟩

private theorem readGate_not {x y : List Bool} (h : WireLE x y) {g : Gate}
    (hg : g.op = .not) : readGate y g = true → readGate x g = true := by
  cases he : g.inputs with
  | nil => simp [readGate, hg, GateOp.eval, he]
  | cons i rest =>
    simp only [readGate, hg, GateOp.eval, he, List.map_cons, List.headD_cons, Bool.not_eq_true']
    intro hy
    cases hx : x.getD i false with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (hy.symm.trans (h.2 i hx)))

private theorem fold_mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {x y : List Bool} (h : WireLE x y) : WireLE (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun g' h' => hg g' (List.mem_cons_of_mem _ h'))
    exact step_le h (readGate_mono h (hg g (by simp)))

private theorem no_two_falls (gs : List Gate)
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (few : gs.countP isNot ≤ 1) (out : ℕ) {x₀ x₁ x₂ x₃ : List Bool}
    (h₀₁ : WireLE x₀ x₁) (h₁₂ : WireLE x₁ x₂) (h₂₃ : WireLE x₂ x₃)
    (v₀ : (gs.foldl step x₀).getD out false = true)
    (v₁ : (gs.foldl step x₁).getD out false = false)
    (v₂ : (gs.foldl step x₂).getD out false = true)
    (v₃ : (gs.foldl step x₃).getD out false = false) : False := by
  induction gs generalizing x₀ x₁ x₂ x₃ with
  | nil => exact Bool.false_ne_true (v₁.symm.trans (h₀₁.2 out v₀))
  | cons g gs ih =>
    have tailOps : ∀ a ∈ gs, a.op = .and ∨ a.op = .or ∨ a.op = .not :=
      fun a h => ops a (List.mem_cons_of_mem _ h)
    have tailCount : gs.countP isNot ≤ 1 := by
      rw [List.countP_cons] at few
      omega
    have continueMono (hg : g.op = .and ∨ g.op = .or) : False :=
      ih tailOps tailCount (step_le h₀₁ (readGate_mono h₀₁ hg))
        (step_le h₁₂ (readGate_mono h₁₂ hg)) (step_le h₂₃ (readGate_mono h₂₃ hg)) v₀ v₁ v₂ v₃
    rcases ops g (by simp) with ha | ho | hn
    · exact continueMono (Or.inl ha)
    · exact continueMono (Or.inr ho)
    have zero : gs.countP isNot = 0 := by
      rw [List.countP_cons_of_pos (show isNot g = true by simp [isNot, hn])] at few
      omega
    have mono : ∀ a ∈ gs, a.op = .and ∨ a.op = .or := by
      intro a h
      rcases tailOps a h with ha | ho | hnot
      · exact Or.inl ha
      · exact Or.inr ho
      exact (List.countP_eq_zero.1 zero a h (by simp [isNot, hnot])).elim
    have drop₀₁ : ¬ (readGate x₀ g = true → readGate x₁ g = true) := by
      intro h
      exact Bool.false_ne_true (v₁.symm.trans ((fold_mono gs mono (step_le h₀₁ h)).2 out v₀))
    have drop₂₃ : ¬ (readGate x₂ g = true → readGate x₃ g = true) := by
      intro h
      exact Bool.false_ne_true (v₃.symm.trans ((fold_mono gs mono (step_le h₂₃ h)).2 out v₂))
    have yes₂ : readGate x₂ g = true := by
      cases h : readGate x₂ g with
      | false => simp [h] at drop₂₃
      | true => rfl
    exact drop₀₁ (fun _ => readGate_not h₁₂ hn yes₂)

private def row {n : ℕ} (u : ℕ) (i : Fin n) : Bool := u.testBit i.val

private theorem row_le {n u v : ℕ}
    (h : ∀ i : Fin n, row u i = true → row v i = true) :
    WireLE (List.ofFn (row u : Fin n → Bool)) (List.ofFn (row v : Fin n → Bool)) := by
  refine ⟨by simp, ?_⟩
  intro i hi
  by_cases hn : i < n
  · have left : (List.ofFn (row u : Fin n → Bool)).getD i false = row u ⟨i, hn⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_ofFn]
    have right : (List.ofFn (row v : Fin n → Bool)).getD i false = row v ⟨i, hn⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_ofFn]
    exact right.trans (h _ (left.symm.trans hi))
  · exact (Bool.false_ne_true ((List.getD_eq_default _ _ (by simp; omega)).symm.trans hi)).elim

theorem needs_two {n : ℕ} {T a b c d : ℕ} (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = T.testBit (tableIndex x))
    (ab : ∀ i : Fin n, row a i = true → row b i = true)
    (bc : ∀ i : Fin n, row b i = true → row c i = true)
    (cd : ∀ i : Fin n, row c i = true → row d i = true)
    (va : T.testBit (tableIndex (row a : Fin n → Bool)) = true)
    (vb : T.testBit (tableIndex (row b : Fin n → Bool)) = false)
    (vc : T.testBit (tableIndex (row c : Fin n → Bool)) = true)
    (vd : T.testBit (tableIndex (row d : Fin n → Bool)) = false) : 2 ≤ C.gates.countP isNot := by
  by_contra! few
  exact no_two_falls C.gates (fun g hg => (fits g hg).1) (by omega) C.output
    (row_le ab) (row_le bc) (row_le cd) ((computes _).trans va) ((computes _).trans vb)
    ((computes _).trans vc) ((computes _).trans vd)

end L126597.NotLower

namespace L126597.Leaf8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L126597.NotLower L126597.CircuitMasks

theorem gate_partition (C : Circuit) :
    C.gates.length = C.gates.countP isNot + C.gates.countP nonNot := by
  have parts := List.length_eq_countP_add_countP isNot (l := C.gates)
  have equal : (fun g : Gate => !isNot g) = nonNot := by
    funext g
    cases h : g.op <;> simp [isNot, nonNot, h]
  change C.gates.length = C.gates.countP isNot + C.gates.countP (fun g => !isNot g) at parts
  rwa [equal] at parts

end L126597.Leaf8

namespace L127597

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open L126597.CircuitMasks (nonNot)
open L126597.NotLower (isNot needs_two)

theorem quotient_needs_two (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = quotientTable x) :
    2 ≤ C.gates.countP isNot := by
  exact needs_two (a := 0) (b := 16) (c := 25) (d := 27) C fits computes
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem complement_needs_two (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = !quotientTable x) :
    2 ≤ C.gates.countP isNot := by
  have word : ∀ x : Fin 5 → Bool, (!quotientTable x) = (0x5d7f5572 : Nat).testBit (tableIndex x) := by
    decide +kernel
  exact needs_two (a := 16) (b := 25) (c := 27) (d := 31) C fits
    (fun x => (computes x).trans (word x))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem last_gate_binary (gs : List Gate) (g : Gate) (clean : CleanL 5 (gs ++ [g]))
    (computes : ∀ x : Fin 5 → Bool, vl (gs ++ [g]) x (5 + gs.length) = quotientTable x)
    (budget : (gs ++ [g]).countP isNot ≤ 2) : g.op = .and ∨ g.op = .or := by
  have atEnd : (gs ++ [g])[gs.length]? = some g := by simp
  rcases clean gs.length g atEnd with ⟨notOp, wire, early, reads⟩ | ⟨binary, _⟩
  · have fits : FanInTwo ⟨gs, wire⟩ := fun h hIn =>
      (clean_nok 5 (gs ++ [g]) clean h (List.mem_append_left _ hIn)).1
    have complement (x : Fin 5 → Bool) :
        (⟨gs, wire⟩ : Circuit).eval (List.ofFn x) = !quotientTable x := by
      have earlier : vl (gs ++ [g]) x wire = vl gs x wire := by
        unfold vl
        rw [wiresFrom_append, getD_wiresFrom]
        rw [length_wiresFrom]
        simpa using early
      have value := vl_gate (gs ++ [g]) clean x gs.length g atEnd
      have equal : (!vl gs x wire) = quotientTable x := by
        rw [computes x] at value
        simpa only [notOp, reads, GateOp.eval, List.map_cons, List.map_nil, List.headD_cons,
          earlier] using value.symm
      change vl gs x wire = !quotientTable x
      rw [← equal, Bool.not_not]
    have two := complement_needs_two ⟨gs, wire⟩ fits complement
    change 2 ≤ gs.countP isNot at two
    simp [isNot, notOp] at budget
    omega
  · exact binary

end L127597

namespace L127597.Aig

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open ReaderSupport.Readers
open L126597.CircuitMasks (nonNot)
open L126597.NotLower (isNot)

private def baseOf (address : Nat) : Nat := address / 2
private def signOf (address : Nat) : Bool := address % 2 == 1
private def addressOf (base : Nat) (sign : Bool) : Nat := 2 * base + sign.toNat
private def opposite (address : Nat) : Nat := addressOf (baseOf address) (!signOf address)

@[simp] private theorem base_address (i : Nat) (sign : Bool) : baseOf (addressOf i sign) = i := by
  cases sign <;> simp [baseOf, addressOf, Bool.toNat]
  omega

@[simp] private theorem sign_address (i : Nat) (sign : Bool) : signOf (addressOf i sign) = sign := by
  cases sign <;> simp [signOf, addressOf, Bool.toNat]

private theorem address_split (address : Nat) : addressOf (baseOf address) (signOf address) = address := by
  by_cases one : address % 2 = 1
  · simp [addressOf, baseOf, signOf, one, Bool.toNat]
    omega
  · have zero : address % 2 = 0 := by omega
    simp [addressOf, baseOf, signOf, zero, Bool.toNat]
    omega

@[simp] private theorem base_opposite (address : Nat) : baseOf (opposite address) = baseOf address := by
  simp [opposite]

@[simp] private theorem sign_opposite (address : Nat) : signOf (opposite address) = !signOf address := by
  simp [opposite]

private theorem physical_address (phases address : Nat) (isOr : Bool) :
    physical phases address isOr =
      addressOf (baseOf address) (signOf address ^^ isOr ^^ phaseAt phases (baseOf address)) := rfl

@[simp] private theorem physical_base (phases address : Nat) (isOr : Bool) :
    baseOf (physical phases address isOr) = baseOf address := by simp [physical_address]

@[simp] private theorem physical_sign (phases address : Nat) (isOr : Bool) :
    signOf (physical phases address isOr) =
      (signOf address ^^ isOr ^^ phaseAt phases (baseOf address)) := by simp [physical_address]

private theorem physical_involutive (phases address : Nat) (isOr : Bool) :
    physical phases (physical phases address isOr) isOr = address := by
  calc
    _ = addressOf (baseOf address) (signOf address) := by
      rw [physical_address, physical_base, physical_sign]
      cases isOr <;> cases signOf address <;> cases phaseAt phases (baseOf address) <;> rfl
    _ = address := address_split address

private def physicalValue (wires : List Bool) (phases address : Nat) : Bool :=
  readLiteral wires (physical phases address false)

private theorem read_reoriented (wires : List Bool) (phases address : Nat) (isOr : Bool) :
    readLiteral wires (physical phases address isOr) = (physicalValue wires phases address ^^ isOr) := by
  change (wires.getD (baseOf (physical phases address isOr)) false ^^ signOf (physical phases address isOr)) =
    ((wires.getD (baseOf (physical phases address false)) false ^^ signOf (physical phases address false)) ^^ isOr)
  simp only [physical_base, physical_sign]
  cases isOr <;> cases signOf address <;> cases phaseAt phases (baseOf address) <;>
    cases wires.getD (baseOf address) false <;> rfl

private theorem opposite_value (wires : List Bool) (phases address : Nat) :
    physicalValue wires phases (opposite address) = !physicalValue wires phases address := by
  simp only [physicalValue, readLiteral]
  change (wires.getD (baseOf (physical phases (opposite address) false)) false ^^
    signOf (physical phases (opposite address) false)) =
    !(wires.getD (baseOf (physical phases address false)) false ^^
    signOf (physical phases address false))
  simp only [physical_base, physical_sign, base_opposite, sign_opposite]
  cases signOf address <;> cases phaseAt phases (baseOf address) <;>
    cases wires.getD (baseOf address) false <;> rfl

private def addPhase (phases i : Nat) (isOr : Bool) : Nat :=
  phases ||| (if isOr then 2 ^ i else 0)

private theorem add_phase_bound {phases i : Nat} (bound : phases < 2 ^ i) (isOr : Bool) :
    addPhase phases i isOr < 2 ^ (i + 1) := by
  have next : 2 ^ i < 2 ^ (i + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega
  apply Nat.or_lt_two_pow (bound.trans next)
  cases isOr <;> simp [next]

private theorem add_phase_earlier (phases i base : Nat) (isOr : Bool) (earlier : base < 5 + i) :
    phaseAt (addPhase phases i isOr) base = phaseAt phases base := by
  have unequal : 5 ≤ base → i ≠ base - 5 := by omega
  by_cases raw : base < 5
  · simp [phaseAt, show ¬5 ≤ base by omega]
  · have high : 5 ≤ base := by omega
    cases isOr <;> simp [phaseAt, addPhase, high, Nat.testBit_two_pow_of_ne (unequal high)]

private theorem add_phase_here {phases i : Nat} (bound : phases < 2 ^ i) (isOr : Bool) :
    phaseAt (addPhase phases i isOr) (5 + i) = isOr := by
  have minus : 5 + i - 5 = i := by omega
  have raw : 5 ≤ 5 + i := by omega
  cases isOr <;> simp [phaseAt, addPhase, minus, raw, Nat.testBit_lt_two_pow bound]

private theorem aigSignals_append (nodes : List (Nat × Nat)) (gate : Nat × Nat) (x : Fin 5 → Bool) :
    aigSignals (nodes ++ [gate]) x = stepAig (aigSignals nodes x) gate := by
  simp [aigSignals, List.foldl_append]

private theorem signal_length_aux (nodes : List (Nat × Nat)) (init : List Bool) :
    (nodes.foldl stepAig init).length = init.length + nodes.length := by
  induction nodes generalizing init with
  | nil => simp
  | cons gate nodes ih => simp [ih, stepAig]; omega

private theorem aigSignals_length (nodes : List (Nat × Nat)) (x : Fin 5 → Bool) :
    (aigSignals nodes x).length = 5 + nodes.length := by
  simp [aigSignals, signal_length_aux]

private theorem value_push_old (nodes : List (Nat × Nat)) (gate : Nat × Nat) (x : Fin 5 → Bool)
    (phases address : Nat) (isOr : Bool) (earlier : baseOf address < 5 + nodes.length) :
    physicalValue (aigSignals (nodes ++ [gate]) x) (addPhase phases nodes.length isOr) address =
      physicalValue (aigSignals nodes x) phases address := by
  have bound : baseOf address < (aigSignals nodes x).length := by rwa [aigSignals_length]
  let phases' := addPhase phases nodes.length isOr
  change ((aigSignals (nodes ++ [gate]) x).getD (baseOf (physical phases' address false)) false ^^
    signOf (physical phases' address false)) =
    ((aigSignals nodes x).getD (baseOf (physical phases address false)) false ^^
      signOf (physical phases address false))
  dsimp only [phases']
  simp only [physical_base, physical_sign, add_phase_earlier _ _ _ _ earlier]
  rw [aigSignals_append]
  unfold stepAig
  rw [List.getD_append _ _ _ _ bound]

private def sortedOperands (left right : Nat) : Nat × Nat :=
  if baseOf left < baseOf right then (left, right) else (right, left)

private theorem sorted_order (left right : Nat) (distinct : baseOf left ≠ baseOf right) :
    baseOf (sortedOperands left right).1 < baseOf (sortedOperands left right).2 := by
  unfold sortedOperands
  split <;> simp_all
  omega

private theorem sorted_preserves (left right : Nat) (valid : Nat → Prop)
    (haveLeft : valid left) (haveRight : valid right) :
    valid (sortedOperands left right).1 ∧ valid (sortedOperands left right).2 := by
  unfold sortedOperands
  split <;> exact ⟨by assumption, by assumption⟩

private theorem sorted_eval (wires : List Bool) (left right : Nat) :
    (readLiteral wires (sortedOperands left right).1 && readLiteral wires (sortedOperands left right).2) =
      (readLiteral wires left && readLiteral wires right) := by
  unfold sortedOperands
  split
  · rfl
  · exact Bool.and_comm _ _

private theorem physical_phase_input (phases address : Nat) (isOr : Bool) :
    physical phases (addressOf address false) isOr = addressOf address (isOr ^^ phaseAt phases address) := by
  simp [physical_address]

private theorem read_appended (wires : List Bool) (next sign : Bool) :
    readLiteral (wires ++ [next]) (addressOf wires.length sign) = (next ^^ sign) := by
  change ((wires ++ [next]).getD (baseOf (addressOf wires.length sign)) false ^^
    signOf (addressOf wires.length sign)) = _
  simp

private def ordinaryBinary (isOr a b : Bool) : Bool := if isOr then a || b else a && b

private theorem value_push_new (nodes : List (Nat × Nat)) (x : Fin 5 → Bool)
    (phases left right : Nat) (isOr : Bool) (bound : phases < 2 ^ nodes.length) :
    let gate := sortedOperands (physical phases left isOr) (physical phases right isOr)
    physicalValue (aigSignals (nodes ++ [gate]) x) (addPhase phases nodes.length isOr)
      (addressOf (5 + nodes.length) false) =
      ordinaryBinary isOr (physicalValue (aigSignals nodes x) phases left)
        (physicalValue (aigSignals nodes x) phases right) := by
  dsimp only
  unfold physicalValue
  rw [physical_phase_input, add_phase_here bound, Bool.false_xor, aigSignals_append]
  conv_lhs => arg 2; rw [← aigSignals_length nodes x]
  unfold stepAig
  rw [read_appended, sorted_eval, read_reoriented, read_reoriented]
  change (((physicalValue (aigSignals nodes x) phases left ^^ isOr) &&
    (physicalValue (aigSignals nodes x) phases right ^^ isOr)) ^^ isOr) =
      ordinaryBinary isOr (physicalValue (aigSignals nodes x) phases left)
        (physicalValue (aigSignals nodes x) phases right)
  cases isOr <;> cases physicalValue (aigSignals nodes x) phases left <;>
    cases physicalValue (aigSignals nodes x) phases right <;> rfl

private theorem equal_address_of_equal_bits {a b : Nat}
    (base : baseOf a = baseOf b) (sign : signOf a = signOf b) : a = b := by
  calc
    a = addressOf (baseOf a) (signOf a) := (address_split a).symm
    _ = addressOf (baseOf b) (signOf b) := by rw [base, sign]
    _ = b := address_split b

private theorem opposite_address_of_different_bits {a b : Nat}
    (base : baseOf a = baseOf b) (sign : signOf a ≠ signOf b) : opposite a = b := by
  apply equal_address_of_equal_bits ((base_opposite a).trans base)
  rw [sign_opposite]
  cases ha : signOf a <;> cases hb : signOf b <;> simp_all

private def f0 : (Fin 5 → Bool) → Bool := quotientTable

private theorem f0_varies : ∃ x y : Fin 5 → Bool, f0 x ≠ f0 y :=
  ⟨fun _ => false, fun i => (1 : Nat).testBit i.val, by decide⟩

private structure Stage where
  nodes : List (Nat × Nat)
  phases : Nat
  wires : List Nat

private def Stage.wire (s : Stage) (i : Nat) : Nat := s.wires.getD i 0

private def Stage.value (s : Stage) (x : Fin 5 → Bool) (i : Nat) : Bool :=
  physicalValue (aigSignals s.nodes x) s.phases (s.wire i)

private def Stage.appendNot (s : Stage) (input : Nat) : Stage :=
  ⟨s.nodes, s.phases, s.wires ++ [opposite (s.wire input)]⟩

private def Stage.inputsOf (s : Stage) (isOr : Bool) (left right : Nat) : Nat × Nat :=
  sortedOperands (physical s.phases (s.wire left) isOr) (physical s.phases (s.wire right) isOr)

private def Stage.appendBinary (s : Stage) (isOr : Bool) (left right : Nat) : Stage :=
  ⟨s.nodes ++ [s.inputsOf isOr left right], addPhase s.phases s.nodes.length isOr,
    s.wires ++ [addressOf (5 + s.nodes.length) false]⟩

private structure Tracks (gs : List Gate) (processed : Nat) (s : Stage) : Prop where
  size : s.wires.length = 5 + processed
  binaryCount : s.nodes.length = (gs.take processed).countP nonNot
  notCount : s.wires.countP signOf = (gs.take processed).countP isNot
  phaseRange : s.phases < 2 ^ s.nodes.length
  ordered : ∀ j (pair : Nat × Nat), s.nodes[j]? = some pair →
    baseOf pair.1 < baseOf pair.2 ∧ baseOf pair.2 < 5 + j
  raw : ∀ i < 5, s.wire i = addressOf i false
  bound : ∀ i < 5 + processed, baseOf (s.wire i) < 5 + s.nodes.length
  direct : ∀ w < 5 + s.nodes.length, ∃ i < 5 + processed, s.wire i = addressOf w false
  eval : ∀ i < 5 + processed, ∀ x, s.value x i = vl gs x i
  operands : ∀ j (pair : Nat × Nat), s.nodes[j]? = some pair →
    physical s.phases pair.1 (phaseAt s.phases (5 + j)) ∈ s.wires ∧
    physical s.phases pair.2 (phaseAt s.phases (5 + j)) ∈ s.wires

private def initial : Stage := ⟨[], 0, [0, 2, 4, 6, 8]⟩

private theorem initial_raw (i : Nat) (raw : i < 5) : initial.wire i = addressOf i false := by
  interval_cases i <;> rfl

private theorem initial_eval (gs : List Gate) (i : Nat) (raw : i < 5) (x : Fin 5 → Bool) :
    initial.value x i = vl gs x i := by
  rw [vl_input _ _ _ raw]
  change physicalValue (List.ofFn x) 0 (initial.wire i) = x ⟨i, raw⟩
  rw [initial_raw _ raw]
  unfold physicalValue
  rw [physical_phase_input]
  have phase : phaseAt 0 i = false := by simp [phaseAt]
  rw [phase, Bool.false_xor]
  change ((List.ofFn x).getD (baseOf (addressOf i false)) false ^^ signOf (addressOf i false)) = _
  simp only [base_address, sign_address, Bool.xor_false]
  rw [List.getD_eq_getElem _ _ (by simpa using raw), List.getElem_ofFn]

private theorem initial_tracks (gs : List Gate) : Tracks gs 0 initial where
  size := rfl
  binaryCount := rfl
  notCount := rfl
  phaseRange := by decide
  ordered := by simp [initial]
  raw := initial_raw
  bound := fun i h => by rw [initial_raw i (by simpa using h), base_address]; exact h
  direct := fun w h => ⟨w, by simpa [initial] using h, initial_raw w h⟩
  eval := fun i h => initial_eval gs i (by simpa using h)
  operands := by simp [initial]

private theorem take_next {gs : List Gate} {j : Nat} {g : Gate} (next : gs[j]? = some g) :
    gs.take (j + 1) = gs.take j ++ [g] := by
  rw [List.take_add_one, next]
  rfl

private theorem wire_append_old (s : Stage) (nodes : List (Nat × Nat)) (phases value i : Nat)
    (prior : i < s.wires.length) : (Stage.mk nodes phases (s.wires ++ [value])).wire i = s.wire i := by
  exact List.getD_append _ _ _ _ prior

private theorem wire_append_last (s : Stage) (nodes : List (Nat × Nat)) (phases value : Nat) :
    (Stage.mk nodes phases (s.wires ++ [value])).wire s.wires.length = value := by
  simp [Stage.wire]

private theorem some_wire_mem {s : Stage} {i : Nat} (existsWire : i < s.wires.length) :
    s.wire i ∈ s.wires := by
  rw [Stage.wire, List.getD_eq_getElem _ _ existsWire]
  exact List.getElem_mem _

private theorem append_not_tracks {gs : List Gate} {out j input : Nat} {s : Stage} {g : Gate}
    (least : Least 5 f0 gs out) (tracks : Tracks gs j s) (next : gs[j]? = some g)
    (op : g.op = .not) (ins : g.inputs = [input]) (before : input < 5 + j) :
    Tracks gs (j + 1) (s.appendNot input) := by
  have inputBase := tracks.bound input before
  have positive : signOf (s.wire input) = false := by
    cases neg : signOf (s.wire input)
    · rfl
    obtain ⟨earlier, earlierBound, sameBase⟩ := tracks.direct _ inputBase
    exfalso
    apply least.no_alias f0_varies j (List.getElem?_eq_some_iff.mp next).1 earlier earlierBound
    have same : opposite (s.wire input) = s.wire earlier := by simp [opposite, neg, sameBase]
    intro x
    rw [vl_not gs least.hcl x j g next input op ins, ← tracks.eval input before x,
      ← tracks.eval earlier earlierBound x]
    unfold Stage.value
    rw [← same, opposite_value]
  have old (i : Nat) (prior : i < 5 + j) : (s.appendNot input).wire i = s.wire i :=
    wire_append_old _ _ _ _ _ (by rwa [tracks.size])
  have new : (s.appendNot input).wire (5 + j) = opposite (s.wire input) := by
    rw [← tracks.size]
    exact wire_append_last _ _ _ _
  refine {
    size := ?_
    binaryCount := ?_
    notCount := ?_
    phaseRange := tracks.phaseRange
    ordered := tracks.ordered
    raw := ?_
    bound := ?_
    direct := ?_
    eval := ?_
    operands := ?_ }
  · simp [Stage.appendNot, tracks.size, Nat.add_assoc]
  · simp [Stage.appendNot, take_next next, tracks.binaryCount, nonNot, op]
  · simp [Stage.appendNot, take_next next, tracks.notCount, isNot, op, positive]
  · intro i raw
    rw [old i (by omega), tracks.raw i raw]
  · intro i valid
    by_cases prior : i < 5 + j
    · rw [old i prior]
      exact tracks.bound i prior
    · have last : i = 5 + j := by omega
      rw [last, new, base_opposite]
      exact inputBase
  · intro w valid
    obtain ⟨i, prior, eq⟩ := tracks.direct w valid
    exact ⟨i, by omega, (old i prior).trans eq⟩
  · intro i valid x
    by_cases prior : i < 5 + j
    · change physicalValue (aigSignals s.nodes x) s.phases ((s.appendNot input).wire i) = vl gs x i
      rw [old i prior]
      exact tracks.eval i prior x
    · have last : i = 5 + j := by omega
      subst i
      rw [Stage.value, new]
      change physicalValue (aigSignals s.nodes x) s.phases (opposite (s.wire input)) = _
      rw [opposite_value, ← Stage.value, tracks.eval input before x, vl_not gs least.hcl x j g next input op ins]
  · intro i p pair
    obtain ⟨hl, hr⟩ := tracks.operands i p pair
    exact ⟨List.mem_append_left _ hl, List.mem_append_left _ hr⟩
private theorem physical_add_phase (phases i address : Nat) (newMode oldMode : Bool)
    (bound : baseOf address < 5 + i) :
    physical (addPhase phases i newMode) address oldMode = physical phases address oldMode := by
  simp only [physical_address, add_phase_earlier phases i (baseOf address) newMode bound]

private theorem binary_value {gs : List Gate} {j a b : Nat} {g : Gate} {isOr : Bool}
    (clean : CleanL 5 gs) (next : gs[j]? = some g) (x : Fin 5 → Bool)
    (op : g.op = if isOr then .or else .and) (ins : g.inputs = [a, b]) :
    vl gs x (5 + j) = ordinaryBinary isOr (vl gs x a) (vl gs x b) := by
  rw [vl_gate gs clean x j g next, op, ins]
  cases isOr <;> simp [GateOp.eval, ordinaryBinary]

private theorem binary_distinct {gs : List Gate} {out j a b : Nat} {s : Stage} {g : Gate} {isOr : Bool}
    (least : Least 5 f0 gs out) (tracks : Tracks gs j s) (next : gs[j]? = some g)
    (op : g.op = if isOr then .or else .and) (ins : g.inputs = [a, b])
    (earlierA : a < 5 + j) (earlierB : b < 5 + j) : baseOf (s.wire a) ≠ baseOf (s.wire b) := by
  intro sameBase
  have live := (List.getElem?_eq_some_iff.mp next).1
  by_cases sameSign : signOf (s.wire a) = signOf (s.wire b)
  · have sameWire := equal_address_of_equal_bits sameBase sameSign
    apply least.no_alias f0_varies j live a earlierA
    intro x
    have sameValue : vl gs x b = vl gs x a := by
      rw [← tracks.eval b earlierB x, ← tracks.eval a earlierA x, Stage.value, Stage.value, sameWire]
    rw [binary_value least.hcl next x op ins, sameValue]
    cases isOr <;> simp [ordinaryBinary]
  · have oppositeWire := opposite_address_of_different_bits sameBase sameSign
    apply least.no_const f0_varies j live isOr
    intro x
    have oppositeValue : vl gs x b = !vl gs x a := by
      rw [← tracks.eval b earlierB x, ← tracks.eval a earlierA x, Stage.value, Stage.value,
        ← oppositeWire, opposite_value]
    rw [binary_value least.hcl next x op ins, oppositeValue]
    cases isOr <;> cases vl gs x a <;> rfl

private theorem append_binary_tracks {gs : List Gate} {out j a b : Nat} {s : Stage} {g : Gate}
    {isOr : Bool} (least : Least 5 f0 gs out) (tracks : Tracks gs j s) (next : gs[j]? = some g)
    (op : g.op = if isOr then .or else .and) (ins : g.inputs = [a, b])
    (earlierA : a < 5 + j) (earlierB : b < 5 + j) :
    Tracks gs (j + 1) (s.appendBinary isOr a b) := by
  let pair := s.inputsOf isOr a b
  let t := s.appendBinary isOr a b
  let nextAddress := addressOf (5 + s.nodes.length) false
  change Tracks gs (j + 1) t
  have leftBound := tracks.bound a earlierA
  have rightBound := tracks.bound b earlierB
  have length : t.nodes.length = s.nodes.length + 1 := by simp [t, Stage.appendBinary]
  have old (i : Nat) (prior : i < 5 + j) : t.wire i = s.wire i :=
    wire_append_old _ _ _ _ _ (by rwa [tracks.size])
  have new : t.wire (5 + j) = nextAddress := by
    rw [← tracks.size]
    exact wire_append_last _ _ _ _
  have oldNode (k : Nat) (prior : k < s.nodes.length) : t.nodes[k]? = s.nodes[k]? := by
    exact List.getElem?_append_left prior
  have newNode : t.nodes[s.nodes.length]? = some pair := by
    simp [t, Stage.appendBinary, pair]
  have nodeCases (k : Nat) (p : Nat × Nat) (hk : t.nodes[k]? = some p) :
      (k < s.nodes.length ∧ s.nodes[k]? = some p) ∨ (k = s.nodes.length ∧ p = pair) := by
    by_cases prior : k < s.nodes.length
    · exact Or.inl ⟨prior, (oldNode k prior).symm.trans hk⟩
    · have valid := (List.getElem?_eq_some_iff.mp hk).1
      have last : k = s.nodes.length := by omega
      subst k
      exact Or.inr ⟨rfl, Option.some.inj (hk.symm.trans newNode)⟩
  refine {
    size := ?_
    binaryCount := ?_
    notCount := ?_
    phaseRange := ?_
    ordered := ?_
    raw := ?_
    bound := ?_
    direct := ?_
    eval := ?_
    operands := ?_ }
  · simp [t, Stage.appendBinary, tracks.size, Nat.add_assoc]
  · cases isOr <;> simp [length, tracks.binaryCount, take_next next, nonNot, op]
  · cases isOr <;> simp [t, Stage.appendBinary, tracks.notCount, take_next next, isNot, op]
  · rw [length]
    exact add_phase_bound tracks.phaseRange isOr
  · intro k p present
    rcases nodeCases k p present with ⟨_, previous⟩ | ⟨rfl, rfl⟩
    · exact tracks.ordered k p previous
    unfold pair Stage.inputsOf
    refine ⟨sorted_order _ _ (by simpa using binary_distinct least tracks next op ins earlierA earlierB), ?_⟩
    exact (sorted_preserves _ _ (fun v => baseOf v < 5 + s.nodes.length)
      (by simpa using leftBound) (by simpa using rightBound)).2
  · intro i raw
    rw [old i (by omega), tracks.raw i raw]
  · intro i existsWire
    by_cases prior : i < 5 + j
    · rw [old i prior, length]
      have shape := tracks.bound i prior
      omega
    · have last : i = 5 + j := by omega
      rw [last, new, length]
      simp [nextAddress]
  · intro wire existsWire
    by_cases prior : wire < 5 + s.nodes.length
    · obtain ⟨i, previous, eq⟩ := tracks.direct wire prior
      exact ⟨i, by omega, (old i previous).trans eq⟩
    · have last : wire = 5 + s.nodes.length := by omega
      exact ⟨5 + j, by omega, by rwa [last]⟩
  · intro i existsWire x
    by_cases prior : i < 5 + j
    · change physicalValue (aigSignals (s.nodes ++ [pair]) x) (addPhase s.phases s.nodes.length isOr)
        (t.wire i) = vl gs x i
      rw [old i prior, value_push_old _ _ _ _ _ _ (tracks.bound i prior)]
      exact tracks.eval i prior x
    · have last : i = 5 + j := by omega
      subst i
      change physicalValue (aigSignals (s.nodes ++ [pair]) x) (addPhase s.phases s.nodes.length isOr)
        (t.wire (5 + j)) = vl gs x (5 + j)
      have value := value_push_new s.nodes x s.phases (s.wire a) (s.wire b) isOr tracks.phaseRange
      change physicalValue (aigSignals (s.nodes ++ [pair]) x) (addPhase s.phases s.nodes.length isOr)
        nextAddress = ordinaryBinary isOr (s.value x a) (s.value x b) at value
      rw [new, value, tracks.eval a earlierA x, tracks.eval b earlierB x, binary_value least.hcl next x op ins]
  · intro k p present
    change physical (addPhase s.phases s.nodes.length isOr) p.1
        (phaseAt (addPhase s.phases s.nodes.length isOr) (5 + k)) ∈ s.wires ++ [nextAddress] ∧
      physical (addPhase s.phases s.nodes.length isOr) p.2
        (phaseAt (addPhase s.phases s.nodes.length isOr) (5 + k)) ∈ s.wires ++ [nextAddress]
    rcases nodeCases k p present with ⟨prior, previous⟩ | ⟨rfl, rfl⟩
    · have earlier : 5 + k < 5 + s.nodes.length := by omega
      rw [add_phase_earlier _ _ _ _ earlier]
      obtain ⟨o₁, o₂⟩ := tracks.ordered k p previous
      rw [physical_add_phase _ _ p.1 _ _ (by omega), physical_add_phase _ _ p.2 _ _ (by omega)]
      obtain ⟨left, right⟩ := tracks.operands k p previous
      exact ⟨List.mem_append_left _ left, List.mem_append_left _ right⟩
    · rw [add_phase_here tracks.phaseRange]
      have left : physical s.phases (physical s.phases (s.wire a) isOr) isOr ∈ s.wires := by
        rw [physical_involutive]
        exact some_wire_mem (by rwa [tracks.size])
      have right : physical s.phases (physical s.phases (s.wire b) isOr) isOr ∈ s.wires := by
        rw [physical_involutive]
        exact some_wire_mem (by rwa [tracks.size])
      have stable (wire : Nat) (h : baseOf wire < 5 + s.nodes.length)
          (read : physical s.phases wire isOr ∈ s.wires) :
          physical (addPhase s.phases s.nodes.length isOr) wire isOr ∈ s.wires ++ [nextAddress] := by
        rw [physical_add_phase _ _ _ _ _ h]
        exact List.mem_append_left _ read
      exact sorted_preserves (physical s.phases (s.wire a) isOr) (physical s.phases (s.wire b) isOr)
        (fun w => physical (addPhase s.phases s.nodes.length isOr) w isOr ∈ s.wires ++ [nextAddress])
        (stable _ (by simpa using leftBound) left)
        (stable _ (by simpa using rightBound) right)
private theorem tracks_exists {gs : List Gate} {out : Nat} (least : Least 5 f0 gs out) :
    ∀ j ≤ gs.length, ∃ s, Tracks gs j s := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨_, initial_tracks gs⟩
  | succ j ih =>
    intro remaining
    obtain ⟨s, tracks⟩ := ih (by omega)
    have present : j < gs.length := by omega
    let g := gs[j]
    have next : gs[j]? = some g := List.getElem?_eq_getElem present
    rcases least.hcl j g next with ⟨op, input, before, ins⟩ | ⟨op | op, a, b, beforeA, beforeB, ins⟩
    · exact ⟨_, append_not_tracks least tracks next op ins before⟩
    · exact ⟨_, append_binary_tracks (isOr := false) least tracks next op ins beforeA beforeB⟩
    · exact ⟨_, append_binary_tracks (isOr := true) least tracks next op ins beforeA beforeB⟩

private theorem final_tracks {pre : List Gate} {last : Gate}
    (least : Least 5 f0 (pre ++ [last]) (5 + pre.length))
    (notBudget : (pre ++ [last]).countP isNot ≤ 2) :
    ∃ s, Tracks (pre ++ [last]) (pre.length + 1) s ∧
      s.wire (5 + pre.length) = addressOf (4 + s.nodes.length) false := by
  obtain ⟨s, tracks⟩ := tracks_exists least pre.length (by simp)
  have next : (pre ++ [last])[pre.length]? = some last := by simp
  have finish (isOr : Bool) (op : last.op = if isOr then .or else .and)
      (a b : Nat) (beforeA : a < 5 + pre.length) (beforeB : b < 5 + pre.length)
      (ins : last.inputs = [a, b]) :
      ∃ t, Tracks (pre ++ [last]) (pre.length + 1) t ∧
        t.wire (5 + pre.length) = addressOf (4 + t.nodes.length) false := by
    refine ⟨s.appendBinary isOr a b, append_binary_tracks least tracks next op ins beforeA beforeB, ?_⟩
    have new := wire_append_last s (s.nodes ++ [s.inputsOf isOr a b])
      (addPhase s.phases s.nodes.length isOr) (addressOf (5 + s.nodes.length) false)
    rw [tracks.size] at new
    have index : 4 + (s.nodes.length + 1) = 5 + s.nodes.length := by omega
    simpa only [Stage.appendBinary, List.length_append, List.length_singleton, index] using new
  rcases least.hcl pre.length last next with ⟨op, _, _, _⟩ | ⟨op | op, a, b, beforeA, beforeB, ins⟩
  · rcases L127597.last_gate_binary pre last least.hcl least.hev notBudget with h | h <;> simp_all
  · exact finish false op a b beforeA beforeB ins
  · exact finish true op a b beforeA beforeB ins

private def markInverse (bits address : Nat) : Nat :=
  if signOf address then bits ||| (1 <<< baseOf address) else bits

private def InversesPresent (wires : List Nat) (bits : Nat) : Prop :=
  ∀ b, bits.testBit b = true → addressOf b true ∈ wires

private theorem mark_preserves {wires : List Nat} {bits address : Nat}
    (old : InversesPresent wires bits) (existsWire : address ∈ wires) :
    InversesPresent wires (markInverse bits address) := by
  intro b marked
  unfold markInverse at marked
  by_cases negative : signOf address = true
  · rw [ite_eq_left negative, Nat.testBit_or] at marked
    rcases Bool.or_eq_true_iff.mp marked with prev | now
    · exact old b prev
    have eq : baseOf address = b := by simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using now
    have addressEq : addressOf b true = address := by
      calc
        _ = addressOf (baseOf address) (signOf address) := by rw [eq, negative]
        _ = _ := address_split address
    rwa [addressEq]
  · rw [ite_eq_right negative] at marked
    exact old b marked

private def markAtGate (phases bits : Nat) : (Nat × Nat) × Nat → Nat
  | ((left, right), index) =>
    let isOr := phases.testBit index
    markInverse (markInverse bits (physical phases left isOr)) (physical phases right isOr)

private theorem phase_index (phases i : Nat) : phaseAt phases (5 + i) = phases.testBit i := by
  simp [phaseAt, show 5 ≤ 5 + i by omega, show 5 + i - 5 = i by omega]

private theorem fold_marks_preserves {wires : List Nat} (phases : Nat)
    (gates : List ((Nat × Nat) × Nat)) (bits : Nat) (old : InversesPresent wires bits)
    (uses : ∀ g ∈ gates, physical phases g.1.1 (phases.testBit g.2) ∈ wires ∧
      physical phases g.1.2 (phases.testBit g.2) ∈ wires) :
    InversesPresent wires (gates.foldl (markAtGate phases) bits) := by
  induction gates generalizing bits with
  | nil => exact old
  | cons gate rest ih =>
    obtain ⟨left, right⟩ := uses gate (by simp)
    exact ih _ (mark_preserves (mark_preserves old left) right)
      (fun g hg => uses g (List.mem_cons_of_mem _ hg))

private theorem inverted_backed {gs : List Gate} {j : Nat} {s : Stage} (tracks : Tracks gs j s)
    (flip : Bool) (existsOutput : output ⟨flip, s.nodes⟩ s.phases ∈ s.wires) :
    InversesPresent s.wires (inverted ⟨flip, s.nodes⟩ s.phases) := by
  have seed : InversesPresent s.wires 0 := by simp [InversesPresent]
  have uses (g : (Nat × Nat) × Nat) (hg : g ∈ s.nodes.zipIdx) :
      physical s.phases g.1.1 (s.phases.testBit g.2) ∈ s.wires ∧
      physical s.phases g.1.2 (s.phases.testBit g.2) ∈ s.wires := by
    rw [← phase_index]
    exact tracks.operands g.2 g.1 (List.mem_zipIdx_iff_getElem?.mp hg)
  exact fold_marks_preserves s.phases s.nodes.zipIdx _ (mark_preserves seed existsOutput) uses

private theorem invert_budget {wires : List Nat} {bits : Nat}
    (backed : InversesPresent wires bits) (count : wires.countP signOf ≤ 2) :
    ((List.range 13).filter bits.testBit).length ≤ 2 := by
  let needed := (List.range 13).filter bits.testBit
  let sources := (wires.filter signOf).toFinset
  have covered : needed.toFinset ⊆ sources.image baseOf := by
    intro n hn
    have present := List.mem_toFinset.mp hn
    have neg := backed n (List.mem_filter.mp present).2
    exact Finset.mem_image.mpr ⟨addressOf n true,
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨neg, by simp⟩), by simp⟩
  have length : needed.toFinset.card = needed.length :=
    List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  have upper : sources.card ≤ 2 := by
    calc
      sources.card ≤ (wires.filter signOf).length := List.toFinset_card_le (wires.filter signOf)
      _ = wires.countP signOf := List.countP_eq_length_filter.symm
      _ ≤ 2 := count
  rw [← length]
  exact (Finset.card_le_card covered).trans (Finset.card_image_le.trans upper)

private theorem stage_of_minimum {C : Circuit} (least : Least 5 f0 C.gates C.output)
    (size : C.gates.length = 10) (last : C.output = 14) (notBudget : C.gates.countP isNot ≤ 2) :
    ∃ s, Tracks C.gates C.gates.length s ∧
      s.wire C.output = addressOf (4 + s.nodes.length) false := by
  have nonempty : C.gates ≠ [] := by intro h; simp [h] at size
  let pre := C.gates.dropLast
  let g := C.gates.getLast nonempty
  have total : pre ++ [g] = C.gates := List.dropLast_concat_getLast nonempty
  have length : C.gates.length = pre.length + 1 := by simp [← total]
  have outEq : C.output = 5 + pre.length := by omega
  have preLeast : Least 5 f0 (pre ++ [g]) (5 + pre.length) := by
    simpa only [total, ← outEq] using least
  obtain ⟨s, tracks, eq⟩ := final_tracks preLeast (total ▸ notBudget)
  exact ⟨s, by simpa only [total, ← length] using tracks, outEq ▸ eq⟩

private theorem assemble_admissible {C : Circuit} {s : Stage} (least : Least 5 f0 C.gates C.output)
    (size : C.gates.length = 10) (last : C.output = 14)
    (counts : C.gates.countP nonNot = 8 ∧ C.gates.countP isNot = 2)
    (tracks : Tracks C.gates C.gates.length s)
    (address : s.wire C.output = addressOf (4 + s.nodes.length) false) :
    let p : Projection := ⟨phaseAt s.phases 12, s.nodes⟩
    Admissible p s.phases ∧ output p s.phases = s.wire C.output := by
  obtain ⟨binaryCount, notCount⟩ := counts
  have length : s.nodes.length = 8 := by simpa using tracks.binaryCount.trans (by simpa using binaryCount)
  have inversions : s.wires.countP signOf = 2 := by simpa using tracks.notCount.trans (by simpa using notCount)
  let p : Projection := ⟨phaseAt s.phases 12, s.nodes⟩
  have resultAddress : output p s.phases = s.wire C.output := by
    rw [address, length]
    change physical s.phases (addressOf 12 (phaseAt s.phases 12)) false = addressOf 12 false
    rw [physical_address, base_address, sign_address]
    cases phaseAt s.phases 12 <;> rfl
  have existsOutput : output p s.phases ∈ s.wires := by
    rw [resultAddress]
    apply some_wire_mem
    rw [tracks.size, size, last]
    decide
  have correct (x : Fin 5 → Bool) : evalAig p x = s.value x C.output := by
    unfold evalAig Stage.value physicalValue
    rw [← resultAddress]
    change readLiteral (aigSignals s.nodes x) (2 * (4 + s.nodes.length) + p.flip.toNat) =
      readLiteral (aigSignals s.nodes x) (physical s.phases (physical s.phases (24 + p.flip.toNat) false) false)
    rw [physical_involutive, length]
  refine ⟨⟨length, ?_, ?_, invert_budget (inverted_backed tracks p.flip existsOutput) (by omega), ?_⟩,
    resultAddress⟩
  · intro j a b gate
    exact tracks.ordered j (a, b) gate
  · simpa [length] using tracks.phaseRange
  · intro x
    rw [correct, tracks.eval C.output (by omega : C.output < 5 + C.gates.length) x]
    exact least.hev x

theorem admissible_of_minimum {C : Circuit} (least : Least 5 quotientTable C.gates C.output)
    (size : C.gates.length = 10) (last : C.output = 14)
    (counts : C.gates.countP nonNot = 8 ∧ C.gates.countP isNot = 2) :
    ∃ (p : Projection) (phases : Nat), Admissible p phases ∧ (output p phases) % 2 = 0 := by
  have notBudget : C.gates.countP isNot ≤ 2 := counts.2.le
  obtain ⟨s, tracks, address⟩ := stage_of_minimum least size last notBudget
  obtain ⟨valid, eq⟩ := assemble_admissible least size last counts tracks address
  refine ⟨⟨phaseAt s.phases 12, s.nodes⟩, s.phases, valid, ?_⟩
  rw [eq, address]
  simp [addressOf]

end L127597.Aig

namespace L127597.Aig

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open ReaderSupport.Readers
open L126597.CircuitMasks (nonNot)

theorem signed_stage_of_least {C : Circuit} (least : Least 5 quotientTable C.gates C.output) :
    ∃ (nodes : List (Nat × Nat)) (code : Nat),
      nodes.length = C.gates.countP nonNot ∧ Fixed597.Lift.ordered 5 nodes ∧
      code < 2 * (6 + nodes.length) ∧
      ∀ x : Fin 5 → Bool,
        Fixed597.Lift.readCode (Fixed597.Lift.wires nodes (List.ofFn x)) code = quotientTable x := by
  obtain ⟨stage, track⟩ := tracks_exists least C.gates.length (by omega)
  have outputIsWire : C.output < 5 + C.gates.length := by
    by_contra! beyond
    obtain ⟨x,y,unequal⟩ := least.ncv f0_varies
    rw [vl_beyond _ x _ beyond, vl_beyond _ y _ beyond] at unequal
    exact unequal rfl
  let physicalPort := physical stage.phases (stage.wire C.output) false
  have portBound : physicalPort / 2 < 5 + stage.nodes.length := by
    change baseOf (physical stage.phases (stage.wire C.output) false) < _
    rw [physical_base]
    exact track.bound C.output outputIsWire
  refine ⟨stage.nodes,physicalPort+2,by simpa using track.binaryCount,?_,by omega,?_⟩
  · intro i a b present
    exact track.ordered i (a,b) present
  · intro x
    rw [Fixed597.Lift.readCode, if_neg (show ¬ physicalPort + 2 < 2 by omega), Nat.add_sub_cancel]
    change stage.value x C.output = quotientTable x
    exact (track.eval _ outputIsWire x).trans (least.hev x)

end L127597.Aig

namespace L127597.Fixed597.Lift

open Forward

def fromAig (p : Aig.Projection) : Model := ⟨p.nodes,p.flip⟩

def lastOfFive (p : Aig.Projection) : Nat := 2 * (5 + p.nodes.length) + p.flip.toNat

theorem code_from_aig (p : Aig.Projection) (x : Fin 5 → Bool) :
    readCode (wires p.nodes (List.ofFn x)) (lastOfFive p) = Aig.evalAig p x := by
  have base : (lastOfFive p) / 2 = 5 + p.nodes.length := by
    unfold lastOfFive
    cases p.flip <;> simp <;> omega
  have sign : (lastOfFive p % 2 == 1) = p.flip := by
    unfold lastOfFive
    cases p.flip <;> simp
  rw [readCode_formula,base,sign]
  have index : (2 * (4 + p.nodes.length) + p.flip.toNat) / 2 = 4 + p.nodes.length := by
    cases p.flip <;> simp <;> omega
  have signed : ((2 * (4 + p.nodes.length) + p.flip.toNat) % 2 == 1) = p.flip := by
    cases p.flip <;> simp
  have gt : 5 + p.nodes.length ≠ 0 := by omega
  have back : 5 + p.nodes.length - 1 = 4 + p.nodes.length := by omega
  simp only [Aig.evalAig,Aig.readLiteral,Aig.aigSignals,index,signed,gt,if_false,back]
  rfl

theorem eval_from_aig (p : Aig.Projection) (x : Fin 5 → Bool) :
    eval (fromAig p) (List.ofFn x) = Aig.evalAig p x := by
  rw [← code_from_aig p x,eval,getLastD_lookup,readCode_formula]
  simp only [fromAig,wires_size,List.length_ofFn]
  have base : lastOfFive p / 2 = 5 + p.nodes.length := by unfold lastOfFive; cases p.flip <;> simp <;> omega
  have sign : (lastOfFive p % 2 == 1) = p.flip := by unfold lastOfFive; cases p.flip <;> simp
  simp [base,sign]

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

def aliasAt (s : Restriction) (i : Nat) : Nat := s.aliases.getD i 0

def Bond (s : Restriction) (bill : Nat → Prop) (target : Nat) : Prop :=
  ∃ i < s.aliases.length, bill i ∧ 2 ≤ aliasAt s i ∧ wireOf (aliasAt s i) = target

structure Billing (s : Restriction) (origMode mode : Nat → Bool) (bill : Nat → Prop) : Prop where
  raw : ∀ i < 4, mode i = false
  aliases : ∀ i < s.aliases.length, 2 ≤ aliasAt s i →
    aliasCost origMode mode i (aliasAt s i) = true → Bond s bill (wireOf (aliasAt s i))
  gates : ∀ i g, s.nodes[i]? = some g → ∀ port, (port = g.1 ∨ port = g.2) →
    readNegative mode (mode (4 + i)) port = true → Bond s bill (port / 2)

theorem appendAlias_of_lt (s : Restriction) (ns : List PortPair) (code i : Nat)
    (h : i < s.aliases.length) : aliasAt ⟨ns, s.aliases ++ [code]⟩ i = aliasAt s i := by
  simp only [aliasAt, List.getD_append _ _ _ _ h]

theorem appendAlias_last (s : Restriction) (ns : List PortPair) (code : Nat) :
    aliasAt ⟨ns, s.aliases ++ [code]⟩ s.aliases.length = code := by
  simp [aliasAt]

theorem Bond.append {s : Restriction} {bill : Nat → Prop} {target : Nat}
    (h : Bond s bill target) (ns : List PortPair) (code : Nat) :
    Bond ⟨ns, s.aliases ++ [code]⟩ bill target := by
  obtain ⟨i, valid, due, proper, index⟩ := h
  exact ⟨i, by simp; omega, due, by rwa [appendAlias_of_lt _ _ _ _ valid],
    by rwa [appendAlias_of_lt _ _ _ _ valid]⟩

theorem Billing.initial (origMode : Nat → Bool) (bill : Nat → Prop)
    (raws : ∀ i < 5, origMode i = false) : Billing initial origMode (fun _ => false) bill := by
  constructor
  · simp
  · intro i valid proper phaseBudget
    have hi : i < 5 := valid
    rw [aliasCost, raws i hi] at phaseBudget
    have even : negative (aliasAt Lift.initial i) = false := by
      interval_cases i <;> decide
    simp [even] at phaseBudget
  · intro i g entry
    change ([] : List PortPair)[i]? = some g at entry
    simp at entry

theorem resolve_from (s : Restriction) (port : Nat) :
    resolve s.aliases port = aliasAt s (port / 2) ^^^ (port % 2) := rfl

theorem resolve_wire (s : Restriction) (port : Nat) :
    wireOf (resolve s.aliases port) = wireOf (aliasAt s (port / 2)) := by
  simp [resolve_from, wireOf, resolved_base]

theorem resolve_proper (s : Restriction) (port : Nat) :
    2 ≤ resolve s.aliases port ↔ 2 ≤ aliasAt s (port / 2) := by
  rw [resolve_from]
  have h := resolved_base (aliasAt s (port / 2)) port
  omega

theorem simpler_alias {a b new : Nat} (h : simpler a b = some new) (proper : 2 ≤ new) :
    new = a ∨ new = b := by
  rcases Forward.simpler_alias h with rfl | found
  · omega
  · exact found

theorem assembled_port (s : Restriction) (port : Nat) (proper : 2 ≤ resolve s.aliases port) :
    (resolve s.aliases port - 2) / 2 = wireOf (aliasAt s (port / 2)) := by
  rw [(resolved_port _ proper).1, resolve_wire]

theorem Billing.fromRead {s : Restriction} {origMode mode : Nat → Bool} {bill : Nat → Prop}
    (ok : Billing s origMode mode bill) (here : Bool) (port : Nat)
    (valid : port / 2 < s.aliases.length) (nonconstant : 2 ≤ resolve s.aliases port)
    (chargedAt : readNegative origMode here port = true → bill (port / 2))
    (inverted : readNegative mode here (resolve s.aliases port - 2) = true) :
    Bond s bill ((resolve s.aliases port - 2) / 2) := by
  have proper := (resolve_proper s port).mp nonconstant
  rw [assembled_port s port nonconstant]
  have transfer := transfer_read origMode mode here (aliasAt s (port / 2)) port proper
  have owed := inverted
  rw [resolve_from, transfer] at owed
  cases used : readNegative origMode here port
  · exact ok.aliases _ valid proper (by simpa [used] using owed)
  · exact ⟨port / 2, valid, chargedAt used, proper, rfl⟩

theorem Billing.droppedRead {s : Restriction} {origMode mode : Nat → Bool} {bill : Nat → Prop}
    (ok : Billing s origMode mode bill) (port : Nat) (valid : port / 2 < s.aliases.length)
    (proper : 2 ≤ resolve s.aliases port)
    (chargedAt : readNegative origMode (origMode s.aliases.length) port = true → bill (port / 2))
    (inverted : aliasCost origMode mode s.aliases.length (resolve s.aliases port) = true) :
    Bond s bill (wireOf (resolve s.aliases port)) := by
  rw [← (resolved_port _ proper).1]
  apply Billing.fromRead ok (origMode s.aliases.length) port valid proper chargedAt
  unfold aliasCost at inverted
  simpa only [readNegative, (resolved_port _ proper).1, (resolved_port _ proper).2] using inverted

private theorem alias_bound {ns s i} (tr : Forward.Trace ns s) (valid : i < s.aliases.length) :
    wireOf (aliasAt s i) < 4 + s.nodes.length := by
  have h : aliasAt s i ∈ s.aliases := by
    rw [aliasAt, List.getD_eq_getElem _ _ valid]
    exact List.getElem_mem ..
  have := tr.alias_bounds _ h
  unfold wireOf
  omega

def setMode (mode : Nat → Bool) (k : Nat) (value : Bool) : Nat → Bool :=
  fun w => if w = k then value else mode w

private theorem appended_entry {α : Type} (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem before_or_at {α : Type} {xs : List α} {x : α} {i : Nat}
    (b : i < (xs ++ [x]).length) : i < xs.length ∨ i = xs.length := by
  simp only [List.length_append, List.length_singleton] at b
  omega

private theorem append_alias_debit {s : Restriction} {oldNodes : List PortPair}
    {origMode mode nextMode : Nat → Bool} {bill : Nat → Prop} {resultNodes : List PortPair}
    (tr : Forward.Trace oldNodes s) (ok : Billing s origMode mode bill) (newCode : Nat)
    (stay : ∀ i < 4 + s.nodes.length, nextMode i = mode i)
    (fresh : 2 ≤ newCode → aliasCost origMode nextMode s.aliases.length newCode = true →
      Bond ⟨resultNodes, s.aliases ++ [newCode]⟩ bill (wireOf newCode)) :
    ∀ i < (s.aliases ++ [newCode]).length,
      2 ≤ aliasAt ⟨resultNodes, s.aliases ++ [newCode]⟩ i →
      aliasCost origMode nextMode i (aliasAt ⟨resultNodes, s.aliases ++ [newCode]⟩ i) = true →
      Bond ⟨resultNodes, s.aliases ++ [newCode]⟩ bill
        (wireOf (aliasAt ⟨resultNodes, s.aliases ++ [newCode]⟩ i)) := by
  intro i atMost proper inverted
  rcases before_or_at atMost with earlier | rfl
  · have aliasEq := appendAlias_of_lt s resultNodes newCode i earlier
    rw [aliasEq] at proper inverted ⊢
    have inv : aliasCost origMode mode i (aliasAt s i) = true := by
      simpa only [aliasCost, stay _ (alias_bound tr earlier)] using inverted
    exact (ok.aliases i earlier proper inv).append _ _
  · simpa only [appendAlias_last] using
      fresh (by simpa only [appendAlias_last] using proper)
        (by simpa only [appendAlias_last] using inverted)

theorem Billing.step {s : Restriction} {oldNodes : List PortPair}
    {a b : Nat} {bill : Nat → Prop} {origMode mode : Nat → Bool}
    (tr : Forward.Trace oldNodes s) (ok : Billing s origMode mode bill)
    (ha : a / 2 < s.aliases.length) (hb : b / 2 < s.aliases.length)
    (pays : ∀ port, (port = a ∨ port = b) →
      readNegative origMode (origMode s.aliases.length) port = true → bill (port / 2)) :
    ∃ nextMode, Billing (Lift.step s (a,b)) origMode nextMode bill := by
  cases h : simpler (resolve s.aliases a) (resolve s.aliases b) with
  | some code =>
    refine ⟨mode, ?_⟩
    simp only [Lift.step, h]
    refine ⟨ok.raw, append_alias_debit tr ok code (fun _ _ => rfl) ?_, ?_⟩
    · intro proper inverted
      rcases simpler_alias h proper with eq | eq
      · subst code
        exact (ok.droppedRead a ha proper (pays a (Or.inl rfl)) inverted).append _ _
      · subst code
        exact (ok.droppedRead b hb proper (pays b (Or.inr rfl)) inverted).append _ _
    · intro i g entry port inGate inverted
      exact (ok.gates i g entry port inGate inverted).append _ _
  | none =>
    obtain ⟨pa, pb, _⟩ := Forward.keeps_distinct h
    let q := arrange (resolve s.aliases a - 2) (resolve s.aliases b - 2)
    let len := s.nodes.length
    let next := setMode mode (4 + len) (origMode s.aliases.length)
    let code := 2 * (5 + len)
    have same : ∀ i < 4 + len, next i = mode i := by
      intro i bound
      simp [next, setMode, ne_of_lt bound]
    have chosen : next (4 + s.nodes.length) = origMode s.aliases.length := by simp [next, setMode, len]
    refine ⟨next, ?_⟩
    simp only [Lift.step, h]
    change Billing ⟨s.nodes ++ [q], s.aliases ++ [code]⟩ origMode next bill
    refine ⟨fun i bound => (same i (by dsimp [len]; omega)).trans (ok.raw i bound),
      append_alias_debit tr ok code same ?_, ?_⟩
    · intro _ inverted
      have direct : wireOf code = 4 + s.nodes.length := by simp [wireOf, code, len]
      have even : negative code = false := by simp [negative, code]
      simp [aliasCost, direct, even, chosen] at inverted
    · intro i g entry port inGate inverted
      change (s.nodes ++ [q])[i]? = some g at entry
      have valid := (List.getElem?_eq_some_iff.mp entry).1
      rcases before_or_at valid with early | index
      · rw [List.getElem?_append_left early] at entry
        rcases g with ⟨x, y⟩
        have ports := tr.projected_ordered _ _ _ entry
        have portBound : port / 2 < 4 + len := by
          rcases inGate with e | e <;> dsimp at e <;> rw [e] <;> dsimp [len] <;> omega
        have consumerBound : 4 + i < 4 + len := by dsimp [len]; omega
        have spent : readNegative mode (mode (4+i)) port = true := by
          simpa only [readNegative, same _ consumerBound, same _ portBound] using inverted
        exact (ok.gates i _ entry port inGate spent).append _ _
      · subst i
        rw [appended_entry] at entry
        obtain rfl := Option.some.inj entry
        have sourcePorts : port = resolve s.aliases a - 2 ∨ port = resolve s.aliases b - 2 := by
          rcases le_total (resolve s.aliases a - 2) (resolve s.aliases b - 2) with le | le
          · simpa [q, arrange, min_eq_left le, max_eq_right le] using inGate
          · simpa [q, arrange, min_eq_right le, max_eq_left le, or_comm] using inGate
        rcases sourcePorts with rfl | rfl
        · have portBound : (resolve s.aliases a - 2) / 2 < 4 + len := by
            rw [assembled_port s a pa]
            exact alias_bound tr ha
          have spent : readNegative mode (origMode s.aliases.length) (resolve s.aliases a - 2) = true := by
            simpa only [readNegative, chosen, same _ portBound] using inverted
          exact (ok.fromRead _ a ha pa (pays a (Or.inl rfl)) spent).append _ _
        · have portBound : (resolve s.aliases b - 2) / 2 < 4 + len := by
            rw [assembled_port s b pb]
            exact alias_bound tr hb
          have spent : readNegative mode (origMode s.aliases.length) (resolve s.aliases b - 2) = true := by
            simpa only [readNegative, chosen, same _ portBound] using inverted
          exact (ok.fromRead _ b hb pb (pays b (Or.inr rfl)) spent).append _ _

def Invoice (origMode : Nat → Bool) (bill : Nat → Prop) (nodes : List PortPair) : Prop :=
  ∀ i g, nodes[i]? = some g → ∀ port, (port = g.1 ∨ port = g.2) →
    readNegative origMode (origMode (5 + i)) port = true → bill (port / 2)

theorem Billing.ofTrace {s : Restriction} {nodes : List PortPair}
    (tr : Forward.Trace nodes s) (origMode : Nat → Bool) (bill : Nat → Prop)
    (raws : ∀ i < 5, origMode i = false) (invoice : Invoice origMode bill nodes) :
    ∃ mode, Billing s origMode mode bill := by
  induction tr with
  | seed => exact ⟨_, Billing.initial origMode bill raws⟩
  | @snoc prior cur a b old ha hb ih =>
    have prev : Invoice origMode bill prior := by
      intro i g entry
      exact invoice i g (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry).1])
    obtain ⟨mode, ok⟩ := ih prev
    apply ok.step old ha hb
    intro port used debt
    exact invoice prior.length (a,b) (appended_entry _ _) port used (by simpa [old.alias_len] using debt)

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

private def modeBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => Nat.bit (f 0) (modeBits n (fun i => f (i + 1)))

private theorem modeBits_bound (n : Nat) (f : Nat → Bool) : modeBits n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [modeBits]
  | succ k ih => simpa [modeBits] using ih (fun i => f (i + 1))

private theorem modeBits_at (n i : Nat) (f : Nat → Bool) (inside : i < n) :
    (modeBits n f).testBit i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [modeBits]
    | succ i =>
      rw [modeBits, Nat.testBit_succ, Nat.bit_div_two]
      exact ih i (fun j => f (j + 1)) (by omega)

private theorem mode_kept (f : Nat → Bool) (n w : Nat) (inside : w < 4 + n)
    (raw : ∀ i < 4, f i = false) :
    coreMode (modeBits n (fun i => f (4 + i))) w = f w := by
  by_cases h : 4 ≤ w
  · have near : w - 4 < n := by omega
    simp only [coreMode, h, decide_true, Bool.true_and, modeBits_at _ _ _ near]
    rw [show 4 + (w - 4) = w by omega]
  · simp [coreMode, h, raw w (by omega)]

private def bills (p : Aig.Projection) (bits : Nat) : List Nat :=
  (List.range 13).filter (Aig.inverted p bits).testBit

private theorem invoice_for (p : Aig.Projection) (bits : Nat) (ok : Aig.Admissible p bits) :
    Invoice (Aig.phaseAt bits) (fun i => i ∈ bills p bits) p.nodes := by
  intro i g entry port found debt
  have idx : i < 8 := ok.length ▸ (List.getElem?_eq_some_iff.mp entry).1
  obtain ⟨a,b⟩ := g
  have ordering := ok.ordered i a b entry
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_range.mpr
    change port = a ∨ port = b at found
    rcases found with rfl | rfl <;> omega
  · apply (full_charged p bits _ ok.length).mpr
    apply (charged 5 _ _ _ _).mpr
    refine Or.inr ⟨((a,b),i), List.mem_zipIdx_iff_getElem?.mpr entry, ?_⟩
    change port = a ∨ port = b at found
    rcases found with rfl | rfl
    · exact Or.inl ⟨rfl, debt⟩
    · exact Or.inr ⟨rfl, debt⟩

theorem origins_after_pin {p : Aig.Projection} {bits : Nat} (ok : Aig.Admissible p bits)
    (c : Model) (lifted : lifts ⟨p.nodes,p.flip⟩ c) :
    ∃ k < 2 ^ c.nodes.length, cost4 c k ≤ 2 ∧
      ∀ w < 4 + c.nodes.length,
        (charges 4 (coreMode k) c.nodes (2 * (3 + c.nodes.length) + c.flip.toNat)).testBit w = true →
        Bond (restrict p.nodes) (fun i => i < 13 ∧ (Aig.inverted p bits).testBit i = true) w := by
  let s := restrict p.nodes
  let originalPort := 24 + p.flip.toNat
  let finalPort := 2 * (3 + c.nodes.length) + c.flip.toNat
  have ordering : ordered 5 p.nodes := ok.ordered
  have tr : Forward.Trace p.nodes s := Forward.trace_of_ordered ordering
  have sameNodes : s.nodes = c.nodes := lifted.1
  have outputCodeEq : outputCode s p.flip = lastCode c := lifted.2
  have length : s.aliases.length = 13 := by rw [tr.alias_len, ok.length]
  have originalWire : originalPort / 2 = 12 := by
    dsimp [originalPort]
    cases p.flip <;> decide
  have outSign : originalPort % 2 = p.flip.toNat := by
    dsimp [originalPort]
    cases p.flip <;> decide
  have outputMatches : resolve s.aliases originalPort = lastCode c := by
    unfold outputCode at outputCodeEq
    rw [Forward.getLastD_lookup, length] at outputCodeEq
    simpa only [resolve, originalWire, outSign] using outputCodeEq
  have outputPortEq : resolve s.aliases originalPort - 2 = finalPort := by
    rw [outputMatches]
    dsimp [finalPort, lastCode]
    omega
  have proper : 2 ≤ resolve s.aliases originalPort := by
    rw [outputMatches]
    unfold lastCode
    omega
  have outBound : finalPort / 2 < 4 + c.nodes.length := by
    have sign : c.flip.toNat ≤ 1 := by cases c.flip <;> decide
    dsimp [finalPort]
    omega
  obtain ⟨mode, book⟩ := Billing.ofTrace tr (Aig.phaseAt bits) (fun i => i ∈ bills p bits)
    (fun i small => by simp [Aig.phaseAt, show ¬ 5 ≤ i by omega]) (invoice_for p bits ok)
  let k := modeBits c.nodes.length (fun i => mode (4+i))
  have agree (w : Nat) (small : w < 4 + c.nodes.length) : coreMode k w = mode w :=
    mode_kept mode c.nodes.length w small book.raw
  refine ⟨k, modeBits_bound _ _, ?_⟩
  have claim : ∀ w ∈ (List.range (4 + c.nodes.length)).filter
        (charges 4 (coreMode k) c.nodes finalPort).testBit,
      Bond s (fun i => i ∈ bills p bits) w := by
    intro w mem
    have seen := (List.mem_filter.mp mem).2
    rcases (charged 4 (coreMode k) c.nodes finalPort w).mp seen with direct | branch
    · rw [← direct.1, ← outputPortEq]
      apply book.fromRead false originalPort (by rw [originalWire, length]; decide) proper
      · intro due
        apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr (by rw [originalWire]; decide), ?_⟩
        exact (full_charged p bits _ ok.length).mpr
          ((charged 5 (Aig.phaseAt bits) p.nodes originalPort (originalPort / 2)).mpr
            (Or.inl ⟨rfl, due⟩))
      · rw [outputPortEq]
        simpa only [readNegative, agree _ outBound] using direct.2
    · obtain ⟨⟨⟨a,b⟩,j⟩,entry,debt⟩ := branch
      have here := List.mem_zipIdx_iff_getElem?.mp entry
      have prior : s.nodes[j]? = some (a,b) := by simpa only [sameNodes] using here
      have inRange : j < c.nodes.length := (List.getElem?_eq_some_iff.mp here).1
      have gateBound : 4 + j < 4 + c.nodes.length := by omega
      have earlier := tr.projected_ordered _ _ _ prior
      have aBound : a / 2 < 4 + c.nodes.length := by omega
      have bBound : b / 2 < 4 + c.nodes.length := by omega
      rcases debt with ⟨v,neg⟩ | ⟨v,neg⟩
      · rw [← v]
        apply book.gates j (a,b) prior a (Or.inl rfl)
        simpa only [readNegative, agree _ gateBound, agree _ aBound] using neg
      · rw [← v]
        apply book.gates j (a,b) prior b (Or.inr rfl)
        simpa only [readNegative, agree _ gateBound, agree _ bBound] using neg
  let spent := (List.range (4 + c.nodes.length)).filter (charges 4 (coreMode k) c.nodes finalPort).testBit
  have subseq : spent.toFinset ⊆ (bills p bits).toFinset.image (fun i => wireOf (aliasAt s i)) := by
    intro w member
    obtain ⟨i, _, bill, _, rfl⟩ := claim w (List.mem_toFinset.mp member)
    exact Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr bill, rfl⟩
  have hcard := (Finset.card_le_card subseq).trans Finset.card_image_le
  have spentEq : spent.toFinset.card = cost4 c k :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  rw [spentEq] at hcard
  have originals : (bills p bits).toFinset.card ≤ (bills p bits).length :=
    List.toFinset_card_le (bills p bits)
  refine ⟨hcard.trans (originals.trans ok.budget), ?_⟩
  intro w inside pays
  obtain ⟨i, valid, paid, proper, same⟩ := claim w
    (List.mem_filter.mpr ⟨List.mem_range.mpr inside, pays⟩)
  exact ⟨i, valid, ⟨List.mem_range.mp (List.mem_filter.mp paid).1, (List.mem_filter.mp paid).2⟩,
    proper, same⟩

theorem cost_after_pin {p : Aig.Projection} {bits : Nat} (ok : Aig.Admissible p bits)
    (c : Model) (lifted : lifts ⟨p.nodes,p.flip⟩ c) :
    ∃ k < 2 ^ c.nodes.length, cost4 c k ≤ 2 := by
  obtain ⟨k, bound, cost, _⟩ := origins_after_pin ok c lifted
  exact ⟨k, bound, cost⟩

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

open Forward

def dropResult (s : Restriction) (g : PortPair) : Option Nat :=
  simpler (resolve s.aliases g.1) (resolve s.aliases g.2)

def reducedPair (s : Restriction) (g : PortPair) : PortPair :=
  arrange (resolve s.aliases g.1 - 2) (resolve s.aliases g.2 - 2)

def dropIndices (s : Restriction) (ns : List PortPair) : List Nat :=
  (List.range ns.length).filter fun i => ns[i]?.any fun g => (dropResult s g).isSome

theorem step_keeps_alias (s : Restriction) (g : PortPair) {i : Nat} (h : i < s.aliases.length) :
    aliasAt (step s g) i = aliasAt s i := by
  obtain ⟨a,b⟩ := g
  cases e : simpler (resolve s.aliases a) (resolve s.aliases b) <;>
    simp only [step, e, appendAlias_of_lt _ _ _ _ h]

theorem step_new_alias (s : Restriction) (g : PortPair) :
    aliasAt (step s g) s.aliases.length = (dropResult s g).getD (2 * (5 + s.nodes.length)) := by
  obtain ⟨a,b⟩ := g
  cases e : simpler (resolve s.aliases a) (resolve s.aliases b) <;>
    simp [step, dropResult, e, appendAlias_last]

private theorem next_gate_entry {α : Type} (xs : List α) (g : α) :
    (xs ++ [g])[xs.length]? = some g := by
  rw [List.getElem?_append_right (by omega), Nat.sub_self]
  rfl

private theorem two_cases {α : Type} {xs : List α} {g : α} {i : Nat}
    (hi : i < (xs ++ [g]).length) : i < xs.length ∨ i = xs.length := by
  simp only [List.length_append, List.length_singleton] at hi
  omega

theorem Forward.Trace.port_before {ns s} (tr : Trace ns s) {i a b : Nat}
    (entry : ns[i]? = some (a,b)) : a / 2 < 5 + i ∧ b / 2 < 5 + i := by
  induction tr with
  | seed => simp at entry
  | @snoc back prev l r old hl hr ih =>
    have valid := (List.getElem?_eq_some_iff.mp entry).1
    rcases two_cases valid with early | eq
    · rw [List.getElem?_append_left early] at entry
      exact ih entry
    · subst i
      rw [next_gate_entry] at entry
      have h := Option.some.inj entry
      obtain ⟨rfl,rfl⟩ := Prod.mk.injEq .. ▸ h
      exact ⟨by simpa [old.alias_len] using hl, by simpa [old.alias_len] using hr⟩

private theorem resolve_step (s : Restriction) (g : PortPair) (port : Nat)
    (early : port / 2 < s.aliases.length) :
    resolve (step s g).aliases port = resolve s.aliases port := by
  simp only [resolve_from, step_keeps_alias _ _ early]

private theorem earlier_result {ns s} (tr : Trace ns s) {i : Nat} {g : PortPair}
    (entry : ns[i]? = some g) (fresh : PortPair) :
    dropResult (step s fresh) g = dropResult s g ∧
      reducedPair (step s fresh) g = reducedPair s g := by
  obtain ⟨a,b⟩ := g
  obtain ⟨ha,hb⟩ := tr.port_before entry
  have bound : i < ns.length := (List.getElem?_eq_some_iff.mp entry).1
  have pa := resolve_step s fresh a (by rw [tr.alias_len]; omega)
  have pb := resolve_step s fresh b (by rw [tr.alias_len]; omega)
  simp [dropResult, reducedPair, pa, pb]

theorem own_result (s : Restriction) (g : PortPair)
    (ha : g.1 / 2 < s.aliases.length) (hb : g.2 / 2 < s.aliases.length) :
    dropResult (step s g) g = dropResult s g ∧ reducedPair (step s g) g = reducedPair s g := by
  simp [dropResult, reducedPair, resolve_step _ _ _ ha, resolve_step _ _ _ hb]

theorem Forward.Trace.gate_result {ns s} (tr : Trace ns s) {i : Nat} {g : PortPair}
    (entry : ns[i]? = some g) :
    match dropResult s g with
    | some code => aliasAt s (5 + i) = code
    | none => 2 ≤ aliasAt s (5 + i) ∧ reducedPair s g ∈ s.nodes := by
  induction tr with
  | seed => simp at entry
  | @snoc back prev a b old ha hb ih =>
    have valid := (List.getElem?_eq_some_iff.mp entry).1
    rcases two_cases valid with past | eq
    · rw [List.getElem?_append_left past] at entry
      have same := earlier_result old entry (a,b)
      rw [same.1]
      have aliasesEq := step_keeps_alias prev (a,b) (i := 5+i) (by rwa [old.alias_len, Nat.add_lt_add_iff_left])
      have prior := ih entry
      cases on : dropResult prev g with
      | some code => simpa only [on, aliasesEq] using prior
      | none =>
        rw [on] at prior
        refine ⟨aliasesEq ▸ prior.1, ?_⟩
        rw [same.2]
        cases d : simpler (resolve prev.aliases a) (resolve prev.aliases b) <;>
          simp only [step,d,List.mem_append,List.mem_singleton]
        · exact Or.inl prior.2
        · exact prior.2
    · subst i
      rw [next_gate_entry] at entry
      obtain rfl := (Option.some.inj entry).symm
      have same := own_result prev (a,b) ha hb
      rw [same.1, ← old.alias_len, step_new_alias]
      cases d : dropResult prev (a,b) with
      | some code => rfl
      | none =>
        refine ⟨by simp; omega, ?_⟩
        rw [same.2]
        have dd : simpler (resolve prev.aliases a) (resolve prev.aliases b) = none := d
        simp [step, dd, reducedPair]

theorem Forward.Trace.drop_count {ns s} (tr : Trace ns s) :
    s.nodes.length + (dropIndices s ns).length = ns.length := by
  induction tr with
  | seed => rfl
  | @snoc back prev a b old ha hb ih =>
    have seq : List.range (back ++ [(a,b)]).length = List.range back.length ++ [back.length] := by
      simp only [List.length_append,List.length_singleton,List.range_succ]
    have early :
        (List.range back.length).filter (fun i => (back ++ [(a,b)])[i]?.any
          fun g => (dropResult (step prev (a,b)) g).isSome) = dropIndices prev back := by
      unfold dropIndices
      apply List.filter_congr
      intro i inside
      have hi := List.mem_range.mp inside
      rw [List.getElem?_append_left hi]
      cases entry : back[i]? with
      | none => rfl
      | some g => simp only [Option.any_some, (earlier_result old entry (a,b)).1]
    have same := own_result prev (a,b) ha hb
    unfold dropIndices
    rw [seq,List.filter_append,early]
    simp only [List.length_append, List.length_singleton, List.filter_cons, List.filter_nil,
      next_gate_entry, Option.any_some, same.1]
    cases d : dropResult prev (a,b)
    · have dd : simpler (resolve prev.aliases a) (resolve prev.aliases b) = none := d
      simp [step, dd]
      omega
    · rename_i code
      have dd : simpler (resolve prev.aliases a) (resolve prev.aliases b) = some code := d
      simp [step, dd]
      omega

theorem mem_dropIndices {s : Restriction} {ns : List PortPair} {i : Nat} {g : PortPair}
    (entry : ns[i]? = some g) : i ∈ dropIndices s ns ↔ (dropResult s g).isSome = true := by
  have hi := (List.getElem?_eq_some_iff.mp entry).1
  simp only [dropIndices, List.mem_filter, List.mem_range, hi, true_and, entry, Option.any_some]

theorem Forward.Trace.nonconstant_of_kept {ns s} (tr : Trace ns s) {i : Nat} {g : PortPair}
    (entry : ns[i]? = some g) (kept : dropResult s g = none) : 2 ≤ aliasAt s (5+i) := by
  have h := tr.gate_result entry
  rw [kept] at h
  exact h.1

theorem Forward.Trace.reduced_member {ns s} (tr : Trace ns s) {i : Nat} {g : PortPair}
    (entry : ns[i]? = some g) (kept : dropResult s g = none) : reducedPair s g ∈ s.nodes := by
  have h := tr.gate_result entry
  rw [kept] at h
  exact h.2

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

open Forward

theorem read_locations {ns : List PortPair} {w : Nat} (read : used ns w) :
    ∃ i a b : Nat, ns[i]? = some (a,b) ∧ (a / 2 = w ∨ b / 2 = w) := by
  obtain ⟨a,b,member,ports⟩ := read
  obtain ⟨i, entry⟩ := List.mem_iff_getElem?.mp member
  exact ⟨i,a,b,entry,ports⟩

theorem drop_constant_read {s : Restriction} {ns : List PortPair} {i a b w : Nat}
    (entry : ns[i]? = some (a,b)) (reads : a / 2 = w ∨ b / 2 = w)
    (constant : aliasAt s w < 2) : i ∈ dropIndices s ns := by
  apply (mem_dropIndices entry).mpr
  rcases reads with left | right
  · have small : resolve s.aliases a < 2 := by
      have axis := Forward.resolve_base s.aliases a
      change (resolve s.aliases a) / 2 = aliasAt s (a / 2) / 2 at axis
      rw [left] at axis
      omega
    obtain ⟨v, h⟩ := simpler_const_left (b := resolve s.aliases b) small
    simp [dropResult,h]
  · have small : resolve s.aliases b < 2 := by
      have axis := Forward.resolve_base s.aliases b
      change (resolve s.aliases b) / 2 = aliasAt s (b / 2) / 2 at axis
      rw [right] at axis
      omega
    obtain ⟨v, h⟩ := simpler_const_right (a := resolve s.aliases a) small
    simp [dropResult,h]

theorem preimage_out {ns s} (tr : Trace ns s) (flip : Bool) :
    outputCode s flip = aliasAt s (4 + ns.length) ^^^ flip.toNat := by
  rw [outputCode, getLastD_lookup, tr.alias_len]
  have e : 5 + ns.length - 1 = 4 + ns.length := by omega
  rw [e]
  rfl

structure UniquePinDrop (p : Model) (d a b : Nat) : Prop where
  inside : d < p.nodes.length
  entry : p.nodes[d]? = some (a,b)
  negativePin : a = 5 ∨ b = 5
  unique : dropIndices (restrict p.nodes) p.nodes = [d]
  nonconstant : 2 ≤ aliasAt (restrict p.nodes) (5+d)

theorem UniquePinDrop.only_read {p d a b} (drop : UniquePinDrop p d a b)
    {i l r : Nat} (entry : p.nodes[i]? = some (l,r))
    (pin : l / 2 = 2 ∨ r / 2 = 2) (ord : ordered 5 p.nodes) : i = d := by
  have tr := trace_of_ordered ord
  have zero : aliasAt (restrict p.nodes) 2 = 0 := tr.raw_alias (by decide)
  have inside := drop_constant_read entry pin (by rw [zero]; decide)
  rw [drop.unique] at inside
  simpa using inside

theorem unique_pin_drop {p : Model} (ord : ordered 5 p.nodes) (active : live 5 p.nodes)
    (one : (restrict p.nodes).nodes.length + 1 = p.nodes.length)
    (nonconstant : 2 ≤ outputCode (restrict p.nodes) p.flip) :
    ∃ d a b, UniquePinDrop p d a b := by
  let s := restrict p.nodes
  have tr : Trace p.nodes s := trace_of_ordered ord
  obtain ⟨d,a,b,entry,pin⟩ := read_locations (active 2 (by omega))
  have inside := (List.getElem?_eq_some_iff.mp entry).1
  have zero : aliasAt s 2 = 0 := tr.raw_alias (by decide)
  have member := drop_constant_read entry pin (by rw [zero]; decide)
  have dcount := tr.drop_count
  have size : (dropIndices s p.nodes).length = 1 := by
    change s.nodes.length + 1 = _ at one
    omega
  obtain ⟨v, single⟩ := List.length_eq_one_iff.mp size
  rw [single] at member
  have same : d = v := by simpa using member
  subst v
  have proper : 2 ≤ aliasAt s (5+d) := by
    by_contra! constant
    by_cases last : d + 1 = p.nodes.length
    · have atOutput : 4 + p.nodes.length = 5 + d := by omega
      change 2 ≤ outputCode s p.flip at nonconstant
      rw [preimage_out tr, atOutput] at nonconstant
      have half := Forward.xor_bit_base (aliasAt s (5+d)) p.flip
      omega
    · obtain ⟨i,l,r,readAt,reads⟩ := read_locations (active (5+d) (by omega))
      have isDrop := drop_constant_read readAt reads constant
      rw [single] at isDrop
      have eq : i = d := by simpa using isDrop
      obtain ⟨lo, hi⟩ := tr.port_before readAt
      rcases reads with src | src <;> omega
  have dropNonzero : dropResult s (a,b) ≠ some 0 := by
    intro h
    have result := tr.gate_result entry
    rw [h] at result
    change aliasAt s (5+d) = 0 at result
    omega
  have negativePin : a = 5 ∨ b = 5 := by
    rcases pin with left | right
    · have pos : a = 4 ∨ a = 5 := by omega
      rcases pos with rfl | e
      · have resolved : resolve s.aliases 4 = 0 := by simp [resolve_from,zero]
        exact (dropNonzero (by simp [dropResult, resolved, simpler])).elim
      · exact Or.inl e
    · have pos : b = 4 ∨ b = 5 := by omega
      rcases pos with rfl | e
      · have resolved : resolve s.aliases 4 = 0 := by simp [resolve_from,zero]
        exact (dropNonzero (by simp [dropResult, resolved, simpler])).elim
      · exact Or.inr e
  exact ⟨d,a,b,inside,entry,negativePin,single,proper⟩

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

open Forward

theorem UniquePinDrop.kept {p d a b} (drop : UniquePinDrop p d a b)
    {i : Nat} {g : PortPair} (entry : p.nodes[i]? = some g) (other : i ≠ d) :
    dropResult (restrict p.nodes) g = none := by
  cases e : dropResult (restrict p.nodes) g
  · rfl
  · have yes := (mem_dropIndices (s := restrict p.nodes) entry).mpr (by simp [e])
    rw [drop.unique] at yes
    exact (other (by simpa using yes)).elim

def pinMate (a b : Nat) : Nat := if a = 5 then b else a

theorem UniquePinDrop.alias_from_mate {p d a b} (drop : UniquePinDrop p d a b)
    (ord : ordered 5 p.nodes) :
    aliasAt (restrict p.nodes) (5+d) = resolve (restrict p.nodes).aliases (pinMate a b) := by
  let s := restrict p.nodes
  have tr : Trace p.nodes s := trace_of_ordered ord
  have zero : aliasAt s 2 = 0 := tr.raw_alias (by decide)
  have pinOne : resolve s.aliases 5 = 1 := by simp [resolve_from, zero]
  have selected := tr.gate_result drop.entry
  have pair := ord _ _ _ drop.entry
  have effect : dropResult s (a,b) = some (resolve s.aliases (pinMate a b)) := by
    rcases drop.negativePin with e | e
    · subst a
      unfold dropResult
      simp only [pinOne, pinMate, ↓reduceIte]
      by_cases h : resolve s.aliases b = 0 <;> simp [simpler, h]
    · subst b
      have ne : a ≠ 5 := by omega
      simp only [dropResult, pinMate, ne, ite_false, pinOne]
      by_cases h : resolve s.aliases a = 0 <;>
        by_cases u : resolve s.aliases a = 1 <;> simp [simpler, h, u]
  rw [effect] at selected
  exact selected

theorem Forward.Trace.represented {ns s} (tr : Trace ns s) (w : Nat)
    (inside : w < 4 + s.nodes.length) :
    ∃ i < s.aliases.length, aliasAt s i = 2 * (w + 1) := by
  induction tr with
  | seed =>
    have valid : w < 4 := inside
    interval_cases w
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
  | @snoc back prev a b old ha hb ih =>
    have extension := step_alias_length prev (a,b)
    by_cases oldWire : w < 4 + prev.nodes.length
    · obtain ⟨i, inState, data⟩ := ih oldWire
      exact ⟨i, by rw [extension]; omega, (step_keeps_alias _ _ inState).trans data⟩
    · cases effect : dropResult prev (a,b) with
      | some code =>
        have d : simpler (resolve prev.aliases a) (resolve prev.aliases b) = some code := effect
        simp [step,d] at inside
        exact (oldWire inside).elim
      | none =>
        have d : simpler (resolve prev.aliases a) (resolve prev.aliases b) = none := effect
        simp only [step,d,List.length_append,List.length_singleton] at inside
        have current : w = 4 + prev.nodes.length := by omega
        refine ⟨prev.aliases.length, by rw [extension]; omega, ?_⟩
        simp only [step_new_alias, effect, Option.getD_none, current]
        omega

theorem right_pin (ns : List PortPair) (x : Fin 4 → Bool) :
    (wires ns (List.ofFn (fixedInput true x))).getD 2 false = true := by
  induction ns using List.reverseRecOn with
  | nil =>
    change (List.ofFn (fixedInput true x)).getD 2 false = true
    rw [read_constant]
    rfl
  | append_singleton ns gate ih =>
    rw [wires_snoc]
    unfold evalStep
    rwa [List.getD_append _ _ _ _ (by rw [wires_size]; simp only [List.length_ofFn]; omega)]

theorem UniquePinDrop.before_last {p d a b} (drop : UniquePinDrop p d a b)
    (varies : ∃ x y : Fin 4 → Bool,
      eval p (List.ofFn (fixedInput true x)) ≠ eval p (List.ofFn (fixedInput true y))) :
    d + 1 < p.nodes.length := by
  by_contra! atEnd
  have size := drop.inside
  rcases List.eq_nil_or_concat p.nodes with empty | ⟨front,⟨l,r⟩,split⟩
  · simp [empty] at size
  have shape : p.nodes = front ++ [(l,r)] := by simpa [List.concat_eq_append] using split
  have idx : d = front.length := by
    simp only [shape,List.length_append,List.length_singleton] at atEnd size
    omega
  have entry : p.nodes[front.length]? = some (l,r) := by simp [shape]
  have pair : (l,r) = (a,b) := Option.some.inj (entry.symm.trans (idx ▸ drop.entry))
  obtain ⟨hl,hr⟩ := Prod.mk.inj pair
  have pin : l = 5 ∨ r = 5 := by simpa only [hl,hr] using drop.negativePin
  have constant (x : Fin 4 → Bool) : eval p (List.ofFn (fixedInput true x)) = p.flip := by
    let before := wires front (List.ofFn (fixedInput true x))
    have lo : readBit before 5 = false := by
      change (before.getD 2 false ^^ true) = false
      rw [show before.getD 2 false = true from right_pin front x]
      rfl
    have zero : (readBit before l && readBit before r) = false := by
      rcases pin with hl | hr <;> simp [hl,hr,lo]
    unfold eval
    rw [shape,wires_snoc]
    change ((before ++ [readBit before l && readBit before r]).getLastD false ^^ p.flip) = p.flip
    rw [zero]
    simp
  obtain ⟨x,y,apart⟩ := varies
  exact apart ((constant x).trans (constant y).symm)

theorem UniquePinDrop.last_base {p d a b} (drop : UniquePinDrop p d a b)
    (ord : ordered 5 p.nodes) (beforeLast : d + 1 < p.nodes.length) :
    aliasAt (restrict p.nodes) (4 + p.nodes.length) / 2 = 4 + (restrict p.nodes).nodes.length := by
  rcases List.eq_nil_or_concat p.nodes with empty | ⟨front,⟨l,r⟩,split⟩
  · simp [empty] at beforeLast
  have shape : p.nodes = front ++ [(l,r)] := by simpa [List.concat_eq_append] using split
  have entry : p.nodes[front.length]? = some (l,r) := by simp [shape]
  have earlier : front.length ≠ d := by
    simp only [shape,List.length_append,List.length_singleton] at beforeLast
    omega
  have kept := drop.kept entry earlier
  obtain ⟨lo,hi⟩ := (trace_of_ordered ord).port_before entry
  let prev := restrict front
  have plen : prev.aliases.length = 5 + front.length := aliases_len front
  have own := own_result prev (l,r) (by rw [plen]; exact lo) (by rw [plen]; exact hi)
  rw [shape,restrict_snoc,own.1] at kept
  have effect : simpler (resolve prev.aliases l) (resolve prev.aliases r) = none := kept
  have position : 4 + p.nodes.length = prev.aliases.length := by simp [shape,plen]; omega
  rw [position,shape,restrict_snoc,step_new_alias,kept]
  change (2 * (5 + prev.nodes.length)) / 2 = 4 + (step prev (l,r)).nodes.length
  simp [step,effect]
  omega

theorem Forward.Trace.used_image {ns s} (tr : Trace ns s) {i a b j : Nat}
    (entry : ns[i]? = some (a,b)) (kept : dropResult s (a,b) = none)
    (reads : a / 2 = j ∨ b / 2 = j) : used s.nodes (wireOf (aliasAt s j)) := by
  let x := resolve s.aliases a - 2
  let y := resolve s.aliases b - 2
  obtain ⟨pa,pb,_⟩ := Forward.keeps_distinct kept
  have ax : x / 2 = wireOf (aliasAt s (a / 2)) := assembled_port s a pa
  have bx : y / 2 = wireOf (aliasAt s (b / 2)) := assembled_port s b pb
  have member := tr.reduced_member entry kept
  change arrange x y ∈ s.nodes at member
  rcases le_total x y with le | le
  · have usedPair : (x,y) ∈ s.nodes := by simpa [arrange,min_eq_left le,max_eq_right le] using member
    refine ⟨x,y,usedPair,?_⟩
    rcases reads with h | h
    · exact Or.inl (by rwa [h] at ax)
    · exact Or.inr (by rwa [h] at bx)
  · have usedPair : (y,x) ∈ s.nodes := by simpa [arrange,min_eq_right le,max_eq_left le] using member
    refine ⟨y,x,usedPair,?_⟩
    rcases reads with h | h
    · exact Or.inr (by rwa [h] at ax)
    · exact Or.inl (by rwa [h] at bx)

theorem UniquePinDrop.projected_live {p d a b} (drop : UniquePinDrop p d a b)
    (ord : ordered 5 p.nodes) (active : live 5 p.nodes)
    (beforeLast : d + 1 < p.nodes.length) :
    live 4 (restrict p.nodes).nodes := by
  let s := restrict p.nodes
  have tr : Trace p.nodes s := trace_of_ordered ord
  have last := drop.last_base ord beforeLast
  intro w small
  change w + 1 < 4 + s.nodes.length at small
  obtain ⟨i,valid,mapped⟩ := tr.represented w (by omega)
  have within : i + 1 < 5 + p.nodes.length := by
    rw [tr.alias_len] at valid
    by_contra! terminal
    have iFinal : i = 4 + p.nodes.length := by omega
    have exactly : aliasAt s i / 2 = 4 + s.nodes.length := by rw [iFinal]; exact last
    rw [mapped] at exactly
    omega
  have notPin : i ≠ 2 := by
    intro eq
    subst i
    have fixed : aliasAt s 2 = 0 := tr.raw_alias (by decide)
    omega
  have atWire : wireOf (aliasAt s i) = w := by rw [mapped]; unfold wireOf; omega
  obtain ⟨j,l,r,entry,reads⟩ := read_locations (active i within)
  by_cases stays : j ≠ d
  · rw [← atWire]
    exact tr.used_image entry (drop.kept entry stays) reads
  · have atDrop : (l,r) = (a,b) := by
      rw [not_ne_iff.mp stays] at entry
      exact Option.some.inj (entry.symm.trans drop.entry)
    have paired : (pinMate a b) / 2 = i := by
      obtain ⟨aEq,bEq⟩ := Prod.mk.inj atDrop
      rw [aEq,bEq] at reads
      rcases drop.negativePin with h | h
      · simp [pinMate,h]
        rcases reads with r' | r' <;> omega
      · have pair := ord _ _ _ drop.entry
        have diff : a ≠ 5 := by omega
        simp [pinMate,diff]
        rcases reads with r' | r' <;> omega
    have sameWire : wireOf (aliasAt s (5+d)) = w := by
      change wireOf (aliasAt (restrict p.nodes) (5+d)) = w
      rw [drop.alias_from_mate ord, resolve_wire, paired]
      exact atWire
    have liveDrop : 5 + d + 1 < 5 + p.nodes.length := by omega
    obtain ⟨k,c,e,readAt,follows⟩ := read_locations (active (5+d) liveDrop)
    obtain ⟨lo,hi⟩ := tr.port_before readAt
    have distinct : k ≠ d := by rcases follows with q | q <;> omega
    rw [← sameWire]
    exact tr.used_image readAt (drop.kept readAt distinct) follows

theorem restrict_to_one_drop_core {p : Model} (ord : ordered 5 p.nodes) (active : live 5 p.nodes)
    (one : (restrict p.nodes).nodes.length + 1 = p.nodes.length)
    (nonconstant : 2 ≤ outputCode (restrict p.nodes) p.flip)
    (rightVaries : ∃ x y : Fin 4 → Bool,
      eval p (List.ofFn (fixedInput true x)) ≠ eval p (List.ofFn (fixedInput true y))) :
    ∃ c : Model, c.nodes.length + 1 = p.nodes.length ∧ ordered 4 c.nodes ∧
      live 4 c.nodes ∧ lifts p c := by
  obtain ⟨d,a,b,drop⟩ := unique_pin_drop ord active one nonconstant
  have beforeLast := drop.before_last rightVaries
  let s := restrict p.nodes
  let out := outputCode s p.flip
  have tr : Trace p.nodes s := trace_of_ordered ord
  have codeBase : out / 2 = 4 + s.nodes.length := by
    change outputCode s p.flip / 2 = _
    rw [preimage_out tr, Forward.xor_bit_base]
    exact drop.last_base ord beforeLast
  let c : Model := ⟨s.nodes,negative out⟩
  refine ⟨c,one,tr.projected_ordered,drop.projected_live ord active beforeLast,rfl,?_⟩
  change out = 2 * (4 + s.nodes.length) + (negative out).toNat
  unfold negative
  rw [Forward.port_phase]
  omega
end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift.FreeNormalize

abbrev Input := Fin 5 → Bool

end L127597.Fixed597.Lift.FreeNormalize

namespace L127597.Fixed597.Lift.Forward

open L127597.Fixed597
open L127597.Fixed597.Lift

def shiftPort (cut port : Nat) : Nat := if cut < port / 2 then port - 2 else port

def shiftPair (cut : Nat) (p : PortPair) : PortPair := (shiftPort cut p.1, shiftPort cut p.2)

def shiftCode (cut code : Nat) : Nat :=
  if code < 2 then code else 2 + shiftPort cut (code - 2)

theorem readBit_erase (old : List Bool) {cut port : Nat} (clear : port / 2 ≠ cut) :
    readBit (old.eraseIdx cut) (shiftPort cut port) = readBit old port := by
  by_cases later : cut < port / 2
  · have base : (port - 2) / 2 = port / 2 - 1 := by omega
    have parity : (port - 2) % 2 = port % 2 := by omega
    have enough : cut ≤ port / 2 - 1 := by omega
    have inc : port / 2 - 1 + 1 = port / 2 := by omega
    simp only [shiftPort, later, ite_true, readBit, base, parity, List.getD_eq_getElem?_getD,
      List.getElem?_eraseIdx_of_ge enough, inc]
  · have left : port / 2 < cut := by omega
    simp only [shiftPort, later, ite_false, readBit, List.getD_eq_getElem?_getD,
      List.getElem?_eraseIdx_of_lt left]

theorem readCode_erase (old : List Bool) {cut code : Nat} (safe : code / 2 ≠ cut + 1) :
    readCode (old.eraseIdx cut) (shiftCode cut code) = readCode old code := by
  by_cases raw : code < 2
  · simp [shiftCode,readCode,raw]
  · have excludes : (code - 2) / 2 ≠ cut := by omega
    have size : ¬2 + shiftPort cut (code - 2) < 2 := by omega
    simpa [shiftCode,readCode,raw,size] using readBit_erase old excludes

theorem unused_ports {nodes : List PortPair} {cut : Nat} (no : ¬used nodes cut) {g : PortPair}
    (inNodes : g ∈ nodes) : g.1 / 2 ≠ cut ∧ g.2 / 2 ≠ cut := by
  rcases g with ⟨a,b⟩
  exact ⟨fun h => no ⟨a,b,inNodes,Or.inl h⟩, fun h => no ⟨a,b,inNodes,Or.inr h⟩⟩

theorem erase_fold (nodes : List PortPair) (old : List Bool) {cut : Nat}
    (within : cut < old.length) (no : ¬used nodes cut) :
    wires (nodes.map (shiftPair cut)) (old.eraseIdx cut) = (wires nodes old).eraseIdx cut := by
  induction nodes generalizing old with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨ha,hb⟩ := unused_ports no (g := g) List.mem_cons_self
    have noRest : ¬ used rest cut := by
      rintro ⟨a,b,m,r⟩
      exact no ⟨a,b,List.mem_cons_of_mem _ m,r⟩
    have agrees :
        (evalStep old g).eraseIdx cut = evalStep (old.eraseIdx cut) (shiftPair cut g) := by
      simp only [evalStep, List.eraseIdx_append_of_lt_length within, shiftPair,
        readBit_erase old ha, readBit_erase old hb]
    have newBound : cut < (evalStep old g).length := by
      simp [evalStep]
      omega
    simpa only [wires,List.map_cons,List.foldl_cons,agrees] using ih (evalStep old g) newBound noRest

theorem wires_append (first second : List PortPair) (input : List Bool) :
    wires (first ++ second) input = wires second (wires first input) := by simp [wires]

theorem remove_unused {nodes : List PortPair} {j code : Nat}
    (atNode : j < nodes.length) (notRead : ¬used nodes (4 + j))
    (notOut : code / 2 ≠ 5 + j) :
    ∃ (reduced : List PortPair) (code' : Nat), reduced.length + 1 = nodes.length ∧
      ∀ x : Fin 4 → Bool,
        readCode (wires reduced (List.ofFn x)) code' = readCode (wires nodes (List.ofFn x)) code := by
  let front := nodes.take j
  let tail := nodes.drop (j + 1)
  let g := nodes[j]
  let cut := 4 + j
  have agrees : front ++ g :: tail = nodes := by
    change nodes.take j ++ nodes[j] :: nodes.drop (j+1) = nodes
    rw [← List.drop_eq_getElem_cons atNode, List.take_append_drop]
  have frontSize : front.length = j := by simp [front, Nat.le_of_lt atNode]
  have past : ¬used tail cut := by
    rintro ⟨a,b,hm,rel⟩
    apply notRead
    refine ⟨a,b,?_,rel⟩
    rw [← agrees]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
  refine ⟨front ++ tail.map (shiftPair cut), shiftCode cut code, ?_, ?_⟩
  · have length := congrArg List.length agrees
    simp at length ⊢
    omega
  · intro x
    let before := wires front (List.ofFn x)
    have atCut : before.length = cut := by
      simp [before,cut,wires_size,frontSize]
    have remove : (evalStep before g).eraseIdx cut = before := by
      unfold evalStep
      rw [← atCut, List.eraseIdx_append_of_length_le (Nat.le_refl _)]
      simp
    have able : cut < (evalStep before g).length := by simp [evalStep,atCut]
    have eq := erase_fold tail (evalStep before g) able past
    rw [remove] at eq
    rw [← agrees, wires_append, wires_append]
    change readCode (wires (tail.map (shiftPair cut)) before) (shiftCode cut code) =
      readCode (wires tail (evalStep before g)) code
    rw [eq]
    exact readCode_erase _ (by simpa [cut,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using notOut)

theorem output_bound {full : Model} (ord : ordered 5 full.nodes) :
    outputCode (restrict full.nodes) full.flip < 2 * (5 + (restrict full.nodes).nodes.length) := by
  let s := restrict full.nodes
  have walk := trace_of_ordered ord
  have size : 0 < s.aliases.length := by rw [aliases_len]; omega
  have prior : s.aliases.getLastD 0 ∈ s.aliases := by
    rw [getLastD_lookup, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem ..
  have bound : s.aliases.getLastD 0 < 2 * (5 + s.nodes.length) := walk.alias_bounds _ prior
  have same : (outputCode s full.flip) / 2 = (s.aliases.getLastD 0) / 2 := by
    unfold outputCode
    exact xor_bit_base ..
  change outputCode s full.flip < 2 * (5 + s.nodes.length)
  omega

theorem minimum_last {nodes : List PortPair} {code : Nat}
    (size : nodes.length = 6) (fits : code < 2 * (5 + nodes.length))
    (computes : ∀ x : Fin 4 → Bool, readCode (wires nodes (List.ofFn x)) code = target20ad x) :
    code / 2 = 4 + nodes.length := by
  by_contra! early
  have low : code < 2 * (4 + nodes.length) := by omega
  induction nodes using List.reverseRecOn with
  | nil => simp at size
  | append_singleton prev last _ =>
    have computes' (x : Fin 4 → Bool) :
        readCode (wires prev (List.ofFn x)) code = target20ad x := by
      have known := computes x
      rw [wires_snoc,evalStep] at known
      have cap : code < 2 * ((wires prev (List.ofFn x)).length + 1) := by
        simpa [wires_size,Nat.add_assoc] using low
      rw [readCode_preserved _ cap] at known
      exact known
    have tooMany := core_binary_floor excluded computes'
    simp at size
    omega

private def row (r : Fin 16) (i : Fin 4) : Bool := r.val.testBit i.val

private theorem essential_pin (pin : Fin 4) :
    ∃ x y : Fin 16, (List.ofFn (row x)).eraseIdx pin.val = (List.ofFn (row y)).eraseIdx pin.val ∧
      target20ad (row x) ≠ target20ad (row y) := by
  fin_cases pin
  · exact ⟨0,1,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,3,by decide +kernel,by decide +kernel⟩
  · exact ⟨0,4,by decide +kernel,by decide +kernel⟩
  · exact ⟨0,8,by decide +kernel,by decide +kernel⟩

theorem minimum_live {nodes : List PortPair} {code : Nat}
    (size : nodes.length = 6) (last : code / 2 = 4 + nodes.length)
    (computes : ∀ x : Fin 4 → Bool, readCode (wires nodes (List.ofFn x)) code = target20ad x) :
    live 4 nodes := by
  intro wire earlier
  by_contra unused
  by_cases raw : wire < 4
  · obtain ⟨x,y,matchIn,opposed⟩ := essential_pin ⟨wire,raw⟩
    have after (r : Fin 16) :
        readCode (wires (nodes.map (shiftPair wire)) ((List.ofFn (row r)).eraseIdx wire))
            (shiftCode wire code) = target20ad (row r) := by
      rw [erase_fold _ _ (by simpa using raw) unused,readCode_erase _ (by omega)]
      exact computes _
    have left := after x
    change (List.ofFn (row x)).eraseIdx wire = (List.ofFn (row y)).eraseIdx wire at matchIn
    rw [matchIn] at left
    exact opposed (left.symm.trans (after y))
  · let gate := wire - 4
    have eq : 4 + gate = wire := by omega
    obtain ⟨shorter,code',length,preserved⟩ := remove_unused (nodes := nodes) (j := gate) (code := code)
      (by omega) (by rwa [eq]) (by omega)
    have enough : 6 ≤ shorter.length := core_binary_floor excluded (fun x => (preserved x).trans (computes x))
    omega

theorem eval_lastCode (model : Model) (x : Fin 4 → Bool) :
    readCode (wires model.nodes (List.ofFn x)) (lastCode model) = eval model (List.ofFn x) := by
  have index : lastCode model / 2 = 4 + model.nodes.length := by
    unfold lastCode
    cases model.flip <;> simp <;> omega
  have neg : (lastCode model % 2 == 1) = model.flip := by
    unfold lastCode
    cases model.flip <;> simp
  rw [eval,readCode_formula,index,neg, getLastD_lookup, wires_size,List.length_ofFn]
  simp

theorem restrict_to_core6 {full : Model} (order : ordered 5 full.nodes)
    (reads : live 5 full.nodes) (budget : full.nodes.length ≤ 7)
    (computes : ∀ x : Fin 4 → Bool, eval full (List.ofFn (fixedInput false x)) = target20ad x) :
    ∃ core : Model, core.nodes.length = 6 ∧ ordered 4 core.nodes ∧ live 4 core.nodes ∧
      (∀ x : Fin 4 → Bool, eval core (List.ofFn x) = target20ad x) ∧ lifts full core := by
  let r := restrict full.nodes
  let code := outputCode r full.flip
  have restricted (x : Fin 4 → Bool) :
      readCode (wires r.nodes (List.ofFn x)) code = target20ad x :=
    (eval_restricted order x).trans (computes x)
  have floor := core_binary_floor excluded restricted
  have less : r.nodes.length < full.nodes.length := restrict_smaller order reads
  have size : r.nodes.length = 6 := by omega
  have last : code / 2 = 4 + r.nodes.length :=
    minimum_last size (output_bound order) restricted
  let core : Model := ⟨r.nodes,code % 2 == 1⟩
  have codeEq : code = lastCode core := by
    change code = 2 * (4 + r.nodes.length) + (code % 2 == 1).toNat
    rw [port_phase,← last]
    omega
  have computeCore (x : Fin 4 → Bool) : eval core (List.ofFn x) = target20ad x := by
    rw [← eval_lastCode core x, ← codeEq]
    exact restricted x
  exact ⟨core,size,restrict_ordered order,minimum_live size last restricted,
    computeCore,rfl,codeEq⟩

end L127597.Fixed597.Lift.Forward

namespace L127597.Fixed597.Lift.FreeNormalize

open L127597.Fixed597 L127597.Fixed597.Lift L127597.Fixed597.Lift.Forward
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem ordered_prefix {front suffix : List PortPair} (ok : Lift.ordered 5 (front ++ suffix)) :
    Lift.ordered 5 front := by
  intro i a b found
  have cap := (List.getElem?_eq_some_iff.mp found).1
  exact ok i a b (by rwa [List.getElem?_append_left cap])

private theorem shift_bound {cut a b limit : Nat} (sep : a / 2 < b / 2)
    (cap : b / 2 < limit + 1) (inside : cut ≤ limit)
    (ha : a / 2 ≠ cut) (hb : b / 2 ≠ cut) :
    (shiftPort cut a) / 2 < (shiftPort cut b) / 2 ∧ (shiftPort cut b) / 2 < limit := by
  unfold shiftPort
  split <;> split <;> omega

private theorem ordered_after_removal {front tail : List PortPair} {evicted : PortPair}
    (ord : Lift.ordered 5 (front ++ evicted :: tail)) (no : ¬ used tail (5 + front.length)) :
    Lift.ordered 5 (front ++ tail.map (shiftPair (5 + front.length))) := by
  intro i a b atNew
  by_cases early : i < front.length
  · rw [List.getElem?_append_left early] at atNew
    exact (ordered_prefix ord) i a b atNew
  · let j := i - front.length
    have larger : front.length ≤ i := Nat.le_of_not_gt early
    rw [List.getElem?_append_right larger,List.getElem?_map] at atNew
    change tail[j]?.map (shiftPair (5 + front.length)) = some (a,b) at atNew
    cases found : tail[j]? with
    | none => simp [found] at atNew
    | some pair =>
      obtain ⟨l,r⟩ := pair
      have relation : shiftPair (5 + front.length) (l,r) = (a,b) :=
        Option.some.inj (by simpa only [found,Option.map_some] using atNew)
      have source : (front ++ evicted :: tail)[i+1]? = some (l,r) := by
        rw [List.getElem?_append_right (by omega), show i + 1 - front.length = j + 1 by omega]
        exact found
      obtain ⟨less,bound⟩ := ord _ _ _ source
      have member : (l,r) ∈ tail := List.mem_of_getElem? found
      obtain ⟨fixed1,fixed2⟩ := unused_ports no member
      have shifts := shift_bound (cut := 5 + front.length) (limit := 5 + i)
        less (by omega) (by omega) fixed1 fixed2
      change (shiftPair (5 + front.length) (l,r)).1 / 2 <
        (shiftPair (5 + front.length) (l,r)).2 / 2 ∧
        (shiftPair (5 + front.length) (l,r)).2 / 2 < 5 + i at shifts
      simpa only [relation] using shifts

private theorem shifted_code_bound {width cut code : Nat} (inside : cut < width)
    (range : code < 2 * (width + 1)) (safe : code / 2 ≠ cut + 1) :
    shiftCode cut code < 2 * width := by
  unfold shiftCode shiftPort
  split
  · omega
  · split <;> omega

theorem shorten_unused {nodes : List PortPair} {j code : Nat} (ordered : Lift.ordered 5 nodes)
    (count : j < nodes.length) (valid : code < 2 * (6 + nodes.length))
    (inert : ¬ used nodes (5 + j)) (out : code / 2 ≠ 6 + j) :
    ∃ (shorter : List PortPair) (code' : Nat),
      shorter.length + 1 = nodes.length ∧ Lift.ordered 5 shorter ∧ code' < 2 * (6 + shorter.length) ∧
      ∀ x : Input, readCode (Lift.wires shorter (List.ofFn x)) code' =
        readCode (Lift.wires nodes (List.ofFn x)) code := by
  let front := nodes.take j
  let tail := nodes.drop (j + 1)
  let evicted := nodes[j]
  let cut := 5 + j
  let shorter := front ++ tail.map (shiftPair cut)
  have frame : front ++ evicted :: tail = nodes := by
    change nodes.take j ++ nodes[j] :: nodes.drop (j+1) = nodes
    rw [←List.drop_eq_getElem_cons count,List.take_append_drop]
  have frontSize : front.length = j := by simp [front, Nat.le_of_lt count]
  have unusedTail : ¬ used tail cut := by
    rintro ⟨a,b,seen,id⟩
    apply inert
    refine ⟨a,b,?_,id⟩
    rw [← frame]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ seen)
  have shorterSize : shorter.length + 1 = nodes.length := by
    have len := congrArg List.length frame
    simp [shorter] at len ⊢
    omega
  have still : Lift.ordered 5 shorter := by
    have original : Lift.ordered 5 (front ++ evicted :: tail) := frame.symm ▸ ordered
    have quiet : ¬used tail (5 + front.length) := by simpa only [frontSize] using unusedTail
    simpa only [frontSize,cut,shorter] using ordered_after_removal original quiet
  have pushed := shifted_code_bound (width := 5 + nodes.length) (cut := cut)
    (code := code) (by omega) (by omega) (by omega)
  refine ⟨shorter,shiftCode cut code,shorterSize,still,by omega,?_⟩
  intro x
  let before := Lift.wires front (List.ofFn x)
  have on : before.length = cut := by simp [before,cut,wires_size,frontSize]
  have same : (evalStep before evicted).eraseIdx cut = before := by
    unfold evalStep
    rw [← on,List.eraseIdx_append_of_length_le (Nat.le_refl _)]
    simp
  have cap : cut < (evalStep before evicted).length := by simp [evalStep,on]
  have flow := erase_fold tail (evalStep before evicted) cap unusedTail
  rw [same] at flow
  rw [← frame]
  change readCode (Lift.wires shorter (List.ofFn x)) (shiftCode cut code) =
    readCode (Lift.wires (front ++ evicted :: tail) (List.ofFn x)) code
  simp only [shorter,wires_append]
  change readCode (Lift.wires (tail.map (shiftPair cut)) before) (shiftCode cut code) =
    readCode (Lift.wires tail (evalStep before evicted)) code
  rw [flow]
  exact readCode_erase _ (by omega)

def Essential (f : Input → Bool) : Prop :=
  ∀ pin : Fin 5, ∃ x y : Input,
    (List.ofFn x).eraseIdx pin.val = (List.ofFn y).eraseIdx pin.val ∧ f x ≠ f y

theorem unused_input {f : Input → Bool} (essential : Essential f)
    {nodes : List PortPair} {code : Nat} (pin : Fin 5) (unused : ¬ used nodes pin.val)
    (safe : code / 2 ≠ pin.val + 1)
    (observes : ∀ x : Input, readCode (Lift.wires nodes (List.ofFn x)) code = f x) : False := by
  obtain ⟨x,y,agree,apart⟩ := essential pin
  have seen (z : Input) :
      readCode (Lift.wires (nodes.map (shiftPair pin.val)) ((List.ofFn z).eraseIdx pin.val))
          (shiftCode pin.val code) = f z := by
    rw [erase_fold _ _ (by simpa using pin.isLt) unused,readCode_erase _ safe]
    exact observes z
  have first := seen x
  rw [agree] at first
  exact apart (first.symm.trans (seen y))

private def Candidate (f : Input → Bool) (n : Nat) : Prop :=
  ∃ (nodes : List PortPair) (code : Nat), nodes.length = n ∧ Lift.ordered 5 nodes ∧
    code < 2 * (6 + nodes.length) ∧
    ∀ x : Input, readCode (Lift.wires nodes (List.ofFn x)) code = f x

theorem minimal_signed {f : Input → Bool} {n : Nat} (essential : Essential f)
    {nodes : List PortPair} {code : Nat} (legal : Lift.ordered 5 nodes)
    (cap : nodes.length ≤ n) (limit : code < 2 * (6 + nodes.length))
    (evals : ∀ x : Input, readCode (Lift.wires nodes (List.ofFn x)) code = f x) :
    ∃ model : Model, model.nodes.length ≤ n ∧ Lift.ordered 5 model.nodes ∧ live 5 model.nodes ∧
      ∀ x : Input, eval model (List.ofFn x) = f x := by
  classical
  have start : ∃ k, Candidate f k := ⟨nodes.length,nodes,code,rfl,legal,limit,evals⟩
  obtain ⟨core,address,exactSize,order,bounded,computes⟩ := Nat.find_spec start
  have minimum : core.length ≤ n := by
    have h := Nat.find_min' start (show Candidate f nodes.length from ⟨nodes,code,rfl,legal,limit,evals⟩)
    omega
  have nonempty : core ≠ [] := by
    intro empty
    have blank (pin : Fin 5) : ¬ used core pin.val := by
      intro u
      obtain ⟨_,_,wire,_⟩ := u
      simp [empty] at wire
    by_cases one : address / 2 = 1
    · exact unused_input essential 1 (blank 1) (by simpa [one]) computes
    · exact unused_input essential 0 (blank 0) (by simpa using one) computes
  have least (someNodes : List PortPair) (someCode : Nat) (ord : Lift.ordered 5 someNodes)
      (boolCode : someCode < 2 * (6 + someNodes.length))
      (correct : ∀ x : Input, readCode (Lift.wires someNodes (List.ofFn x)) someCode = f x) :
      core.length ≤ someNodes.length := by
    rw [exactSize]
    exact Nat.find_min' start ⟨someNodes,someCode,rfl,ord,boolCode,correct⟩
  have terminal : address / 2 = 5 + core.length := by
    by_contra! notFinal
    have low : address < 2 * (5 + core.length) := by omega
    obtain ⟨prior,last,frame⟩ : ∃ (prior : List PortPair) (last : PortPair),
        core = prior ++ [last] := by
      induction core using List.reverseRecOn with
      | nil => contradiction
      | append_singleton front p ih => exact ⟨front,p,rfl⟩
    have ord := ordered_prefix (front := prior) (suffix := [last]) (frame ▸ order)
    have value (x : Input) : readCode (Lift.wires prior (List.ofFn x)) address = f x := by
      have h := computes x
      rw [frame,wires_snoc,evalStep] at h
      have safe : address < 2 * ((Lift.wires prior (List.ofFn x)).length + 1) := by
        simp [frame,wires_size] at low ⊢
        omega
      rw [readCode_preserved _ safe] at h
      exact h
    have shorterLim : address < 2 * (6 + prior.length) := by simp [frame] at low; omega
    have tooShort := least prior address ord shorterLim value
    simp [frame] at tooShort
  have reaches : live 5 core := by
    intro wire prior
    by_contra empty
    by_cases raw : wire < 5
    · exact unused_input essential ⟨wire,raw⟩ empty (by change address / 2 ≠ wire + 1; omega) computes
    · let j := wire - 5
      have eq : 5+j = wire := by omega
      obtain ⟨short,code',size,ord,bound,observes⟩ := shorten_unused order (j := j)
        (by omega) bounded (by rwa [eq]) (by omega)
      have minimal := least short code' ord bound (fun x => (observes x).trans (computes x))
      omega
  let model : Model := ⟨core,address % 2 == 1⟩
  refine ⟨model,minimum,order,reaches,?_⟩
  intro x
  have observed := computes x
  rw [readCode_formula,terminal] at observed
  simp only [eval,model,getLastD_lookup,wires_size,List.length_ofFn]
  simpa using observed

end L127597.Fixed597.Lift.FreeNormalize

namespace L127597.Fixed597.Lift

theorem step_aliases_length (state : Restriction) (gate : PortPair) :
    (step state gate).aliases.length = state.aliases.length + 1 := by
  unfold step
  dsimp only
  split <;> simp

theorem restrict_aliases_length_from (nodes : List PortPair) (state : Restriction) :
    (nodes.foldl step state).aliases.length = state.aliases.length + nodes.length := by
  induction nodes generalizing state with
  | nil => rfl
  | cons gate nodes ih =>
    rw [List.foldl_cons, ih, step_aliases_length]
    simp
    omega

theorem restrict_aliases_length (nodes : List PortPair) :
    (restrict nodes).aliases.length = 5 + nodes.length :=
  restrict_aliases_length_from nodes initial

theorem grows (front : Restriction) (rest : List PortPair) :
    ∃ tail, (rest.foldl step front).nodes = front.nodes ++ tail ∧ tail.length ≤ rest.length := by
  induction rest generalizing front with
  | nil => exact ⟨[], by simp⟩
  | cons g rest ih =>
    obtain ⟨tail, out, cap⟩ := ih (step front g)
    change ∃ more, (rest.foldl step (step front g)).nodes = front.nodes ++ more ∧ _
    rw [out]
    unfold step
    dsimp only
    split
    · refine ⟨tail, rfl, ?_⟩
      simp only [List.length_cons]
      omega
    · refine ⟨arrange (resolve front.aliases g.1 - 2) (resolve front.aliases g.2 - 2) :: tail, by simp, ?_⟩
      simp only [List.length_cons]
      omega

theorem some_requires_base (aliases : List Nat) (port : Nat) :
    resolve aliases port / 2 = aliases.getD (port/2) 0 / 2 := by
  have div (n : Nat) : n >>> 1 = n / 2 := by
    rw [Nat.shiftRight_eq_div_pow]
  have low : (port % 2) >>> 1 = 0 := by rw [div]; omega
  rw [← div, ← div, resolve, Nat.shiftRight_xor_distrib, low, Nat.xor_zero]

theorem erasable_case {a b old : Nat} (simply : simpler a b = some old) :
    a < 2 ∨ b < 2 ∨ a/2 = b/2 := by
  by_contra! impossible
  have a0 : a ≠ 0 := by omega
  have b0 : b ≠ 0 := by omega
  have a1 : a ≠ 1 := by omega
  have b1 : b ≠ 1 := by omega
  have d : a ≠ b := fun eq => impossible.2.2 (congrArg (·/2) eq)
  simp [simpler, a0, b0, a1, b1, d, impossible.2.2] at simply

theorem erase_member {aliases : List Nat} {a b result : Nat}
    (ordered : a/2 < b/2) (earlier : b/2 < aliases.length)
    (reduces : simpler (resolve aliases a) (resolve aliases b) = some result) :
    (a,b) ∈ eraseCandidates aliases := by
  have condition : aliases.getD (b/2) 0 < 2 ∨ aliases.getD (a/2) 0 < 2 ∨
      aliases.getD (a/2) 0 / 2 = aliases.getD (b/2) 0 / 2 := by
    rcases erasable_case reduces with ha | hb | he
    · right; left
      have eq := some_requires_base aliases a
      omega
    · left
      have eq := some_requires_base aliases b
      omega
    · right; right
      simpa only [some_requires_base] using he
  unfold eraseCandidates
  apply List.mem_flatMap.mpr
  refine ⟨b/2, List.mem_range.mpr earlier, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a/2, List.mem_filter.mpr ⟨List.mem_range.mpr ordered, ?_⟩, ?_⟩
  · simpa [or_assoc] using condition
  · have p : a = 2*(a/2) ∨ a = 2*(a/2)+1 := by omega
    have q : b = 2*(b/2) ∨ b = 2*(b/2)+1 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rcases p with p | p <;> rcases q with q | q <;> tauto

theorem expansion_member {aliases : List Nat} {actual projected : Nat}
    (earlier : actual / 2 < aliases.length) (eq : resolve aliases actual = projected + 2) :
    actual ∈ expansions aliases projected := by
  let wire := actual / 2
  let code := aliases[wire]'earlier
  have picked : (code,wire) ∈ aliases.zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    exact List.getElem?_eq_some_iff.mpr ⟨earlier,rfl⟩
  have value : code ^^^ (actual % 2) = projected + 2 := by
    simpa only [resolve, List.getD_eq_getElem _ _ earlier] using eq
  unfold expansions
  apply List.mem_filterMap.mpr
  refine ⟨(code,wire),picked,?_⟩
  dsimp only
  by_cases even : actual % 2 = 0
  · have yes : code = projected + 2 := by simpa [even] using value
    rw [if_pos yes]
    congr 1
    dsimp [wire]
    omega
  · have odd : actual % 2 = 1 := by omega
    rw [odd] at value
    have no : code ≠ projected + 2 := by
      intro same
      have bit := congrArg (fun n => n.testBit 0) value
      rw [Nat.testBit_xor, same] at bit
      cases known : (projected + 2).testBit 0 <;> simp [known] at bit
    rw [if_neg no, if_pos value]
    congr 1
    dsimp [wire]
    omega

theorem unchanged_ports {aliases : List Nat} {l r : Nat}
    (orderedPorts : l/2 < r/2)
    (meaning : simpler (resolve aliases l) (resolve aliases r) = none) :
    let chosen := arrange (resolve aliases l - 2) (resolve aliases r - 2)
    ∃ a b, arrange a b = (l,r) ∧
      resolve aliases a = chosen.1 + 2 ∧ resolve aliases b = chosen.2 + 2 ∧
      (a = l ∨ a = r) ∧ (b = l ∨ b = r) := by
  have lower : 2 ≤ resolve aliases l ∧ 2 ≤ resolve aliases r := by
    by_contra h
    have hcases : resolve aliases l < 2 ∨ resolve aliases r < 2 := by omega
    rcases hcases with left | right
    · have lCases : resolve aliases l = 0 ∨ resolve aliases l = 1 := by omega
      rcases lCases with hc | hc
      · simp [simpler, hc] at meaning
      · by_cases zero : resolve aliases r = 0 <;> simp [simpler, hc, zero] at meaning
    · have rCases : resolve aliases r = 0 ∨ resolve aliases r = 1 := by omega
      rcases rCases with hc | hc
      · simp [simpler, hc] at meaning
      · by_cases zero : resolve aliases l = 0 <;> by_cases one : resolve aliases l = 1 <;>
          simp [simpler, hc, zero, one] at meaning
  have lr : l ≤ r := by omega
  dsimp only
  by_cases order : resolve aliases l ≤ resolve aliases r
  · refine ⟨l,r,by simp [arrange,lr],?_,?_,Or.inl rfl,Or.inr rfl⟩ <;>
      simp [arrange, min_eq_left (by omega : resolve aliases l - 2 ≤ resolve aliases r - 2),
        max_eq_right (by omega : resolve aliases l - 2 ≤ resolve aliases r - 2)] <;> omega
  · refine ⟨r,l,by simp [arrange,lr],?_,?_,Or.inr rfl,Or.inl rfl⟩ <;>
      simp [arrange, min_eq_right (by omega : resolve aliases r - 2 ≤ resolve aliases l - 2),
        max_eq_left (by omega : resolve aliases r - 2 ≤ resolve aliases l - 2)] <;> omega

def stateOf (nodes : List PortPair) : SearchState := nodes.foldl advance searchInitial

theorem stateOf_snoc (front : List PortPair) (gate : PortPair) :
    stateOf (front ++ [gate]) = advance (stateOf front) gate := by simp [stateOf, List.foldl_append]

theorem stateOf_projected (nodes : List PortPair) : (stateOf nodes).projected = restrict nodes := by
  induction nodes using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre gate ih =>
    rw [stateOf_snoc]
    simp [advance, ih, restrict, List.foldl_append]

theorem stateOf_words (nodes : List PortPair) : (stateOf nodes).words = rightWords nodes := by
  induction nodes using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre gate ih =>
    rw [stateOf_snoc]
    simp [advance, ih, rightWords, List.foldl_append]

theorem stateOf_reversed (nodes : List PortPair) : (stateOf nodes).reversed = nodes.reverse := by
  induction nodes using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre gate ih =>
    rw [stateOf_snoc]
    simp [advance, ih]

theorem stateOf_uses (nodes : List PortPair) (i : Nat) :
    (stateOf nodes).read.testBit i = true ↔ used nodes i := by
  induction nodes using List.reverseRecOn with
  | nil => simp [stateOf, searchInitial, used]
  | append_singleton pre gate ih =>
    rw [stateOf_snoc]
    simp only [advance, markUsed, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, ih]
    obtain ⟨a,b⟩ := gate
    simp only [used, List.mem_append, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ((present | ha) | hb)
      · rcases present with ⟨p,q,shape,support⟩
        exact ⟨p,q,Or.inl shape,support⟩
      · exact ⟨a,b,Or.inr ⟨rfl,rfl⟩,Or.inl (by omega)⟩
      · exact ⟨a,b,Or.inr ⟨rfl,rfl⟩,Or.inr (by omega)⟩
    · rintro ⟨p,q,pairAt,whereUsed⟩
      rcases pairAt with old | ⟨rfl,rfl⟩
      · exact Or.inl (Or.inl ⟨p,q,old,whereUsed⟩)
      · rcases whereUsed with h | h
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inr (by omega)

theorem used_within {nodes : List PortPair} {i : Nat} (ports : ordered 5 nodes)
    (read : used nodes i) : i < 5 + nodes.length - 1 := by
  obtain ⟨a,b,mem,side⟩ := read
  obtain ⟨j,index,here⟩ := List.getElem_of_mem mem
  have get : nodes[j]? = some (a,b) := by rw [List.getElem?_eq_getElem index, here]
  have bounds := ports j a b get
  rcases side with rfl | rfl <;> omega

theorem stateOf_all_read {nodes : List PortPair} (ports : ordered 5 nodes) (all : live 5 nodes) :
    (stateOf nodes).read = (1 <<< ((stateOf nodes).projected.aliases.length - 1)) - 1 := by
  rw [stateOf_projected, restrict_aliases_length]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 5 + nodes.length - 1
  · rw [decide_eq_true h]
    exact (stateOf_uses ..).mpr (all i (by omega))
  · rw [decide_eq_false h]
    apply Bool.eq_false_iff.mpr
    intro seen
    exact h (used_within ports ((stateOf_uses ..).mp seen))

def frontOrdered (nodes : List PortPair) : Prop :=
  ∀ pre gate remaining, nodes = pre ++ gate :: remaining → remaining ≠ [] →
    ∀ prev, pre.getLast? = some prev → key prev ≤ key gate

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

private theorem fast_gate_at {nodes front rest : List PortPair} {gate : PortPair}
    (shape : nodes = front ++ gate :: rest) : nodes[front.length]? = some gate := by
  rw [shape, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem fast_moves_in_order {mode : Bool} {nodes front rest : List PortPair} {gate : PortPair}
    (shape : nodes = front ++ gate :: rest) (sorted : mode = true → frontOrdered nodes) :
    (mode && rest.length != 0 && !inOrder (stateOf front) gate) = false := by
  cases select : mode
  · rfl
  by_cases none : rest.length = 0
  · simp [none]
  have respects : inOrder (stateOf front) gate = true := by
    rw [inOrder, stateOf_reversed, List.head?_reverse]
    cases prior : front.getLast? with
    | none => rfl
    | some previous =>
      have ordered := sorted select front gate rest shape (by
        intro empty
        exact none (by simp [empty])) previous prior
      simp [decide_eq_true ordered]
  simp [respects]

private def fullOffers (s : SearchState) := eraseCandidates s.projected.aliases

private theorem follow_fast (allowed : List Model) (coreCode : Nat) (mode : Bool)
    (nodes : List PortPair) (ports : ordered 5 nodes) (sorted : mode = true → frontOrdered nodes)
    (rest : List PortPair) {front pending : List PortPair} (shape : nodes = front ++ rest)
    (records : (restrict nodes).nodes = (stateOf front).projected.nodes ++ pending)
    (checked : checkAux fullOffers allowed coreCode mode rest.length pending (stateOf front) = true) :
    admissibleTail allowed coreCode (stateOf nodes) = true := by
  induction rest generalizing front pending with
  | nil =>
    have equal : nodes = front := by simpa using shape
    have merged : (restrict nodes).nodes ++ [] = (restrict nodes).nodes ++ pending := by
      simpa only [List.append_nil, stateOf_projected, ← equal] using records
    have empty : [] = pending := List.append_cancel_left merged
    simpa [checkAux, ← empty, equal] using checked
  | cons gate rest ih =>
    obtain ⟨a,b⟩ := gate
    let s := stateOf front
    let next := advance s (a,b)
    have bounds := ports front.length a b (fast_gate_at shape)
    have width : s.projected.aliases.length = 5 + front.length := by
      rw [stateOf_projected, restrict_aliases_length]
    have continuation : (rest.foldl step next.projected).nodes = (restrict nodes).nodes := by
      change (rest.foldl step (step s.projected (a,b))).nodes = _
      rw [shape, restrict, List.foldl_append, List.foldl_cons, stateOf_projected]
      rfl
    obtain ⟨remaining, appendTo, enough⟩ := grows next.projected rest
    have survived : (restrict nodes).nodes = next.projected.nodes ++ remaining := continuation.symm.trans appendTo
    have allowedBranch := fast_moves_in_order shape sorted
    change (mode && rest.length != 0 && !inOrder s (a,b)) = false at allowedBranch
    have allows : ¬ ((mode = true ∧ (rest.length != 0) = true) ∧ (!inOrder s (a,b)) = true) := by
      have h : ¬ (mode && rest.length != 0 && !inOrder s (a,b)) = true := by simp [allowedBranch]
      simpa only [Bool.and_eq_true] using h
    have trajectory : nodes = (front ++ [(a,b)]) ++ rest := by simpa using shape
    have stateNext : stateOf (front ++ [(a,b)]) = next := stateOf_snoc front (a,b)
    have withoutFinish : (restrict nodes).nodes = (stateOf (front ++ [(a,b)])).projected.nodes ++ remaining :=
      stateNext ▸ survived
    change checkAux fullOffers allowed coreCode mode (rest.length + 1) pending s = true at checked
    simp only [checkAux, Bool.and_eq_true] at checked
    cases reduction : simpler (resolve s.projected.aliases a) (resolve s.projected.aliases b) with
    | some erased =>
      have same : next.projected.nodes = s.projected.nodes := by
        simp [next, advance, step, reduction]
      have pendingEq : pending = remaining := List.append_cancel_left (records.symm.trans (survived.trans (by rw [same])))
      have needsErase : pending.length < rest.length + 1 := by rw [pendingEq]; omega
      have hc := checked.2
      rw [ite_eq_left needsErase] at hc
      have possible : (a,b) ∈ fullOffers s := erase_member bounds.1 (by simpa [width] using bounds.2) reduction
      have pass := List.all_eq_true.mp hc (a,b) possible
      have nextCheck : checkAux fullOffers allowed coreCode mode rest.length pending next = true := by
        simpa only [allows, ite_false]
          using pass
      exact ih trajectory withoutFinish (by simpa only [pendingEq, stateNext] using nextCheck)
    | none =>
      let kept : PortPair := arrange (resolve s.projected.aliases a - 2) (resolve s.projected.aliases b - 2)
      have extra : next.projected.nodes = s.projected.nodes ++ [kept] := by
        simp [next, advance, step, reduction, kept]
      have pendingEq : pending = kept :: remaining := by
        have joined : s.projected.nodes ++ pending = s.projected.nodes ++ kept :: remaining := by
          simpa only [extra, List.append_assoc, List.singleton_append] using records.symm.trans survived
        exact List.append_cancel_left joined
      obtain ⟨l,r,pairEq,left,right,hl,hr⟩ := unchanged_ports bounds.1 reduction
      have lEarly : l / 2 < s.projected.aliases.length := by
        rw [width]
        rcases hl with rfl | rfl <;> omega
      have rEarly : r / 2 < s.projected.aliases.length := by
        rw [width]
        rcases hr with rfl | rfl <;> omega
      have leftListed : l ∈ expansions s.projected.aliases kept.1 := expansion_member lEarly left
      have rightListed : r ∈ expansions s.projected.aliases kept.2 := expansion_member rEarly right
      have hc := checked.1
      rw [pendingEq] at hc
      have pass := List.all_eq_true.mp (List.all_eq_true.mp hc l leftListed) r rightListed
      have nextCheck : checkAux fullOffers allowed coreCode mode rest.length remaining next = true := by
        simpa only [pairEq, allows, ite_false] using pass
      exact ih trajectory withoutFinish (by simpa only [stateNext] using nextCheck)

theorem checked_lift {allowed : List Model} {mode : Bool}
    {full core : Model} (checked : checkLift allowed full.nodes.length mode core = true)
    (ports : ordered 5 full.nodes) (all : live 5 full.nodes) (sorted : mode = true → frontOrdered full.nodes)
    (certified : lifts full core) (right : rightOutput (rightWords full.nodes) full.flip = rightTable) :
    full ∈ allowed := by
  have run := follow_fast allowed (lastCode core) mode full.nodes ports sorted full.nodes
    (front := []) (pending := core.nodes) (by simp) certified.1 checked
  have reached : outputCode (stateOf full.nodes).projected full.flip = lastCode core := by
    simpa only [stateOf_projected] using certified.2
  have observed : rightOutput (stateOf full.nodes).words full.flip = rightTable := by
    simpa only [stateOf_words] using right
  unfold admissibleTail at run
  simp only [stateOf_all_read ports all, beq_self_eq_true, ite_true] at run
  have isBool : full.flip ∈ [false,true] := by cases full.flip <;> decide
  have final := List.all_eq_true.mp run full.flip isBool
  simp only [reached, observed, beq_self_eq_true, Bool.and_self, ite_true, stateOf_reversed,
    List.reverse_reverse] at final
  obtain ⟨candidate, listed, exact⟩ := List.any_eq_true.mp final
  rw [decide_eq_true_eq] at exact
  have equal : candidate = full := exact
  exact equal ▸ listed

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift.FreeNormalize

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L127597.Fixed597 L127597.Fixed597.Lift L127597.Fixed597.Lift.Forward

def quotient (x : Input) : Bool := (0xa280aa8d : Nat).testBit (tableIndex x)

private def row (r : Fin 32) : Input := fun pin => r.val.testBit pin.val

theorem quotient_essential : Essential quotient := by
  intro pin
  fin_cases pin
  · exact ⟨row 0,row 1,by decide +kernel,by decide +kernel⟩
  · exact ⟨row 1,row 3,by decide +kernel,by decide +kernel⟩
  · exact ⟨row 0,row 4,by decide +kernel,by decide +kernel⟩
  · exact ⟨row 0,row 8,by decide +kernel,by decide +kernel⟩
  · exact ⟨row 0,row 16,by decide +kernel,by decide +kernel⟩

theorem quotient_zero : ∀ x : Fin 4 → Bool, quotient (fixedInput false x) = target20ad x := by
  decide +kernel

theorem quotient_one : ∀ x : Fin 4 → Bool,
    quotient (fixedInput true x) = rightTable.testBit (tableIndex x) := by
  decide +kernel

end L127597.Fixed597.Lift.FreeNormalize

namespace L127597.Fixed597.Lift.GraftPin

open Forward PEqualNP.MetaComplexity

private theorem alias_prefix (before after : List PortPair) {w : Nat}
    (early : w < 5 + before.length) :
    aliasAt (restrict (before ++ after)) w = aliasAt (restrict before) w := by
  induction after using List.reverseRecOn with
  | nil => simp
  | append_singleton rest last ih =>
    rw [← List.append_assoc, restrict_snoc,
      step_keeps_alias _ _ (by rw [aliases_len, List.length_append]; omega)]
    exact ih

private theorem getNew {α : Type} (xs : List α) (new fallback : α) :
    (xs ++ [new]).getD xs.length fallback = new := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
  simp

theorem signals_size (ns : List PortPair) (mate : Nat) (choose : Nat → Bool)
    (x : Fin 4 → Bool) : (graftSignals ns mate choose x).length = 4 + ns.length := by
  induction ns using List.reverseRecOn with
  | nil => simp [graftSignals]
  | append_singleton ns gate ih => simp [graftSignals_snoc, graftStep, ih, Nat.add_assoc]

def choice (p : Model) (d i : Nat) : Bool :=
  let j := if i < d then i else i+1
  p.nodes[j]?.any fun g => g.1/2 == 5+d || g.2/2 == 5+d

private theorem patch_eq {l r target : Nat} {left right : Prop}
    [Decidable left] [Decidable right] (distinct : l/2 ≠ r/2)
    (atLeft : left → l/2 = target/2) (atRight : right → r/2 = target/2) :
    (decide (left ∨ right) && (l/2 == target/2)) = true ↔ left := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨here | there,eq⟩
    · exact here
    · exact (distinct (eq.trans (atRight there).symm)).elim
  · exact fun h => ⟨Or.inl h, atLeft h⟩

private theorem graft_port (old new : List Bool) (s : Restriction) (patch : Bool)
    (port mate d : Nat) (proper : 2 ≤ resolve s.aliases port)
    (selected : (patch && ((resolve s.aliases port - 2)/2 == mate/2)) = true ↔ port/2 = 5+d)
    (atDrop : port/2 = 5+d → aliasAt s (port/2) = mate + 2)
    (zero : port/2 = 5+d → old.getD (port/2) false = false)
    (same : port/2 ≠ 5+d → readCode new (aliasAt s (port/2)) = old.getD (port/2) false) :
    graftRead mate patch new (resolve s.aliases port - 2) = readBit old port := by
  by_cases src : port/2 = 5+d
  · have polarity : negative (resolve s.aliases port - 2) = (negative (mate+2) ^^ negative port) :=
      (resolved_port _ proper).2.trans (by rw [resolve_from, resolved_sign, atDrop src])
    have sign : negative (mate+2) = negative mate := by
      unfold negative
      rw [show (mate+2) % 2 = mate % 2 by omega]
    rw [sign] at polarity
    unfold graftRead readBit
    rw [if_pos (selected.mpr src), zero src]
    change (negative (resolve s.aliases port - 2) ^^ negative mate) = (false ^^ negative port)
    rw [polarity]
    cases negative mate <;> cases negative port <;> rfl
  · unfold graftRead
    rw [if_neg (fun h => src (selected.mp h))]
    rw [← show readCode new (resolve s.aliases port) = readBit new (resolve s.aliases port - 2)
      from if_neg (Nat.not_lt.mpr proper), resolve_read]
    change (readCode new (aliasAt s (port/2)) ^^ _) = _
    rw [same src]
    rfl

private theorem graft_arrange (mate : Nat) (patch : Bool) (new : List Bool) (l r : Nat) :
    (graftRead mate patch new (arrange l r).1 && graftRead mate patch new (arrange l r).2) =
      (graftRead mate patch new l && graftRead mate patch new r) := by
  rcases le_total l r with h | h
  · simp only [arrange, min_eq_left h, max_eq_right h]
  · simp only [arrange, min_eq_right h, max_eq_left h, Bool.and_comm]

private structure Agrees (p : Model) (d mate : Nat) (x : Fin 4 → Bool)
    (ns : List PortPair) : Prop where
  count : (restrict ns).nodes.length + (if d < ns.length then 1 else 0) = ns.length
  byWire : ∀ w < 5 + ns.length, w ≠ 2 → w ≠ 5+d →
    readCode (graftSignals (restrict ns).nodes mate (choice p d) x) (aliasAt (restrict ns) w) =
      (wires ns (List.ofFn (fixedInput true x))).getD w false
  zero : d < ns.length → (wires ns (List.ofFn (fixedInput true x))).getD (5+d) false = false

private theorem prefix_agrees {p : Model} {d a b : Nat} (drop : UniquePinDrop p d a b)
    (ord : ordered 5 p.nodes) (x : Fin 4 → Bool) (mate : Nat)
    (matched : aliasAt (restrict p.nodes) (5+d) = mate + 2)
    (ns : List PortPair) (pre : ∃ tail, p.nodes = ns ++ tail) :
    Agrees p d mate x ns := by
  induction ns using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [restrict, initial], ?_, by simp⟩
    intro w early nopin _
    simp only [List.length_nil, Nat.add_zero] at early
    interval_cases w <;> simp_all [restrict, initial, graftSignals, aliasAt, wires,
      readCode, readBit, fixedInput]
  | append_singleton front gate ih =>
    obtain ⟨l,r⟩ := gate
    obtain ⟨tail, shape⟩ := pre
    have split : p.nodes = front ++ (l,r)::tail := by simpa [List.append_assoc] using shape
    have entry : p.nodes[front.length]? = some (l,r) := by simp [split]
    have ports := ord front.length l r entry
    have lower : l/2 < 5 + front.length := by omega
    have upper : r/2 < 5 + front.length := ports.2
    have stable (w : Nat) (early : w < 5 + front.length) :
        aliasAt (restrict p.nodes) w = aliasAt (restrict front) w := by
      rw [split, alias_prefix _ _ early]
    have prior := ih ⟨(l,r)::tail, split⟩
    let s := restrict front
    let old := wires front (List.ofFn (fixedInput true x))
    let new := graftSignals s.nodes mate (choice p d) x
    let val := readBit old l && readBit old r
    have preOrd : ordered 5 front := by
      intro j u v present
      apply ord j u v
      rwa [split,List.getElem?_append_left (List.getElem?_eq_some_iff.mp present).1]
    have oldSize : old.length = 5 + front.length := by simp [old, wires_size]
    have newSize : new.length = 4 + s.nodes.length := signals_size _ _ _ _
    have orig : wires (front ++ [(l,r)]) (List.ofFn (fixedInput true x)) = old ++ [val] :=
      wires_snoc _ _ _
    have keepOld {w : Nat} (early : w < 5 + front.length) :
        (old ++ [val]).getD w false = old.getD w false :=
      List.getD_append _ _ _ _ (oldSize ▸ early)
    have keepAlias {w : Nat} (early : w < 5 + front.length) :
        aliasAt (restrict (front ++ [(l,r)])) w = aliasAt s w := by
      rw [restrict_snoc, step_keeps_alias _ _ (by rwa [aliases_len])]
    have resolved (port : Nat) (early : port/2 < 5 + front.length) :
        resolve (restrict p.nodes).aliases port = resolve s.aliases port := by
      rw [resolve_from, resolve_from, stable _ early]
    by_cases hit : front.length = d
    · have pair := entry
      rw [hit] at pair
      have pin : l = 5 ∨ r = 5 := by
        obtain ⟨el,er⟩ := Prod.mk.inj (Option.some.inj (pair.symm.trans drop.entry))
        simpa only [el,er] using drop.negativePin
      have valZero : val = false := by
        have fixed : readBit old 5 = false := by
          change (old.getD 2 false ^^ true) = false
          rw [show old.getD 2 false = true from right_pin front x]
          rfl
        rcases pin with h | h <;> simp [val,h,fixed]
      have raw : aliasAt s 2 = 0 := (trace_of_ordered preOrd).raw_alias (by decide)
      have pinCode : resolve s.aliases 5 = 1 := by simp [resolve_from, raw]
      have effect : ∃ code, dropResult s (l,r) = some code := by
        rcases pin with h | h
        · exact simpler_const_left (by rw [h,pinCode]; decide)
        · exact simpler_const_right (by rw [h,pinCode]; decide)
      obtain ⟨c, cut⟩ := effect
      have remains : (restrict (front ++ [(l,r)])).nodes = s.nodes := by
        rw [restrict_snoc]
        change (step s (l,r)).nodes = s.nodes
        have reduces : simpler (resolve s.aliases l) (resolve s.aliases r) = some c := cut
        simp [step, reduces]
      refine ⟨?_, ?_, ?_⟩
      · have ct := prior.count
        change s.nodes.length + (if d < front.length then 1 else 0) = front.length at ct
        simp only [remains, List.length_append, List.length_singleton]
        rw [if_pos (by omega : d < front.length+1)]
        rw [if_neg (by omega : ¬ d < front.length)] at ct
        omega
      · intro w within noPin noDrop
        simp only [List.length_append,List.length_singleton] at within
        have early : w < 5 + front.length := by omega
        rw [orig,keepOld early,remains,keepAlias early]
        exact prior.byWire w early noPin noDrop
      · intro _
        rw [orig,show 5+d = old.length by omega,getNew,valZero]
    · have kept : dropResult s (l,r) = none := by
        have h := drop.kept entry hit
        unfold dropResult at h ⊢
        rwa [resolved _ lower, resolved _ upper] at h
      obtain ⟨pl,pr,different⟩ := keeps_distinct kept
      change 2 ≤ resolve s.aliases l at pl
      change 2 ≤ resolve s.aliases r at pr
      change resolve s.aliases l / 2 ≠ resolve s.aliases r / 2 at different
      let lp := resolve s.aliases l - 2
      let rp := resolve s.aliases r - 2
      let reduced := arrange lp rp
      have appended : (restrict (front ++ [(l,r)])).nodes = s.nodes ++ [reduced] := by
        rw [restrict_snoc]
        change (step s (l,r)).nodes = s.nodes ++ [reduced]
        simp [step, show simpler (resolve s.aliases l) (resolve s.aliases r) = none from kept,
          reduced, lp, rp]
      have ct := prior.count
      change s.nodes.length + (if d < front.length then 1 else 0) = front.length at ct
      have nextIdx : (if s.nodes.length < d then s.nodes.length else s.nodes.length + 1) =
          front.length := by
        by_cases older : d < front.length
        · rw [if_pos older] at ct
          rw [if_neg (by omega)]
          exact ct
        · rw [if_neg older] at ct
          rw [if_pos (by omega)]
          omega
      have selected : choice p d s.nodes.length = decide (l/2 = 5+d ∨ r/2 = 5+d) := by
        by_cases hl : l/2 = 5+d <;> by_cases hr : r/2 = 5+d <;>
          simp [choice, nextIdx, entry, hl, hr]
      have aliasDrop (port : Nat) (small : port/2 < 5 + front.length) (src : port/2 = 5+d) :
          aliasAt s (port/2) = mate + 2 := by rw [← stable _ small, src, matched]
      have noPin (port : Nat) (reads : port = l ∨ port = r) : port/2 ≠ 2 := by
        rcases reads with rfl | rfl
        · exact fun e => hit (drop.only_read entry (Or.inl e) ord)
        · exact fun e => hit (drop.only_read entry (Or.inr e) ord)
      have distinct : lp/2 ≠ rp/2 := by dsimp [lp,rp]; omega
      have base (port : Nat) (small : port/2 < 5 + front.length)
          (src : port/2 = 5+d) : (resolve s.aliases port - 2)/2 = mate/2 := by
        have e := resolve_base s.aliases port
        change (resolve s.aliases port)/2 = aliasAt s (port/2)/2 at e
        rw [aliasDrop port small src] at e
        omega
      have left := graft_port old new s (choice p d s.nodes.length) l mate d pl
        (by rw [selected]; exact patch_eq distinct (base l lower) (base r upper))
        (aliasDrop l lower) (fun e => by rw [e]; exact prior.zero (by omega))
        (fun e => prior.byWire _ lower (noPin l (Or.inl rfl)) e)
      have right := graft_port old new s (choice p d s.nodes.length) r mate d pr
        (by
          have exchange : decide (l/2 = 5+d ∨ r/2 = 5+d) =
              decide (r/2 = 5+d ∨ l/2 = 5+d) := by simp only [or_comm]
          rw [selected,exchange]
          exact patch_eq distinct.symm (base r upper) (base l lower))
        (aliasDrop r upper) (fun e => by rw [e]; exact prior.zero (by omega))
        (fun e => prior.byWire _ upper (noPin r (Or.inr rfl)) e)
      have edited : graftSignals (restrict (front ++ [(l,r)])).nodes mate (choice p d) x =
          new ++ [val] := by
        rw [appended, graftSignals_snoc]
        unfold graftStep
        rw [graft_arrange]
        change new ++ [graftRead mate (choice p d s.nodes.length) new lp &&
          graftRead mate (choice p d s.nodes.length) new rp] = _
        rw [left,right]
      refine ⟨?_, ?_, ?_⟩
      · have same : (d < front.length+1) = (d < front.length) := propext (by omega)
        simp only [appended,List.length_append,List.length_singleton,same]
        omega
      · intro w within noRaw noDrop
        rw [orig,edited]
        simp only [List.length_append,List.length_singleton] at within
        by_cases early : w < 5 + front.length
        · rw [keepOld early, keepAlias early]
          have limit : aliasAt s w < 2 * (new.length + 1) := by
            rw [newSize]
            have valid : w < s.aliases.length := by rwa [aliases_len]
            have mem : aliasAt s w ∈ s.aliases := by
              rw [aliasAt,List.getD_eq_getElem _ _ valid]
              exact List.getElem_mem ..
            have bound : aliasAt s w < 2 * (5 + s.nodes.length) :=
              (trace_of_ordered preOrd).alias_bounds _ mem
            omega
          rw [readCode_preserved _ limit]
          exact prior.byWire w early noRaw noDrop
        · have atNew : w = s.aliases.length := by dsimp [s]; rw [aliases_len]; omega
          rw [restrict_snoc, atNew, step_new_alias, kept, Option.getD_none]
          have oldIdx : s.aliases.length = old.length := by simp [s, aliases_len, oldSize]
          rw [oldIdx,getNew,show 5 + s.nodes.length = new.length + 1 by omega,readCode_at_new]
      · intro isPast
        have earlier : d < front.length := by simp at isPast; omega
        rw [orig, keepOld (by omega), prior.zero earlier]

theorem of_unique_drop {p core : Model} {d a b : Nat} (drop : UniquePinDrop p d a b)
    (ord : ordered 5 p.nodes) (lifted : lifts p core)
    (right : ∀ x : Fin 4 → Bool, eval p (List.ofFn (fixedInput true x)) =
      rightTable.testBit (tableIndex x)) : Grafted core := by
  let s := restrict p.nodes
  let code := aliasAt s (5+d)
  let mate := code - 2
  have proper : 2 ≤ code := drop.nonconstant
  have matched : aliasAt (restrict p.nodes) (5+d) = mate+2 := by
    change code = code - 2 + 2
    omega
  have valid : 5+d < s.aliases.length := by
    have inside := drop.inside
    simp [s, aliases_len]
    omega
  have mem : code ∈ s.aliases := by
    change aliasAt s (5+d) ∈ s.aliases
    rw [aliasAt,List.getD_eq_getElem _ _ valid]
    exact List.getElem_mem ..
  have limit : code < 2 * (5 + s.nodes.length) := (trace_of_ordered ord).alias_bounds code mem
  obtain ⟨nodes, out⟩ := lifted
  have beforeLast := drop.before_last (by
    refine ⟨fun _ => false, fun i => (3 : Nat).testBit i.val, ?_⟩
    rw [right,right]
    decide +kernel)
  have endIndex : 4 + p.nodes.length ≠ 5+d := by omega
  refine ⟨mate, by rw [← nodes]; change mate < 2 * (4 + s.nodes.length); dsimp [mate]; omega,
    choice p d, ?_⟩
  intro x
  have ag := prefix_agrees drop ord x mate matched p.nodes ⟨[], by simp⟩
  have signed := ag.byWire (4 + p.nodes.length) (by omega) (by omega) endIndex
  change readCode (graftSignals s.nodes mate (choice p d) x) (aliasAt s (4+p.nodes.length)) =
    (wires p.nodes (List.ofFn (fixedInput true x))).getD (4+p.nodes.length) false at signed
  have formula : outputCode s p.flip = lastCode core := out
  rw [preimage_out (trace_of_ordered ord)] at formula
  have value := readCode_flip (graftSignals s.nodes mate (choice p d) x)
    (aliasAt s (4+p.nodes.length)) p.flip
  rw [formula,signed,nodes] at value
  have left : readCode (graftSignals core.nodes mate (choice p d) x) (lastCode core) =
      graftEval core mate (choice p d) x := by
    rw [graftEval, getLastD_lookup, signals_size, readCode_formula]
    unfold lastCode
    have base : (2 * (4 + core.nodes.length) + core.flip.toNat)/2 = 4 + core.nodes.length := by
      cases core.flip <;> simp <;> omega
    have phase : ((2 * (4 + core.nodes.length) + core.flip.toNat)%2 == 1) = core.flip := by
      cases core.flip <;> simp
    rw [base,phase,if_neg (by omega)]
  rw [left] at value
  rw [← right x,eval,getLastD_lookup,wires_size]
  simpa only [List.length_ofFn,show 5 + p.nodes.length - 1 = 4 + p.nodes.length by omega]
    using value

end L127597.Fixed597.Lift.GraftPin

namespace L127597.Fixed597.Lift

open PEqualNP.MetaComplexity L127597.Fixed597 Forward
open FreeNormalize (quotient quotient_essential quotient_zero quotient_one)

def FreeSixVerified : Prop :=
  ∀ core : Model, core.nodes.length = 6 → ordered 4 core.nodes →
    live 4 core.nodes → (∀ x : Fin 4 → Bool, eval core (List.ofFn x) = target20ad x) →
    ¬ Grafted core

theorem nonconstant_cofactor {full : Model} (order : ordered 5 full.nodes)
    (left : ∀ x : Fin 4 → Bool, eval full (List.ofFn (fixedInput false x)) = target20ad x) :
    2 ≤ outputCode (restrict full.nodes) full.flip := by
  by_contra! small
  have constant (x : Fin 4 → Bool) : target20ad x = (outputCode (restrict full.nodes) full.flip == 1) := by
    have equal := (eval_restricted order x).trans (left x)
    simpa [readCode, small] using equal.symm
  have varies : target20ad (fun _ => false) ≠ target20ad (fun i => i.val == 0) := by decide +kernel
  exact varies ((constant _).trans (constant _).symm)

theorem no_small_signed (closed : FreeSixVerified)
    {nodes : List PortPair} {code : Nat} (order : ordered 5 nodes) (budget : nodes.length ≤ 7)
    (valid : code < 2 * (6 + nodes.length))
    (correct : ∀ x : Fin 5 → Bool, readCode (wires nodes (List.ofFn x)) code = quotient x) : False := by
  obtain ⟨full, size, ports, needed, sees⟩ :=
    FreeNormalize.minimal_signed quotient_essential order budget valid correct
  have left (x : Fin 4 → Bool) : eval full (List.ofFn (fixedInput false x)) = target20ad x :=
    (sees (fixedInput false x)).trans (quotient_zero x)
  have right (x : Fin 4 → Bool) :
      eval full (List.ofFn (fixedInput true x)) = rightTable.testBit (tableIndex x) :=
    (sees (fixedInput true x)).trans (quotient_one x)
  obtain ⟨core, exactSize, sorted, all, reads, lifted⟩ := restrict_to_core6 ports needed size left
  have projectedSize : (restrict full.nodes).nodes.length = 6 := by rw [lifted.1, exactSize]
  have strict := restrict_smaller ports needed
  have exactOrig : full.nodes.length = 7 := by omega
  obtain ⟨d,a,b,drop⟩ := unique_pin_drop ports needed (by omega) (nonconstant_cofactor ports left)
  exact closed core exactSize sorted all reads (GraftPin.of_unique_drop drop ports lifted right)

theorem live_from_aig (closed : FreeSixVerified) {p : Aig.Projection} {paid : Nat}
    (ok : Aig.Admissible p paid) : live 5 p.nodes := by
  intro w earlier
  by_contra unused
  have values (x : Fin 5 → Bool) : readCode (wires p.nodes (List.ofFn x)) (lastOfFive p) = quotient x :=
    (code_from_aig p x).trans (ok.computes x)
  have base : lastOfFive p / 2 = 5 + p.nodes.length := by unfold lastOfFive; cases p.flip <;> simp <;> omega
  by_cases input : w < 5
  · exact FreeNormalize.unused_input quotient_essential ⟨w,input⟩ unused (by change _ ≠ w+1; omega) values
  · have same : 5 + (w - 5) = w := by omega
    have bound : lastOfFive p < 2 * (6 + p.nodes.length) := by omega
    obtain ⟨shorter, output, len, sorted, bounded, keeps⟩ :=
      FreeNormalize.shorten_unused (j := w - 5) ok.ordered (by omega) bound
        (by rwa [same]) (by omega)
    exact no_small_signed closed sorted (by have original := ok.length; omega) bounded
      (fun x => (keeps x).trans (values x))

end L127597.Fixed597.Lift

namespace L127597.Aig.BinaryOrder

open PEqualNP.MetaComplexity

structure Logical (p : Projection) : Prop where
  length : p.nodes.length = 8
  ordered : ∀ j l r, p.nodes[j]? = some (l, r) → l / 2 < r / 2 ∧ r / 2 < 5 + j
  computes : ∀ x : Fin 5 → Bool, evalAig p x = (0xa280aa8d : Nat).testBit (tableIndex x)

theorem Logical.ofAdmissible {p : Projection} {phases : Nat} (ok : Admissible p phases) : Logical p :=
  ⟨ok.length, ok.ordered, ok.computes⟩

def nodeAt (p : Projection) (i : Nat) : Nat × Nat := p.nodes[i]?.getD (0, 0)

def key (p : Nat × Nat) : Nat := 32 * p.2 + p.1

def FrontOrdered (p : Projection) : Prop :=
  ∀ j < 6, key (nodeAt p j) ≤ key (nodeAt p (j + 1))

end L127597.Aig.BinaryOrder

namespace L127597.Aig.BinaryOrder

def transpose (first index : Nat) : Nat :=
  if index = first then first + 1 else if index = first + 1 then first else index

theorem transpose_fixed {first index : Nat} (left : index ≠ first) (right : index ≠ first + 1) :
    transpose first index = index := L127597.OrderMove.transpose_fixed left right

theorem transpose_early {first index : Nat} (earlier : index < first) :
    transpose first index = index := L127597.OrderMove.transpose_early earlier

theorem transpose_bound {first index limit : Nat} (swapped : first + 1 < limit) (valid : index < limit) :
    transpose first index < limit := L127597.OrderMove.transpose_bound swapped valid

theorem transpose_wire (cut i : Nat) : transpose (5 + cut) (5 + i) = 5 + transpose cut i :=
  L127597.OrderMove.transpose_wire 5 cut i

@[simp] theorem transpose_twice (first index : Nat) : transpose first (transpose first index) = index :=
  L127597.OrderMove.transpose_twice first index

def moveLiteral (cut literal : Nat) : Nat :=
  2 * transpose (5 + cut) (literal / 2) + literal % 2

@[simp] theorem move_base (cut literal : Nat) :
    moveLiteral cut literal / 2 = transpose (5 + cut) (literal / 2) :=
  L127597.OrderMove.move_base 5 cut literal

@[simp] theorem move_sign (cut literal : Nat) : moveLiteral cut literal % 2 = literal % 2 :=
  L127597.OrderMove.move_sign 5 cut literal

def reorderPair (a b : Nat) : Nat × Nat := if a / 2 < b / 2 then (a,b) else (b,a)

def movePair (cut : Nat) (p : Nat × Nat) : Nat × Nat :=
  reorderPair (moveLiteral cut p.1) (moveLiteral cut p.2)

def exchange (p : Projection) (cut : Nat) : Projection :=
  let nodes := L127597.OrderMove.exchange 5 8 p.nodes cut
  ⟨p.flip, nodes⟩

@[simp] theorem exchange_length (p : Projection) (cut : Nat) : (exchange p cut).nodes.length = 8 :=
  L127597.OrderMove.exchange_length 5 8 p.nodes cut

theorem exchange_at (p : Projection) (cut i : Nat) (inside : i < 8) :
    nodeAt (exchange p cut) i = movePair cut (nodeAt p (transpose cut i)) :=
  L127597.OrderMove.exchange_at p.nodes cut i inside

theorem at_exists {p : Projection} (length : p.nodes.length = 8) {i : Nat} (inside : i < 8) :
    p.nodes[i]? = some (nodeAt p i) :=
  L127597.OrderMove.at_exists (by simpa [length] using inside)

theorem Logical.ports {p : Projection} (ok : Logical p) {i : Nat} (inside : i < 8) :
    (nodeAt p i).1 / 2 < (nodeAt p i).2 / 2 ∧ (nodeAt p i).2 / 2 < 5 + i :=
  L127597.OrderMove.ports ok.ordered (by simpa [ok.length] using inside)

def Independent (p : Projection) (cut : Nat) : Prop := (nodeAt p (cut + 1)).2 / 2 < 5 + cut

theorem independent_of_decrease {p : Projection} (ok : Logical p) {cut : Nat} (before : cut < 6)
    (decrease : key (nodeAt p (cut + 1)) < key (nodeAt p cut)) : Independent p cut := by
  have earlier := ok.ports (by omega : cut < 8)
  have later := ok.ports (by omega : cut + 1 < 8)
  unfold key at decrease
  unfold Independent
  omega

private theorem exchange_ports {p : Projection} (ok : Logical p) {cut i : Nat}
    (before : cut < 6) (inside : i < 8) (independent : Independent p cut) :
    (nodeAt (exchange p cut) i).1 / 2 < (nodeAt (exchange p cut) i).2 / 2 ∧
      (nodeAt (exchange p cut) i).2 / 2 < 5 + i :=
  L127597.OrderMove.exchange_ports ok.length ok.ordered (by omega) inside independent

private theorem exchange_ordered {p : Projection} (ok : Logical p) {cut : Nat}
    (before : cut < 6) (independent : Independent p cut) :
    L127597.Fixed597.Lift.ordered 5 (exchange p cut).nodes :=
  L127597.OrderMove.exchange_ordered ok.length ok.ordered (by omega) independent

private theorem exchange_before {p : Projection} (ok : Logical p) {cut i : Nat}
    (before : cut < 6) (prior : i < cut) : nodeAt (exchange p cut) i = nodeAt p i :=
  L127597.OrderMove.exchange_before ok.length ok.ordered (by omega) prior

private theorem exchange_first {p : Projection} (ok : Logical p) {cut : Nat} (before : cut < 6)
    (independent : Independent p cut) : nodeAt (exchange p cut) cut = nodeAt p (cut + 1) :=
  L127597.OrderMove.exchange_first ok.length ok.ordered (by omega) independent

theorem exchange_logical {p : Projection} (ok : Logical p) {cut : Nat}
    (before : cut < 6) (independent : Independent p cut) : Logical (exchange p cut) where
  length := exchange_length p cut
  ordered := exchange_ordered ok before independent
  computes := by
    intro x
    rw [← L127597.Fixed597.Lift.eval_from_aig (exchange p cut) x, ← ok.computes x,
      ← L127597.Fixed597.Lift.eval_from_aig p x]
    exact L127597.OrderMove.exchange_eval (p := L127597.Fixed597.Lift.fromAig p)
      (next := L127597.Fixed597.Lift.fromAig (exchange p cut)) ok.length ok.ordered (by omega : cut + 2 < 8)
      rfl rfl (exchange_ordered ok before independent) x

private def frontKeys (p : Projection) : List Nat :=
  (List.range 7).map fun i => key (nodeAt p i)

def frontWeight (p : Projection) : Nat := L127597.OrderMove.score (frontKeys p)

theorem exchange_decreases {p : Projection} (ok : Logical p) {cut : Nat} (before : cut < 6)
    (decrease : key (nodeAt p (cut + 1)) < key (nodeAt p cut)) :
    frontWeight (exchange p cut) < frontWeight p := by
  have independent := independent_of_decrease ok before decrease
  have next := exchange_logical ok before independent
  have lookup (q : Projection) (i : Nat) (inside : i < 7) :
      (frontKeys q)[i]?.getD 0 = key (nodeAt q i) := by
    simp [frontKeys, List.getElem?_range inside]
  apply L127597.OrderMove.score_drop (cut := cut)
  · simp [frontKeys]
  · simp [frontKeys]; omega
  · intro i prior
    rw [lookup _ _ (by omega), lookup _ _ (by omega), exchange_before ok before prior]
  · rw [lookup _ _ (by omega), lookup _ _ (by omega), exchange_first ok before independent]
    exact decrease
  · intro k present
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp present
    have hi := List.mem_range.mp member
    have ports := next.ports (by omega : i < 8)
    unfold key
    omega

end L127597.Aig.BinaryOrder

namespace L127597.Aig.BinaryOrder

open L127597.Fixed597.Lift

private def swappedPhase (phases cut : Nat) : Nat := L127597.OrderMove.swappedPhase 8 phases cut

private theorem budget_unchanged {p : Projection} (ok : Logical p) (phases cut : Nat) (front : cut < 6) :
    ((List.range 13).filter (inverted (exchange p cut) (swappedPhase phases cut)).testBit).length =
      ((List.range 13).filter (inverted p phases).testBit).length := by
  have outputWire : (24 + p.flip.toNat) / 2 = 12 := by cases p.flip <;> simp [Bool.toNat]
  have fixed : L127597.OrderMove.transpose (5 + cut) ((24 + p.flip.toNat) / 2) = (24 + p.flip.toNat) / 2 := by
    rw [outputWire]
    exact L127597.OrderMove.transpose_fixed (by omega) (by omega)
  apply L127597.OrderMove.price_count (first := 5 + cut) (by omega)
  intro wire
  rw [full_charged _ _ _ (exchange_length p cut), full_charged _ _ _ ok.length]
  exact L127597.OrderMove.price_reindexed (base := 5) ok.length ok.ordered (by omega)
    phases (24 + p.flip.toNat) wire (by omega) fixed

private theorem output_sign (p : Projection) (phases cut : Nat) (front : cut < 6) :
    output (exchange p cut) (swappedPhase phases cut) % 2 = output p phases % 2 := by
  have phase := L127597.OrderMove.mode_moved 5 8 phases cut 12 (by omega) (by decide)
  rw [L127597.OrderMove.transpose_fixed (by omega : 12 ≠ 5 + cut) (by omega : 12 ≠ 5 + cut + 1)] at phase
  have wire : (24 + p.flip.toNat) / 2 = 12 := by cases p.flip <;> simp [Bool.toNat]
  change (2 * ((24 + p.flip.toNat) / 2) +
      (((24 + p.flip.toNat) % 2 == 1) ^^ false ^^ phaseAt (swappedPhase phases cut) ((24 + p.flip.toNat) / 2)).toNat) % 2 =
    (2 * ((24 + p.flip.toNat) / 2) +
      (((24 + p.flip.toNat) % 2 == 1) ^^ false ^^ phaseAt phases ((24 + p.flip.toNat) / 2)).toNat) % 2
  rw [wire]
  change phaseAt (swappedPhase phases cut) 12 = phaseAt phases 12 at phase
  rw [phase]

theorem sorted_form {p : Projection} {phases : Nat} (ok : Admissible p phases)
    (positive : output p phases % 2 = 0) :
    ∃ next phase, Admissible next phase ∧ output next phase % 2 = 0 ∧ FrontOrdered next := by
  have solve (weight : Nat) : ∀ p phases, frontWeight p = weight → Admissible p phases →
      output p phases % 2 = 0 → ∃ next phase, Admissible next phase ∧ output next phase % 2 = 0 ∧ FrontOrdered next := by
    induction weight using Nat.strong_induction_on with
    | ind weight prior =>
      intro p phases equal ok positive
      by_cases sorted : FrontOrdered p
      · exact ⟨p,phases,ok,positive,sorted⟩
      · unfold FrontOrdered at sorted
        push_neg at sorted
        obtain ⟨cut,front,drop⟩ := sorted
        let logical := Logical.ofAdmissible ok
        let next := exchange_logical logical front (independent_of_decrease logical front drop)
        have admits : Admissible (exchange p cut) (swappedPhase phases cut) :=
          ⟨next.length,next.ordered,L127597.OrderMove.swapped_range 8 phases cut (by omega),
            (budget_unchanged logical phases cut front).trans_le ok.budget,next.computes⟩
        have less := exchange_decreases logical front drop
        rw [equal] at less
        exact prior _ less _ _ rfl admits ((output_sign p phases cut front).trans positive)
  exact solve _ p phases rfl ok positive

end L127597.Aig.BinaryOrder

namespace L127597.Fixed597.Lift

open PEqualNP.MetaComplexity L127597.Fixed597 Forward
open FreeNormalize (quotient quotient_zero quotient_one)

structure CoreCase (p : Aig.Projection) (core : Model) : Prop where
  size : core.nodes.length = 6 ∨ core.nodes.length = 7
  ordered : Lift.ordered 4 core.nodes
  live : Lift.live 4 core.nodes
  computes : ∀ x : Fin 4 → Bool, eval core (List.ofFn x) = target20ad x
  lifts : Lift.lifts (fromAig p) core

theorem original_observes {p : Aig.Projection} {phases : Nat} (ok : Aig.Admissible p phases)
    (x : Fin 5 → Bool) : eval (fromAig p) (List.ofFn x) = quotient x :=
  (eval_from_aig p x).trans (ok.computes x)

theorem right_from_admissible {p : Aig.Projection} {phases : Nat} (ok : Aig.Admissible p phases) :
    rightOutput (rightWords p.nodes) p.flip = rightTable :=
  right_word_of_eval (fromAig p) (fun x =>
    (original_observes ok (fixedInput true x)).trans (quotient_one x))

theorem paid_cases (closed : FreeSixVerified) {p : Aig.Projection} {phases : Nat}
    (ok : Aig.Admissible p phases) : ∃ core : Model, CoreCase p core := by
  let full := fromAig p
  let s := restrict full.nodes
  let out := outputCode s full.flip
  have order : ordered 5 full.nodes := ok.ordered
  have active : live 5 full.nodes := live_from_aig closed ok
  have left (x : Fin 4 → Bool) : eval full (List.ofFn (fixedInput false x)) = target20ad x :=
    (original_observes ok (fixedInput false x)).trans (quotient_zero x)
  have reduced (x : Fin 4 → Bool) : readCode (wires s.nodes (List.ofFn x)) out = target20ad x :=
    (eval_restricted order x).trans (left x)
  have lower : 6 ≤ s.nodes.length := core_binary_floor excluded reduced
  have strict : s.nodes.length < full.nodes.length := restrict_smaller order active
  have count : full.nodes.length = 8 := ok.length
  by_cases six : s.nodes.length = 6
  · have lead : out / 2 = 4 + s.nodes.length := minimum_last six (output_bound order) reduced
    let c : Model := ⟨s.nodes,out % 2 == 1⟩
    have shape : out = lastCode c := by
      change out = 2 * (4 + s.nodes.length) + (out % 2 == 1).toNat
      rw [port_phase, ← lead]
      omega
    refine ⟨c, Or.inl six, restrict_ordered order, minimum_live six lead reduced, ?_, ⟨rfl,shape⟩⟩
    · intro x
      rw [← eval_lastCode c x, ← shape]
      exact reduced x
  · have seven : s.nodes.length = 7 := by omega
    have proper := nonconstant_cofactor order left
    have one : s.nodes.length + 1 = full.nodes.length := by omega
    have right (x : Fin 4 → Bool) :
        eval full (List.ofFn (fixedInput true x)) = rightTable.testBit (tableIndex x) :=
      (original_observes ok (fixedInput true x)).trans (quotient_one x)
    have varies : ∃ x y : Fin 4 → Bool,
        eval full (List.ofFn (fixedInput true x)) ≠ eval full (List.ofFn (fixedInput true y)) := by
      refine ⟨fun _ => false, fun i => (3 : Nat).testBit i.val, ?_⟩
      rw [right,right]
      decide +kernel
    obtain ⟨core, dimension, ports, good, lifted⟩ := restrict_to_one_drop_core order active one proper varies
    have exactSize : core.nodes.length = 7 := by omega
    refine ⟨core, Or.inr exactSize, ports, good, ?_, lifted⟩
    · intro x
      have value := reduced x
      change readCode (wires (restrict full.nodes).nodes (List.ofFn x))
        (outputCode (restrict full.nodes) full.flip) = _ at value
      rw [lifted.1, lifted.2, eval_lastCode] at value
      exact value

theorem front_order_for_lift {p : Aig.Projection} (size : p.nodes.length = 8)
    (sorted : Aig.BinaryOrder.FrontOrdered p) : frontOrdered p.nodes := by
  intro pre gate tail shape nonempty prev previous
  rcases List.eq_nil_or_concat pre with empty | ⟨before,g,last⟩
  · simp [empty] at previous
  have copy : pre = before ++ [g] := by simpa [List.concat_eq_append] using last
  have prevEq : g = prev := by simpa [copy] using previous
  subst g
  have original : p.nodes = before ++ prev :: gate :: tail := by simpa [copy] using shape
  have tailNotEmpty : 0 < tail.length := List.length_pos_iff.mpr nonempty
  have shapeSize := congrArg List.length original
  have beforeSmall : before.length < 6 := by simp [size] at shapeSize; omega
  have readPrev : p.nodes[before.length]? = some prev := by
    rw [original,List.getElem?_append_right (by omega),Nat.sub_self]
    rfl
  have readGate : p.nodes[before.length+1]? = some gate := by
    rw [original,List.getElem?_append_right (by omega)]
    rw [show before.length + 1 - before.length = 1 by omega]
    rfl
  have fact := sorted before.length beforeSmall
  simpa [Aig.BinaryOrder.nodeAt, Aig.BinaryOrder.key, Lift.key, readPrev, readGate] using fact

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

open L127597.Fixed597

def PaidCoreVerified (size : Nat) (check : Model → Bool) : Prop :=
  ∀ c : Model, c.nodes.length = size → ordered 4 c.nodes → live 4 c.nodes →
    (∀ x : Fin 4 → Bool, eval c (List.ofFn x) = target20ad x) →
    (∃ phases < 2 ^ c.nodes.length, cost4 c phases ≤ 2) →
    check c = true

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

def decodeModel (binary packed : Nat) : Model :=
  ⟨(List.range binary).map fun i =>
      ((packed >>> (1 + 10*i)) &&& 31, (packed >>> (6 + 10*i)) &&& 31), packed.testBit 0⟩

def roster (binary : Nat) (codes : List Nat) : List Model := codes.map (decodeModel binary)

def flatChecks (binary : Nat) (codeGroups : List (List Nat))
    (check : Model → Bool) : Bool :=
  codeGroups.all fun group => group.all (fun code => check (decodeModel binary code))

theorem checked_group {binary : Nat} {codeGroups : List (List Nat)} {check : Model → Bool}
    (checked : flatChecks binary codeGroups check = true) {p : Model}
    (listed : p ∈ roster binary codeGroups.flatten) : check p = true := by
  obtain ⟨code, has, rfl⟩ := List.mem_map.mp listed
  obtain ⟨group, inGroups, members⟩ := List.mem_flatten.mp has
  exact List.all_eq_true.mp (List.all_eq_true.mp checked group inGroups) code members

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

def replayFreeSixSingleCodes : List (List Nat) :=
  [[1174272520078164226, 1174272590875918594, 1178775698595721408, 1178775698664859840, 1178775981786738880, 1178775982132431040, 1178776052653631680, 1178776052930185408],
   [1183270923239883010, 1183270994037637378, 1183274900176580800, 1183274900245719232, 1183275183367598272, 1183275183713290432, 1183275254234491072, 1183275254511044800],
   [1187633785378898178, 1187633856176652546, 1187637762315595968, 1187637762384734400, 1187638045506613440, 1187638045852305600, 1187638116373506240, 1187638116650059968],
   [1246325925973596418, 1246329697506361602, 1246330111970705666, 1246330186654482690, 1246330187059233026, 1250750365128204481, 1250754758879748289, 1250763280094863553],
   [1250825127554451718, 1250825127623928000, 1250831093681627329, 1250833290553274560, 1250833296999581888, 1250833574024972480, 1250833644542046400, 1250833648842967232],
   [1250833649113499840, 1255253827591080129, 1255253827725230339, 1255258221342623937, 1255258221476774147, 1255262481950181569, 1255262482084331779, 1255328585997287680],
   [1255328589812007174, 1255328590088898752, 1255330295189158081, 1255332492136229056, 1255332498232654016, 1255332775258044608, 1255332846470693056, 1255332850419636416],
   [1255332850419900608, 1255332850830606594, 1256788887559811264, 1256788887628949696, 1257079158352720064, 1257079158698412224, 1257151726120085696, 1257151726396639424],
   [1257219892025950466, 1257292459724177666, 1259040683283644678, 1259040687100868800, 1259040687371401408, 1259040687444465856, 1259040687444730048, 1259328682319939777],
   [1259328686610712769, 1259328690771462337, 1259328756995668161, 1259330954353445056, 1259403525931739328, 1259403526277431488, 1259469419808227587, 1259469424099000579],
   [1259469428259750147, 1259471696002482434, 1259544259604971776, 1259610231903172867, 1259612433073912066, 1259616473046059201, 1259616610484945155, 1259620871088376001],
   [1259621008527261955, 1259625269000669377, 1259625406439555331, 1259690958512128262, 1259691241980037312, 1259691450281689344, 1259693438373804225, 1259693713182505219],
   [1259695356080896192, 1259695356351428800, 1259695356424493248, 1259695356424757440, 1259695710409402560, 1259695710755094720, 1259695777331216642, 1259695914353244418]]

def replayFreeSixSingleCore : List Model := roster 6 replayFreeSixSingleCodes.flatten

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem replayFreeSixGraftApplied : flatChecks 6 replayFreeSixSingleCodes rejectGrafts = true := by
  simp only [flatChecks, replayFreeSixSingleCodes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem replayFreeSixGraftSound {m : Model} (member : m ∈ replayFreeSixSingleCore) : ¬ Grafted m :=
  reject_grafts_sound (checked_group replayFreeSixGraftApplied member)

end L127597.Fixed597.Lift

namespace L127597.Fixed597.CoreSix

open Lift CoreSeven.CareTrace

theorem fresh_word {core : Model} {front tail : List PortPair} {gate : PortPair}
    (count : core.nodes.length = 6) (shape : core.nodes = front ++ gate :: tail) (truth : computes20ad core) :
    let word := wordRead (leftWords front) gate.1 &&& wordRead (leftWords front) gate.2
    careWord word ≠ 0 ∧ ∀ previous ∈ leftWords front, careWord word ≠ careWord previous := by
  have lower := repeat_floor truth
  have zero : repeats core.nodes = 0 := by omega
  have earlier : repeats (front ++ [gate]) = 0 := by
    have le := repeats_prefix (front ++ [gate]) tail
    rw [← show core.nodes = (front ++ [gate]) ++ tail by simpa using shape, zero] at le
    omega
  let tr := CoreSeven.CareTrace.trace front
  let word := wordRead tr.words gate.1 &&& wordRead tr.words gate.2
  have none : CoreSeven.CareTrace.blocked tr.seen word = false := by
    unfold CoreSeven.CareTrace.repeats at earlier
    rw [CoreSeven.CareTrace.trace_snoc] at earlier
    change tr.repeated + (CoreSeven.CareTrace.blocked tr.seen word).toNat = 0 at earlier
    cases h : CoreSeven.CareTrace.blocked tr.seen word <;> simp [h] at earlier ⊢
  have seen : tr.words = leftWords front := CoreSeven.CareTrace.trace_words front
  have mask : careWord word ≠ 0 ∧ (tr.seen.testBit (careWord word)) = false := by
    simpa [CoreSeven.CareTrace.blocked, CoreSeven.CareTrace.signature, Bool.or_eq_false_iff] using none
  change careWord (wordRead (leftWords front) gate.1 &&& wordRead (leftWords front) gate.2) ≠ 0 ∧ _
  rw [← seen]
  change careWord word ≠ 0 ∧ ∀ previous ∈ tr.words, careWord word ≠ careWord previous
  refine ⟨mask.1, fun prev present same => ?_⟩
  have member : careWord word ∈ tr.words.map careWord := same ▸ List.mem_map_of_mem present
  have on := (CoreSeven.CareTrace.trace_seen front (careWord word)).mpr member
  rw [mask.2] at on
  exact Bool.false_ne_true on

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.CoreSix

open Lift

private theorem bool_options (value : Bool) : value ∈ [false,true] := by cases value <;> decide

theorem terminal_checks {roster : List Model} {state : Prefix} {flip : Bool}
    (checked : checkTail roster state = true) :
    tailChain roster state (packed state) (goalWord flip) flip = true ∧
    tailParallel roster state (packed state) (goalWord flip) flip = true ∧
    tailTriangle roster state (packed state) (goalWord flip) flip = true := by
  have chosen := List.all_eq_true.mp checked flip (bool_options flip)
  simp only [goalWord, Bool.and_eq_true] at chosen ⊢
  exact ⟨chosen.1.1, chosen.1.2, chosen.2⟩

theorem chain_match {roster : List Model} {state : Prefix} {flip nP nQ : Bool} {p : PortPair} {x y : Nat}
    (terms : bounded state) (fit : p ∈ gateChoices 7) (xBefore : x/2 < 7) (yBefore : y/2 < 7)
    (result : supply state x &&& flipWord nQ (supply state y &&& flipWord nP (meet state p)) = goalWord flip)
    (checked : tailChain roster state (packed state) (goalWord flip) flip = true) :
    admitted roster state flip p (y,14 + nP.toNat) (x,16 + nQ.toNat) = true :=
  TailPack.chain_match (large := false) (words := state.words)
    (accepts := admitted roster state flip) terms fit xBefore yBefore result checked

theorem parallel_match {roster : List Model} {state : Prefix} {flip nP nQ : Bool} {p q : PortPair}
    (terms : bounded state) (first : p ∈ gateChoices 7) (second : q ∈ gateChoices 7)
    (result : flipWord nP (meet state p) &&& flipWord nQ (meet state q) = goalWord flip)
    (checked : tailParallel roster state (packed state) (goalWord flip) flip = true) :
    admitted roster state flip p q (14 + nP.toNat,16 + nQ.toNat) = true :=
  TailPack.parallel_match (large := false) (words := state.words)
    (accepts := admitted roster state flip) terms first second result checked

theorem triangle_match {roster : List Model} {state : Prefix} {flip nL nP nQ : Bool} {p : PortPair} {y : Nat}
    (terms : bounded state) (first : p ∈ gateChoices 7) (before : y/2 < 7)
    (result : flipWord nL (meet state p) &&&
      flipWord nQ (flipWord nP (meet state p) &&& supply state y) = goalWord flip)
    (checked : tailTriangle roster state (packed state) (goalWord flip) flip = true) :
    admitted roster state flip p (y,14+nP.toNat) (14 + nL.toNat,16 + nQ.toNat) = true :=
  TailPack.triangle_match (large := false) (words := state.words)
    (accepts := admitted roster state flip) terms first before result checked

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.CoreSix

open Lift

private theorem mask_reads {width : Nat} {nodes : List PortPair}
    (legal : ordered width nodes) (all : live width nodes) :
    (stateOf nodes).read = (1 <<< (width+nodes.length-1)) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : i < width+nodes.length-1
  · rw [decide_eq_true h]
    exact (stateOf_uses ..).mpr (all i (by omega))
  · rw [decide_eq_false h]
    apply Bool.eq_false_iff.mpr
    intro bit
    have bound := prior_last_unused (full := nodes) (pre := nodes) (post := []) (by simp)
      legal ((stateOf_uses ..).mp bit)
    omega

private theorem admitted_mem {roster : List Model} {state : Prefix} {core : Model} {front : List PortPair}
    {a b c : PortPair} (shape : core.nodes = front ++ [a,b,c]) (count : front.length = 3)
    (legal : ordered 4 core.nodes) (usedAll : live 4 core.nodes)
    (reads : state.read = (stateOf front).read) (rev : state.reversed = front.reverse)
    (passed : admitted roster state core.flip a b c = true) : core ∈ roster := by
  have exactRead : markUsed (markUsed (markUsed state.read a) b) c = 511 := by
    have h := mask_reads legal usedAll
    have laid : core.nodes = ((front ++ [a]) ++ [b]) ++ [c] := by simpa using shape
    rw [laid, stateOf_snoc, stateOf_snoc, stateOf_snoc] at h
    simpa [advance, count, reads] using h
  unfold admitted at passed
  simp only [exactRead, beq_self_eq_true, ite_true, rev, List.reverse_reverse, ← shape] at passed
  obtain ⟨w, member, same⟩ := List.any_eq_true.mp passed
  rw [decide_eq_true_eq] at same
  have equal : w = core := same
  exact equal ▸ member

theorem terminal_member {roster : List Model} {state : Prefix} {core : Model} {front : List PortPair}
    {a b c : PortPair} (shape : core.nodes = front ++ [a,b,c]) (count : front.length = 3)
    (legal : ordered 4 core.nodes) (usedAll : live 4 core.nodes) (truth : computes20ad core)
    (stateWords : state.words = leftWords front) (reads : state.read = (stateOf front).read)
    (rev : state.reversed = front.reverse) (checked : checkTail roster state = true) : core ∈ roster := by
  have width : state.words.length = 7 := by rw [stateWords,left_size,count]
  have terms : bounded state := by rw [bounded,stateWords]; exact bounded_words front
  have result := unflipped_word truth
  have unfolded : leftWords core.nodes = [a,b,c].foldl wordStep state.words := by
    simp only [stateWords,leftWords,shape,List.foldl_append]
  rw [unfolded] at result
  have branches := terminal_checks (flip := core.flip) checked
  apply admitted_mem shape count legal usedAll reads rev
  exact TailPack.terminal_accepts (large := false) (accepts := admitted roster state core.flip)
    shape (by simp [count,TailPack.width]) legal usedAll width terms result branches.1 branches.2.1 branches.2.2

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.CoreSix

open Lift

structure StateFits (state : Prefix) (front : List PortPair) : Prop where
  words : state.words = leftWords front
  read : state.read = (stateOf front).read
  reverse : state.reversed = front.reverse
  known : ∀ word, state.seen.testBit word = true ↔ word ∈ state.words.map careWord

theorem initial_fits : StateFits start [] := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro w
  change rawCare.testBit w = true ↔ w ∈ rawWords.map careWord
  rw [show rawWords.map careWord = [101,70,118,120] from by decide +kernel]
  simp only [rawCare, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem preserves_grow {core : Model} {state : Prefix} {front after : List PortPair} {gate : PortPair}
    (exactly : core.nodes.length = 6) (plan : core.nodes = front ++ gate :: after)
    (truth : computes20ad core) (old : StateFits state front) :
    ∃ next, grow state gate = some next ∧ StateFits next (front ++ [gate]) := by
  let word := wordRead state.words gate.1 &&& wordRead state.words gate.2
  let c := careWord word
  have record : c ≠ 0 ∧ ∀ previous ∈ state.words, c ≠ careWord previous := by
    simpa only [word,c,old.words] using fresh_word exactly plan truth
  have unknown : state.seen.testBit c = false := by
    apply Bool.eq_false_iff.mpr
    intro known
    obtain ⟨oldWord, member, h⟩ := List.mem_map.mp ((old.known c).mp known)
    exact record.2 oldWord member h.symm
  let next : Prefix := ⟨state.words ++ [word], state.seen ||| (1 <<< c), markUsed state.read gate,
    gate :: state.reversed⟩
  refine ⟨next, ?_, ?_⟩
  · have nonzero : (c == 0) = false := Bool.eq_false_iff.mpr (fun h => record.1 (beq_iff_eq.mp h))
    change (if c == 0 || (state.seen.testBit c) then none else some next) = some next
    simp [nonzero, unknown]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [next, word, old.words, leftWords, List.foldl_append, wordStep]
    · simp [next, old.read, stateOf_snoc, advance]
    · simp [next, old.reverse]
    · intro x
      change (state.seen ||| (1 <<< c)).testBit x = true ↔ x ∈ (state.words ++ [word]).map careWord
      simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq, old.known, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.symm

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.CoreSix

open Lift

def padded (state : Prefix) : CoreSeven.Prefix :=
  let words := state.words ++ [0]
  ⟨⟨words, 0, 0⟩, state.read ||| (1 <<< state.words.length), words.map CoreSeven.differenceMask, state.reversed⟩

def saturatedSupport (state : Prefix) : Bool :=
  if 6 ≤ state.words.length then CoreSeven.supportTest (padded state) else true

private theorem saturated_signs {core : Model} {front tail : List PortPair}
    (shape : core.nodes = front ++ tail) (legal : ordered 4 core.nodes) (all : live 4 core.nodes)
    (nonempty : tail ≠ []) (filled : (boundaryWires (4+front.length) tail).card = tail.length + 1) :
    ∃ signs : Nat → Bool, ∀ x y : Fin 4 → Bool, eval core (List.ofFn x) = true →
      eval core (List.ofFn y) = false → ∃ w ∈ boundaryWires (4+front.length) tail,
        ((wires front (List.ofFn x)).getD w false ^^ signs w) = true ∧
        ((wires front (List.ofFn y)).getD w false ^^ signs w) = false := by
  let width := 4 + front.length
  let output := width + tail.length - 1
  have linear : (CoreSeven.readers tail).Nodup := boundary_linear shape legal all nonempty filled
  have order : CoreSeven.SuffixOrdered width tail := by
    intro i a b found
    have atFull : core.nodes[front.length + i]? = some (a,b) := by
      rw [shape, List.getElem?_append_right (by omega)]
      simpa using found
    have ports := legal _ _ _ atFull
    exact ⟨ports.1, by dsimp [width]; omega⟩
  obtain ⟨sign, ending, aligned⟩ := CoreSeven.assign_signs tail width core.flip linear order
  refine ⟨sign, ?_⟩
  intro x y hx hy
  let frontX := wires front (List.ofFn x)
  let frontY := wires front (List.ofFn y)
  have before (z : Fin 4 → Bool) : (wires front (List.ofFn z)).length = width := by
    simp [wires_length,width]
  have nonzero : 0 < tail.length := List.length_pos_iff.mpr nonempty
  have past : width ≤ output := by dsimp [output]; omega
  have outInside : output < width + tail.length := by dsimp [output,width]; omega
  by_contra! cannot
  have propagation := CoreSeven.propagate_signs tail (dst := output) (before x) (before y)
    outInside order aligned (fun w older relevant => by
      rcases relevant with reader | last
      · intro positive
        have mem : w ∈ boundaryWires (4+front.length) tail :=
          boundary_mem.mpr ⟨used_iff.mpr reader,older⟩
        exact Bool.eq_true_of_not_eq_false (cannot w mem positive)
      · omega)
  unfold CoreSeven.SignsLE at propagation
  have finalSign : sign output = core.flip := ending
  rw [finalSign] at propagation
  have evaluate (z : Fin 4 → Bool) : eval core (List.ofFn z) =
      ((tail.foldl evalStep (wires front (List.ofFn z))).getD output false ^^ core.flip) := by
    have length : (tail.foldl evalStep (wires front (List.ofFn z))).length = width + tail.length := by
      rw [CoreSeven.length_fold, before z]
    unfold eval
    rw [show wires core.nodes (List.ofFn z) = tail.foldl evalStep (wires front (List.ofFn z)) by
      simp [wires,shape,List.foldl_append]]
    rw [CoreSeven.last_getD, length]
  rw [evaluate] at hx hy
  exact Bool.false_ne_true (hy ▸ propagation hx)

theorem correct_saturation {core : Model} {state : Prefix} {front tail : List PortPair}
    (count : core.nodes.length = 6) (shape : core.nodes = front ++ tail) (nonempty : tail ≠ [])
    (legal : ordered 4 core.nodes) (all : live 4 core.nodes) (truth : computes20ad core)
    (fit : StateFits state front) : saturatedSupport state = true := by
  unfold saturatedSupport
  split
  · let ps := padded state
    let kept := boundaryWires (4+front.length) tail
    let ports := kept.toList
    have stateWidth : state.words.length = 4+front.length := by rw [fit.words,left_size]
    have paddedWidth : ps.words.length = state.words.length + 1 := by simp [ps,padded,CoreSeven.Prefix.words]
    have split : front.length + tail.length = 6 := by simpa [shape] using count
    have cap : 12 - ps.words.length = tail.length + 1 := by omega
    have portsSet : ports.toFinset = kept := by simp [ports]
    have keep (w : Nat) (present : w ∈ ports) : w < state.words.length := by
      rw [stateWidth]
      exact (boundary_mem.mp (Finset.mem_toList.mp present)).2
    have oldWord (w : Nat) (present : w ∈ ports) : ps.words.getD w 0 = (leftWords front).getD w 0 := by
      change (state.words ++ [0]).getD w 0 = _
      rw [List.getD_append _ _ _ _ (keep w present),fit.words]
    have includes : CoreSeven.unread ps ⊆ ports := by
      intro w available
      obtain ⟨position, absent⟩ := List.mem_filter.mp available
      have small := List.mem_range.mp position
      have noBit : (ps.read).testBit w = false := by simpa using absent
      have old : w < state.words.length := by
        by_contra! wrong
        have equal : w = state.words.length := by omega
        rw [equal] at noBit
        simp [ps,padded,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow] at noBit
      have missed : ¬ used front w := by
        intro read
        have yes := (stateOf_uses front w).mpr read
        rw [← fit.read] at yes
        simp [ps,padded,Nat.testBit_or,yes] at noBit
      exact Finset.mem_toList.mpr (must_cross shape all nonempty (stateWidth ▸ old) missed)
    have few : ports.toFinset.card ≤ 12 - ps.words.length := by
      rw [portsSet, cap]
      exact boundary_card shape legal all nonempty
    apply CoreSeven.support_of_ports (state := ps) (ports := ports) rfl few
      (fun w seen => (keep w seen).trans (by omega)) includes
    · intro i j
      obtain ⟨hi,pos⟩ := CoreSeven.good_row i
      obtain ⟨hj,neg⟩ := CoreSeven.bad_row j
      have differ : (0x20ad : Nat).testBit (CoreSeven.goodRow i) ≠
          (0x20ad : Nat).testBit (CoreSeven.badRow j) := by rw [pos,neg]; decide
      obtain ⟨w, present, evidence⟩ := boundary_separates shape nonempty truth
        (a := ⟨_,hi⟩) (b := ⟨_,hj⟩) differ
      have member : w ∈ ports := Finset.mem_toList.mpr present
      exact ⟨w,member, by simpa only [oldWord w member] using evidence⟩
    · intro filled chosen membership
      have exactSize : kept.card = tail.length + 1 := by rwa [portsSet, cap] at filled
      obtain ⟨sign, directed⟩ := saturated_signs shape legal all nonempty exactSize
      apply CoreSeven.checkModes_complete ps.words chosen sign
      apply CoreSeven.all_differences (fun w => CoreSeven.directed_small _ _)
      intro i j
      obtain ⟨hi, pos⟩ := CoreSeven.good_row i
      obtain ⟨hj, neg⟩ := CoreSeven.bad_row j
      let a : Fin 16 := ⟨_,hi⟩
      let b : Fin 16 := ⟨_,hj⟩
      have ea : eval core (List.ofFn (rawInput a)) = true := by
        rw [truth,target20ad,row_number]
        exact pos
      have eb : eval core (List.ofFn (rawInput b)) = false := by
        rw [truth,target20ad,row_number]
        exact neg
      obtain ⟨w,present,turnsOn, turnsOff⟩ := directed _ _ ea eb
      have member : w ∈ ports := Finset.mem_toList.mpr present
      refine ⟨w,(membership w).mpr member,?_⟩
      rw [CoreSeven.directed_at,oldWord w member]
      change (((leftWords front).getD w 0).testBit a.val ^^ sign w) &&
        !(((leftWords front).getD w 0).testBit b.val ^^ sign w) = true
      rw [left_bit,left_bit,turnsOn,turnsOff]
      rfl
  · rfl

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.CoreSix

open Lift

def satCheckPrefix (roster : List Model) : Nat → Prefix → Bool
  | 0, state => if saturatedSupport state then checkTail roster state else true
  | fuel+1, state =>
    if saturatedSupport state then
      (gateChoices state.words.length).all fun gate =>
        match grow state gate with
        | none => true
        | some next => satCheckPrefix roster fuel next
    else true

def satCheckFirst (roster : List Model) (first : PortPair) : Bool :=
  match grow start first with
  | none => true
  | some next => satCheckPrefix roster 2 next

def satSecondChoices (first : PortPair) : List PortPair :=
  (gateChoices 5).filter fun second =>
    match (grow start first).bind (grow · second) with
    | none => false
    | some next => saturatedSupport next

def satCheckFirstTwo (roster : List Model) (first second : PortPair) : Bool :=
  match (grow start first).bind (grow · second) with
  | none => true
  | some next => satCheckPrefix roster 1 next

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.CoreSix

open Lift

private theorem follows_path (roster : List Model) (core : Model)
    (exactly : core.nodes.length = 6) (legal : ordered 4 core.nodes) (all : live 4 core.nodes)
    (truth : computes20ad core) (path : List PortPair) {front tail : List PortPair} {state : Prefix}
    (signature : core.nodes = (front ++ path) ++ tail) (small : front.length + path.length ≤ 3)
    (fit : StateFits state front) (checks : satCheckPrefix roster path.length state = true) :
    ∃ result, StateFits result (front ++ path) ∧ checkTail roster result = true := by
  induction path generalizing front state with
  | nil =>
    have plan : core.nodes = front ++ tail := by simpa using signature
    have freshTail : tail ≠ [] := by
      intro empty
      simp [plan,empty] at exactly
      simp at small
      omega
    have support := correct_saturation exactly plan freshTail legal all truth fit
    refine ⟨state, by simpa using fit, ?_⟩
    simpa [satCheckPrefix,support] using checks
  | cons gate path ih =>
    have nextShape : core.nodes = front ++ gate :: (path ++ tail) := by
      simpa [List.append_assoc] using signature
    have supported := correct_saturation exactly nextShape (by simp) legal all truth fit
    have atGate : core.nodes[front.length]? = some (gate.1,gate.2) := by
      rw [nextShape, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have ports := legal front.length gate.1 gate.2 atGate
    have inChoices : gate ∈ gateChoices state.words.length := by
      rw [fit.words,left_size]
      exact gate_choice_mem ports.1 ports.2
    obtain ⟨next, built, valid⟩ := preserves_grow exactly nextShape truth fit
    simp only [List.length_cons, satCheckPrefix, supported, ite_true] at checks
    have pathChecks := List.all_eq_true.mp checks gate inChoices
    rw [built] at pathChecks
    have remaining : (front ++ [gate]).length + path.length ≤ 3 := by
      simp only [List.length_append,List.length_nil,List.length_cons] at small ⊢
      omega
    have right : core.nodes = ((front ++ [gate]) ++ path) ++ tail := by
      simpa [List.append_assoc] using signature
    obtain ⟨result, final, enough⟩ := ih right remaining valid pathChecks
    exact ⟨result, by simpa [List.append_assoc] using final, enough⟩

theorem classifies_sat_six {roster : List Model} (checks : satCheckPrefix roster 3 start = true)
    {core : Model} (count : core.nodes.length = 6) (legal : ordered 4 core.nodes) (all : live 4 core.nodes)
    (truth : computes20ad core) : core ∈ roster := by
  let front := core.nodes.take 3
  let tail := core.nodes.drop 3
  have lengths : front.length = 3 ∧ tail.length = 3 := by simp [front,tail,count]
  have plan : core.nodes = front ++ tail := (List.take_append_drop _ _).symm
  have checked : satCheckPrefix roster front.length start = true :=
    (congrArg (fun steps => satCheckPrefix roster steps start) lengths.1).trans checks
  obtain ⟨result, fit, terminal⟩ := follows_path roster core count legal all truth front (front := [])
    (tail := tail) (by simpa using plan) (by simp [lengths.1]) initial_fits checked
  obtain ⟨a,b,c,tailExact⟩ : ∃ a b c, tail = [a,b,c] := by
    rcases tail with _ | ⟨a, rest⟩
    · simp at lengths
    rcases rest with _ | ⟨b, rest⟩
    · simp at lengths
    rcases rest with _ | ⟨c, rest⟩
    · simp at lengths
    have empty : rest = [] := by simpa using lengths.2
    exact ⟨a,b,c,by rw [empty]⟩
  have stated : core.nodes = front ++ [a,b,c] := by rwa [← tailExact]
  have exactFit : StateFits result front := by simpa using fit
  exact terminal_member stated lengths.1 legal all truth exactFit.words exactFit.read exactFit.reverse terminal

private theorem grow_width {state next : Prefix} {gate : PortPair} (h : grow state gate = some next) :
    next.words.length = state.words.length + 1 := by
  unfold grow at h
  dsimp only at h
  split at h
  · cases h
  · rw [← Option.some.inj h]
    simp

theorem partition_sat_second (roster : List Model) (first : PortPair) :
    satCheckFirst roster first = (satSecondChoices first).all (satCheckFirstTwo roster first) := by
  unfold satCheckFirst satSecondChoices
  cases h : grow start first with
  | none => simp
  | some state =>
    have one : state.words.length = 5 := grow_width h
    have support : saturatedSupport state = true := by simp [saturatedSupport,one]
    change satCheckPrefix roster 2 state = _
    simp only [satCheckPrefix, support, ite_true, one, List.all_filter, Option.bind_some]
    congr 1
    funext second
    simp only [satCheckFirstTwo, h, Option.bind_some]
    cases extension : grow state second with
    | none => rfl
    | some next =>
      change satCheckPrefix roster 1 next = (!saturatedSupport next || satCheckPrefix roster 1 next)
      cases possible : saturatedSupport next
      · simp [satCheckPrefix, possible]
      · simp [possible]

theorem combine_sat_first (roster : List Model) :
    satCheckPrefix roster 3 start = (gateChoices 4).all (satCheckFirst roster) := rfl

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.CoreSix
open Lift

private abbrev roster := replayFreeSixSingleCore

private def Chunks (first : PortPair) : List (List PortPair) → Prop
  | [] => True
  | group :: rest => group.all (satCheckFirstTwo roster first) = true ∧ Chunks first rest

private theorem replayChunks {first : PortPair} (groups : List (List PortPair))
    (domain : satSecondChoices first = groups.flatten) (checks : Chunks first groups) :
    satCheckFirst roster first = true := by
  rw [partition_sat_second, domain]
  clear domain
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    change group.all (satCheckFirstTwo roster first) = true ∧ Chunks first rest at checks
    simpa only [List.flatten_cons, List.all_append, checks.1, ih checks.2, Bool.true_and]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root0 : satCheckFirst roster (0, 2) = true :=
  replayChunks [[(0, 3), (0, 9), (4, 9)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root1 : satCheckFirst roster (1, 2) = true :=
  replayChunks [[(2, 9)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root2 : satCheckFirst roster (0, 3) = true :=
  replayChunks [[(0, 2), (0, 4), (1, 4)], [(3, 4), (0, 7), (1, 7)], [(4, 8), (5, 8), (0, 9)], [(4, 9), (5, 9), (6, 9)], [(7, 9)]] (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root3 : satCheckFirst roster (1, 3) = true :=
  replayChunks [[(3, 9)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root4 : satCheckFirst roster (0, 4) = true :=
  replayChunks [[(0, 3)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root5 : satCheckFirst roster (1, 4) = true :=
  replayChunks [[(0, 3), (3, 4), (2, 9)], [(3, 9), (6, 9), (7, 9)]] (by decide +kernel) ⟨by decide +kernel, by decide +kernel, True.intro⟩

private theorem root6 : satCheckFirst roster (2, 4) = true :=
  replayChunks [] (by decide +kernel) True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root7 : satCheckFirst roster (3, 4) = true :=
  replayChunks [[(0, 3), (1, 4), (1, 5)], [(0, 9), (6, 9)]] (by decide +kernel) ⟨by decide +kernel, by decide +kernel, True.intro⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root8 : satCheckFirst roster (0, 5) = true :=
  replayChunks [[(3, 9)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root9 : satCheckFirst roster (1, 5) = true :=
  replayChunks [[(3, 4), (3, 9)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

private theorem root10 : satCheckFirst roster (2, 5) = true :=
  replayChunks [] (by decide +kernel) True.intro

private theorem root11 : satCheckFirst roster (3, 5) = true :=
  replayChunks [] (by decide +kernel) True.intro

private theorem root12 : satCheckFirst roster (0, 6) = true :=
  replayChunks [] (by decide +kernel) True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root13 : satCheckFirst roster (1, 6) = true :=
  replayChunks [[(3, 9), (4, 9), (5, 9)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root14 : satCheckFirst roster (2, 6) = true :=
  replayChunks [[(0, 9), (4, 9)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

private theorem root15 : satCheckFirst roster (3, 6) = true :=
  replayChunks [] (by decide +kernel) True.intro

private theorem root16 : satCheckFirst roster (4, 6) = true :=
  replayChunks [] (by decide +kernel) True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root17 : satCheckFirst roster (5, 6) = true :=
  replayChunks [[(1, 9), (3, 9)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root18 : satCheckFirst roster (0, 7) = true :=
  replayChunks [[(0, 3)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root19 : satCheckFirst roster (1, 7) = true :=
  replayChunks [[(0, 3), (2, 9), (3, 9)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

private theorem root20 : satCheckFirst roster (2, 7) = true :=
  replayChunks [] (by decide +kernel) True.intro

private theorem root21 : satCheckFirst roster (3, 7) = true :=
  replayChunks [] (by decide +kernel) True.intro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem root22 : satCheckFirst roster (4, 7) = true :=
  replayChunks [[(2, 9)]] (by decide +kernel) ⟨by decide +kernel, True.intro⟩

private theorem root23 : satCheckFirst roster (5, 7) = true :=
  replayChunks [] (by decide +kernel) True.intro

theorem core_six_sat_replayed : satCheckPrefix roster 3 start = true := by
  rw [combine_sat_first, show gateChoices 4 = [(0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7)] from by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and, root0, root1, root2, root3, root4, root5, root6, root7, root8, root9, root10, root11, root12, root13, root14, root15, root16, root17, root18, root19, root20, root21, root22, root23]

theorem six_in_sat_roster {p : Model} (length : p.nodes.length = 6) (ord : ordered 4 p.nodes)
    (lives : live 4 p.nodes) (correct : computes20ad p) : p ∈ replayFreeSixSingleCore :=
  classifies_sat_six core_six_sat_replayed length ord lives correct

end L127597.Fixed597.CoreSix

namespace L127597.Fixed597.Lift

def replayPaidSixAllowed : List Model := roster 8 [((92118 <<< 64) ||| 8082627297794271424), ((92118 <<< 64) ||| 8089382690792876224), ((92374 <<< 64) ||| 7952022837595154624), ((96469 <<< 64) ||| 8321318007039535296)]

def replayPaidSixCheck : Model → Bool := checkLift replayPaidSixAllowed 8 true

def replayPaidSixCodes : List (List Nat) :=
  [[1178775698664859840],
   [1178776052653631680],
   [1183270994037637378],
   [1183274900176580800],
   [1183275254511044800],
   [1187633785378898178],
   [1187638045506613440],
   [1187638045852305600],
   [1250825127623928000],
   [1255328590088898752],
   [1255332850830606594],
   [1257079158352720064],
   [1257079158698412224],
   [1257219892025950466],
   [1259330954353445056],
   [1259471696002482434],
   [1259612433073912066],
   [1259691241980037312],
   [1259695777331216642],
   [1259695914353244418]]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem replayPaidSixApplied : flatChecks 6 replayPaidSixCodes replayPaidSixCheck = true := by
  simp only [flatChecks, replayPaidSixCodes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

def replayPaidSixCore : List Model := roster 6 replayPaidSixCodes.flatten
theorem replayPaidSixSound {p : Model} (included : p ∈ replayPaidSixCore) : replayPaidSixCheck p = true :=
  checked_group replayPaidSixApplied included

end L127597.Fixed597.Lift

namespace L127597.Fixed597.Lift

theorem free_six_verified : FreeSixVerified := by
  intro c size ports active computes
  exact replayFreeSixGraftSound (CoreSix.six_in_sat_roster size ports active computes)

private def cheapOnSix (c : Model) : Bool :=
  (List.range 64).any fun k => decide (cost4 c k ≤ 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem paid_six_coverage :
    replayFreeSixSingleCore.all
      (fun c => !cheapOnSix c || replayPaidSixCore.contains c) = true := by
  decide +kernel

theorem paid_six_verified : PaidCoreVerified 6 replayPaidSixCheck := by
  intro c size ports active computes affordable
  have member := CoreSix.six_in_sat_roster size ports active computes
  obtain ⟨k,bound,pays⟩ := affordable
  have six : cheapOnSix c = true := by
    unfold cheapOnSix
    apply List.any_eq_true.mpr
    refine ⟨k, List.mem_range.mpr ?_, decide_eq_true pays⟩
    simpa [size] using bound
  have cover := List.all_eq_true.mp paid_six_coverage c member
  simp [six] at cover
  exact replayPaidSixSound cover

private def projectionOf (m : Model) : Aig.Projection := ⟨m.flip,m.nodes⟩

private def rejectsBudget (m : Model) : Bool :=
  (List.range 256).all fun phases =>
    decide (2 < ((List.range 13).filter (Aig.inverted (projectionOf m) phases).testBit).length)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem cost_on_accepted : replayPaidSixAllowed.all rejectsBudget = true := by
  decide +kernel

theorem deny_paid_six (p : Aig.Projection) (phases : Nat)
    (included : fromAig p ∈ replayPaidSixAllowed) (valid : Aig.Admissible p phases) : False := by
  have checked := List.all_eq_true.mp cost_on_accepted (fromAig p) included
  have eq : projectionOf (fromAig p) = p := by cases p; rfl
  have cost := List.all_eq_true.mp checked phases (List.mem_range.mpr valid.phaseRange)
  simp only [eq, decide_eq_true_eq] at cost
  exact (Nat.not_lt_of_ge valid.budget) cost

end L127597.Fixed597.Lift

namespace L127597

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open ReaderSupport.Readers
open L126597.CircuitMasks (nonNot)
open L126597.NotLower (isNot)
open Fixed597.Lift

theorem quotient_floor_excluding_aig
    (deny : ∀ p phases, Aig.Admissible p phases → (Aig.output p phases) % 2 = 0 → False) :
    ∀ s, HasCircuitSize 5 quotientTable s → 11 ≤ s := by
  intro s computes
  by_contra! tooSmall
  have varies : ∃ x y : Fin 5 → Bool, quotientTable x ≠ quotientTable y :=
    ⟨fun _ => false, fun i => (1 : Nat).testBit i.val, by decide⟩
  obtain ⟨gates, out, least, size⟩ := exists_least 5 quotientTable s varies computes
  let c : Circuit := ⟨gates,out⟩
  have legal : FanInTwo c := fun g member => (clean_nok 5 gates least.hcl g member).1
  have observed : ∀ x : Fin 5 → Bool, c.eval (List.ofFn x) = quotientTable x := least.hev
  obtain ⟨nodes, code, cost, order, valid, signed⟩ := Aig.signed_stage_of_least (C := c) least
  have binary : 8 ≤ c.gates.countP nonNot := by
    by_contra! few
    exact no_small_signed free_six_verified order (by omega) valid signed
  have negative := quotient_needs_two c legal observed
  have partition := L126597.Leaf8.gate_partition c
  change gates.length = c.gates.countP isNot + c.gates.countP nonNot at partition
  have length : gates.length = 10 := by omega
  have atEnd := least.output_at_end varies (by omega)
  have last : out = 14 := by omega
  have counts : c.gates.countP nonNot = 8 ∧ c.gates.countP isNot = 2 := by omega
  obtain ⟨p, phases, ok, positive⟩ := Aig.admissible_of_minimum (C := c) least length last counts
  exact deny p phases ok positive

theorem exact_size_excluding_aig
    (deny : ∀ p phases, Aig.Admissible p phases → (Aig.output p phases) % 2 = 0 → False) :
    HasCircuitSize 6 original 12 ∧ ∀ s, HasCircuitSize 6 original s → 12 ≤ s :=
  ⟨upper, lower_from_quotient (quotient_floor_excluding_aig deny)⟩

end L127597

namespace L127597

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Fixed597 Fixed597.Lift

private theorem no_aig_with_graft
    (seven : ∀ {p : Model} {phase : Nat}, CoreSeven.Valid p →
      phase < 128 → cost4 p phase ≤ 2 → Grafted p → False)
    (p : Aig.Projection) (phases : Nat) (ok : Aig.Admissible p phases)
    (positive : Aig.output p phases % 2 = 0) : False := by
  obtain ⟨q,paid,adm,_,sorted⟩ := Aig.BinaryOrder.sorted_form ok positive
  obtain ⟨c,shape⟩ := paid_cases free_six_verified adm
  have cost := cost_after_pin adm c shape.lifts
  have order : ordered 5 (fromAig q).nodes := adm.ordered
  have active : live 5 (fromAig q).nodes := live_from_aig free_six_verified adm
  have count : (fromAig q).nodes.length = 8 := adm.length
  rcases shape.size with size | size
  · have checked : checkLift replayPaidSixAllowed (fromAig q).nodes.length true c = true := by
      rw [count]
      exact paid_six_verified c size shape.ordered shape.live shape.computes cost
    have listed := checked_lift checked order active
      (fun _ => front_order_for_lift adm.length sorted) shape.lifts (right_from_admissible adm)
    exact deny_paid_six q paid listed adm
  · have proper : 2 ≤ outputCode (restrict (fromAig q).nodes) (fromAig q).flip := by
      rw [shape.lifts.2]
      unfold lastCode
      omega
    have one : (restrict (fromAig q).nodes).nodes.length + 1 = (fromAig q).nodes.length := by
      rw [shape.lifts.1,size,count]
    obtain ⟨d,a,b,drop⟩ := unique_pin_drop order active one proper
    have right (x : Fin 4 → Bool) : eval (fromAig q) (List.ofFn (fixedInput true x)) =
        rightTable.testBit (tableIndex x) :=
      (original_observes adm (fixedInput true x)).trans (FreeNormalize.quotient_one x)
    have altered := GraftPin.of_unique_drop drop order shape.lifts right
    obtain ⟨phase,cap,fee⟩ := cost
    exact seven ⟨size,shape.ordered,shape.live,shape.computes⟩ (by simpa [size] using cap) fee altered

theorem exact_size_from_graft
    (seven : ∀ {p : Model} {phase : Nat}, CoreSeven.Valid p →
      phase < 128 → cost4 p phase ≤ 2 → Grafted p → False) :
    HasCircuitSize 6 original 12 ∧ ∀ s, HasCircuitSize 6 original s → 12 ≤ s :=
  exact_size_excluding_aig (no_aig_with_graft seven)

end L127597

namespace L127597

open PEqualNP.MetaComplexity Fixed597.Lift Fixed597.CoreSeven

theorem exact_from_care_checks (checked : (gateChoices 4).all (checkFirst sortedRoster) = true) :
    HasCircuitSize 6 original 12 ∧ ∀ s, HasCircuitSize 6 original s → 12 ≤ s := by
  apply exact_size_from_graft
  intro p phase valid inside affine witness
  exact exclude_via_order Grafted (fun ok cap independent => exchange_graft ok cap independent)
    (fun ok sorted range cost bad =>
      no_sorted_graft (classify_of_checks checked ok sorted range cost (CareTrace.repeat_bound ok)) bad)
    valid inside affine witness

end L127597

namespace L127597.Fixed597.CoreSeven

open Lift

def viableSeconds (first : PortPair) : List PortPair :=
  (gateChoices 5).filter fun second => prefixOrder (grow start first) second

theorem first_domain (roster : List Model) (first : PortPair) :
    checkFirst roster first = (viableSeconds first).all (checkSecond roster first) := by
  have full : checkFirst roster first = (gateChoices 5).all (checkSecond roster first) := by
    rw [checkFirst, checkPrefix.eq_2]
    have width : (grow start first).words.length = 5 := rfl
    have skip : (decide (6 ≤ (grow start first).words.length) &&
        !supportTest (grow start first)) = false := by rw [width]; rfl
    have remaining : active (grow start first) = true := by
      apply decide_eq_true
      change 0 + (CareTrace.blocked CoreSix.rawCare (wordRead rawWords first.1 &&& wordRead rawWords first.2)).toNat ≤ 1
      rw [Nat.zero_add]
      have room (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
      exact room _
    rw [skip, remaining]
    simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, width]
    rfl
  rw [full, viableSeconds, List.all_filter]
  apply List.all_congr rfl
  intro second
  cases h : prefixOrder (grow start first) second <;> simp [checkSecond, h]

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

private def afterTwo (first second : PortPair) : Prefix :=
  grow (grow start first) second

def viableThirds (first second : PortPair) : List PortPair :=
  let state := afterTwo first second
  if prefixOrder (grow start first) second && (active state && supportTest state) then
    (gateChoices 6).filter fun third => prefixOrder state third && (active (grow state third) && supportTest (grow state third))
  else []

def checkThird (roster : List Model) (first second third : PortPair) : Bool :=
  checkPrefix roster 1 (grow (afterTwo first second) third)

private theorem supported_step (roster : List Model) (fuel : Nat) (state : Prefix)
    (width : 6 ≤ state.words.length) :
    checkPrefix roster (fuel + 1) state =
      if active state && supportTest state then
        (gateChoices state.words.length).all fun gate =>
          if prefixOrder state gate then checkPrefix roster fuel (grow state gate) else true
      else true := by
  rw [checkPrefix.eq_2]
  cases a : active state <;> cases h : supportTest state <;> simp [a, h, width]

theorem second_domain (roster : List Model) (first second : PortPair) :
    checkSecond roster first second =
      (viableThirds first second).all (checkThird roster first second) := by
  have width : (afterTwo first second).words.length = 6 := rfl
  have widthNext (third : PortPair) : (grow (afterTwo first second) third).words.length = 7 := rfl
  cases h : prefixOrder (grow start first) second
  · simp [checkSecond, viableThirds, h]
  change (if prefixOrder (grow start first) second then checkPrefix roster 2 (afterTwo first second)
    else true) = _
  simp only [h, ite_true]
  rw [show (2 : Nat) = 1 + 1 from rfl, supported_step _ _ _ (by rw [width])]
  cases tested : active (afterTwo first second) && supportTest (afterTwo first second)
  · simp [viableThirds, h, tested]
  simp only [tested, ite_true, width, viableThirds, h, Bool.true_and, List.all_filter]
  apply List.all_congr rfl
  intro third
  cases align : prefixOrder (afterTwo first second) third
  · simp [align]
  cases allowed : active (grow (afterTwo first second) third) &&
      supportTest (grow (afterTwo first second) third)
  · simp only [align, ite_true, allowed, Bool.true_and, Bool.not_false, Bool.true_or, checkThird]
    rw [show (1 : Nat) = 0 + 1 from rfl, supported_step _ _ _ (by rw [widthNext]; decide), allowed]
    rfl
  · simp [align, allowed, checkThird]

theorem care_cons {α : Type} {check : α → Bool} {first : α} {rest : List α}
    (head : check first = true) (tail : rest.all check = true) : (first :: rest).all check = true := by
  simp [head,tail]

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_0_2 : checkFirst sortedRoster (0,2) = true := by
  rw [first_domain]
  iterate 2
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 24
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 2
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 10
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 26
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 18
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 3
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 15
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 3
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_1_2 : checkFirst sortedRoster (1,2) = true := by
  rw [first_domain]
  iterate 39
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_0_4 : checkSecond sortedRoster (0,3) (0,4) = true := by
  rw [second_domain]
  iterate 32
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_6_9 : checkSecond sortedRoster (0,3) (6,9) = true := by
  rw [second_domain]
  iterate 12
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_7_8 : checkSecond sortedRoster (0,3) (7,8) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_2_8 : checkSecond sortedRoster (0,3) (2,8) = true := by decide +kernel

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_1_4 : checkSecond sortedRoster (0,3) (1,4) = true := by
  rw [second_domain]
  iterate 31
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_4_9 : checkSecond sortedRoster (0,3) (4,9) = true := by
  rw [second_domain]
  iterate 12
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_6_8 : checkSecond sortedRoster (0,3) (6,8) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_0_6 : checkSecond sortedRoster (0,3) (0,6) = true := by decide +kernel

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_3_4 : checkSecond sortedRoster (0,3) (3,4) = true := by
  rw [second_domain]
  iterate 22
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_7_9 : checkSecond sortedRoster (0,3) (7,9) = true := by
  rw [second_domain]
  iterate 13
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_5_7 : checkSecond sortedRoster (0,3) (5,7) = true := by
  rw [second_domain]
  iterate 10
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_2_9 : checkSecond sortedRoster (0,3) (2,9) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_2_7 : checkSecond sortedRoster (0,3) (2,7) = true := by decide +kernel

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_5_8 : checkSecond sortedRoster (0,3) (5,8) = true := by
  rw [second_domain]
  iterate 22
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_0_5 : checkSecond sortedRoster (0,3) (0,5) = true := by
  rw [second_domain]
  iterate 12
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_1_5 : checkSecond sortedRoster (0,3) (1,5) = true := by
  rw [second_domain]
  iterate 11
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_3_9 : checkSecond sortedRoster (0,3) (3,9) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_1_3 : checkSecond sortedRoster (0,3) (1,3) = true := by decide +kernel

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_4_8 : checkSecond sortedRoster (0,3) (4,8) = true := by
  rw [second_domain]
  iterate 21
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_5_9 : checkSecond sortedRoster (0,3) (5,9) = true := by
  rw [second_domain]
  iterate 14
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_1_9 : checkSecond sortedRoster (0,3) (1,9) = true := by
  rw [second_domain]
  iterate 10
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_2_4 : checkSecond sortedRoster (0,3) (2,4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_4_6 : checkSecond sortedRoster (0,3) (4,6) = true := by decide +kernel

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_0_7 : checkSecond sortedRoster (0,3) (0,7) = true := by
  rw [second_domain]
  iterate 20
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_0_8 : checkSecond sortedRoster (0,3) (0,8) = true := by
  rw [second_domain]
  iterate 14
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_3_5 : checkSecond sortedRoster (0,3) (3,5) = true := by
  rw [second_domain]
  iterate 10
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_1_6 : checkSecond sortedRoster (0,3) (1,6) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_3_7 : checkSecond sortedRoster (0,3) (3,7) = true := by decide +kernel

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_1_7 : checkSecond sortedRoster (0,3) (1,7) = true := by
  rw [second_domain]
  iterate 20
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_3_8 : checkSecond sortedRoster (0,3) (3,8) = true := by
  rw [second_domain]
  iterate 14
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_2_6 : checkSecond sortedRoster (0,3) (2,6) = true := by
  rw [second_domain]
  iterate 10
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_3_6 : checkSecond sortedRoster (0,3) (3,6) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_2_5 : checkSecond sortedRoster (0,3) (2,5) = true := by decide +kernel

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_0_9 : checkSecond sortedRoster (0,3) (0,9) = true := by
  rw [second_domain]
  iterate 18
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_0_3 : checkSecond sortedRoster (0,3) (0,3) = true := by
  rw [second_domain]
  iterate 16
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_4_7 : checkSecond sortedRoster (0,3) (4,7) = true := by
  rw [second_domain]
  iterate 10
    refine care_cons (by decide +kernel) ?_
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_5_6 : checkSecond sortedRoster (0,3) (5,6) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem careSecond03_1_8 : checkSecond sortedRoster (0,3) (1,8) = true := by decide +kernel

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_0_3 : checkFirst sortedRoster (0,3) = true := by
  rw [first_domain]
  refine care_cons careSecond03_0_3 ?_
  refine care_cons careSecond03_1_3 ?_
  refine care_cons careSecond03_0_4 ?_
  refine care_cons careSecond03_1_4 ?_
  refine care_cons careSecond03_2_4 ?_
  refine care_cons careSecond03_3_4 ?_
  refine care_cons careSecond03_0_5 ?_
  refine care_cons careSecond03_1_5 ?_
  refine care_cons careSecond03_2_5 ?_
  refine care_cons careSecond03_3_5 ?_
  refine care_cons careSecond03_0_6 ?_
  refine care_cons careSecond03_1_6 ?_
  refine care_cons careSecond03_2_6 ?_
  refine care_cons careSecond03_3_6 ?_
  refine care_cons careSecond03_4_6 ?_
  refine care_cons careSecond03_5_6 ?_
  refine care_cons careSecond03_0_7 ?_
  refine care_cons careSecond03_1_7 ?_
  refine care_cons careSecond03_2_7 ?_
  refine care_cons careSecond03_3_7 ?_
  refine care_cons careSecond03_4_7 ?_
  refine care_cons careSecond03_5_7 ?_
  refine care_cons careSecond03_0_8 ?_
  refine care_cons careSecond03_1_8 ?_
  refine care_cons careSecond03_2_8 ?_
  refine care_cons careSecond03_3_8 ?_
  refine care_cons careSecond03_4_8 ?_
  refine care_cons careSecond03_5_8 ?_
  refine care_cons careSecond03_6_8 ?_
  refine care_cons careSecond03_7_8 ?_
  refine care_cons careSecond03_0_9 ?_
  refine care_cons careSecond03_1_9 ?_
  refine care_cons careSecond03_2_9 ?_
  refine care_cons careSecond03_3_9 ?_
  refine care_cons careSecond03_4_9 ?_
  refine care_cons careSecond03_5_9 ?_
  refine care_cons careSecond03_6_9 ?_
  refine care_cons careSecond03_7_9 ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_1_3 : checkFirst sortedRoster (1,3) = true := by
  rw [first_domain]
  iterate 32
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 13
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 4
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_0_4 : checkFirst sortedRoster (0,4) = true := by
  rw [first_domain]
  iterate 36
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_1_4 : checkFirst sortedRoster (1,4) = true := by
  rw [first_domain]
  iterate 2
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 26
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 3
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 14
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 22
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 13
      refine care_cons (by decide +kernel) ?_
    rfl
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 11
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 4
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_2_4 : checkFirst sortedRoster (2,4) = true := by
  rw [first_domain]
  iterate 34
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_3_4 : checkFirst sortedRoster (3,4) = true := by
  rw [first_domain]
  iterate 2
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 22
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 22
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 13
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 5
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 10
      refine care_cons (by decide +kernel) ?_
    rfl
  refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_0_5 : checkFirst sortedRoster (0,5) = true := by
  rw [first_domain]
  iterate 32
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_1_5 : checkFirst sortedRoster (1,5) = true := by
  rw [first_domain]
  iterate 2
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 11
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 23
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 13
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 4
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_2_5 : checkFirst sortedRoster (2,5) = true := by
  rw [first_domain]
  iterate 30
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_3_5 : checkFirst sortedRoster (3,5) = true := by
  rw [first_domain]
  iterate 29
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_0_6 : checkFirst sortedRoster (0,6) = true := by
  rw [first_domain]
  iterate 28
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_1_6 : checkFirst sortedRoster (1,6) = true := by
  rw [first_domain]
  iterate 22
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 11
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 4
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_2_6 : checkFirst sortedRoster (2,6) = true := by
  rw [first_domain]
  iterate 18
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 17
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 3
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 13
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 3
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_3_6 : checkFirst sortedRoster (3,6) = true := by
  rw [first_domain]
  iterate 25
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_4_6 : checkFirst sortedRoster (4,6) = true := by
  rw [first_domain]
  iterate 24
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_5_6 : checkFirst sortedRoster (5,6) = true := by
  rw [first_domain]
  iterate 16
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 12
      refine care_cons (by decide +kernel) ?_
    rfl
  refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 11
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 4
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_0_7 : checkFirst sortedRoster (0,7) = true := by
  rw [first_domain]
  iterate 22
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_1_7 : checkFirst sortedRoster (1,7) = true := by
  rw [first_domain]
  iterate 15
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 10
      refine care_cons (by decide +kernel) ?_
    rfl
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 13
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 4
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_2_7 : checkFirst sortedRoster (2,7) = true := by
  rw [first_domain]
  iterate 20
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_3_7 : checkFirst sortedRoster (3,7) = true := by
  rw [first_domain]
  iterate 19
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_4_7 : checkFirst sortedRoster (4,7) = true := by
  rw [first_domain]
  iterate 12
    refine care_cons (by decide +kernel) ?_
  refine care_cons ?_ ?_
  · rw [second_domain]
    iterate 12
      refine care_cons (by decide +kernel) ?_
    rfl
  iterate 5
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem case_5_7 : checkFirst sortedRoster (5,7) = true := by
  rw [first_domain]
  iterate 17
    refine care_cons (by decide +kernel) ?_
  rfl

end L127597.Fixed597.CoreSeven

namespace L127597.Fixed597.CoreSeven

open Lift

theorem checked : (gateChoices 4).all (checkFirst sortedRoster) = true := by
  rw [show gateChoices 4 = [(0,2), (1,2), (0,3), (1,3), (0,4), (1,4), (2,4), (3,4), (0,5), (1,5), (2,5), (3,5), (0,6), (1,6), (2,6), (3,6), (4,6), (5,6), (0,7), (1,7), (2,7), (3,7), (4,7), (5,7)] from rfl]
  simp only [List.all_cons, List.all_nil, case_0_2, case_1_2, case_0_3, case_1_3, case_0_4, case_1_4, case_2_4, case_3_4, case_0_5, case_1_5, case_2_5, case_3_5, case_0_6, case_1_6, case_2_6, case_3_6, case_4_6, case_5_6, case_0_7, case_1_7, case_2_7, case_3_7, case_4_7, case_5_7, Bool.true_and]

end L127597.Fixed597.CoreSeven

namespace L127597

open PEqualNP.MetaComplexity

theorem exact_with_pinning :
    HasCircuitSize 6 original 12 ∧ ∀ s, HasCircuitSize 6 original s → 12 ≤ s :=
  exact_from_care_checks Fixed597.CoreSeven.checked

end L127597

end PEqualNP.Outside.V_meta_127597__k12

theorem PEqualNP.Outside.V_meta_127597__k12 :(
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17153894325314052337 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
      ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17153894325314052337 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t
  ) := by
  exact PEqualNP.Outside.V_meta_127597__k12.L127597.exact_with_pinning
