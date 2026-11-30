import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
A reverse unit propagation certificate for step H2 of Erdos107 R1.H1.R1.H2.R1.H2.R1.H1.R1.
Order-reversing reflection on Fin 16 normalizes the central asymmetric case to
h 5 6 7 = false and h 8 9 10 = true alongside h 6 7 8 = false, h 7 8 9 = false,
h 4 5 6 = true, and h 9 10 11 = true. CaDiCaL supplied an LRAT refutation, which was
iteratively core-trimmed to a pure RUP proof verified by Lean kernel reduction.
-/

namespace OMA.Erdos107H2Certificate

private abbrev Clause := Nat × Nat

private def Holds (val : Nat → Bool) (p : Clause) : Prop :=
  ∃ i, (p.1.testBit i = true ∧ val i = true) ∨ (p.2.testBit i = true ∧ val i = false)

private def Extends (val : Nat → Bool) (known : Clause) : Prop :=
  (∀ i, known.1.testBit i = true → val i = true) ∧
  (∀ i, known.2.testBit i = true → val i = false)

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)

private def remaining (p known : Clause) : Clause :=
  (clearBits p.1 known.2, clearBits p.2 known.1)

private theorem remaining_sound {val : Nat → Bool} {p known : Clause}
    (hv : Holds val p) (hk : Extends val known) : Holds val (remaining p known) := by
  rcases hv with ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩
  · have hnot : known.2.testBit i = false := by
      cases hb : known.2.testBit i
      · rfl
      · exfalso
        have hf := hk.2 i hb
        rw [he] at hf
        exact Bool.noConfusion hf
    exact ⟨i, Or.inl ⟨by simp [remaining, clearBits, Nat.testBit_xor, Nat.testBit_and, hi, hnot], he⟩⟩
  · have hnot : known.1.testBit i = false := by
      cases hb : known.1.testBit i
      · rfl
      · exfalso
        have ht := hk.1 i hb
        rw [he] at ht
        exact Bool.noConfusion ht
    exact ⟨i, Or.inr ⟨by simp [remaining, clearBits, Nat.testBit_xor, Nat.testBit_and, hi, hnot], he⟩⟩

private theorem not_holds_empty (val : Nat → Bool) : ¬ Holds val (0, 0) := by
  simp [Holds]

private def point (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_point (i j : Nat) : (point i).testBit j = decide (i = j) := by
  simp [point, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem positive_unit {val : Nat → Bool} {i : Nat} (h : Holds val (point i, 0)) :
    val i = true := by
  simpa [Holds] using h

private theorem negative_unit {val : Nat → Bool} {i : Nat} (h : Holds val (0, point i)) :
    val i = false := by
  simpa [Holds] using h

private theorem extend_pos {val : Nat → Bool} {known : Clause} {i : Nat}
    (h : Extends val known) (hi : val i = true) :
    Extends val (known.1 ||| point i, known.2) := by
  refine ⟨?_, h.2⟩
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h.1 j) (fun e => e ▸ hi)

private theorem extend_neg {val : Nat → Bool} {known : Clause} {i : Nat}
    (h : Extends val known) (hi : val i = false) :
    Extends val (known.1, known.2 ||| point i) := by
  refine ⟨h.1, ?_⟩
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h.2 j) (fun e => e ▸ hi)

private def unitPropagate (database : Nat → Clause) (known : Clause) : List (Nat × Nat) → Bool
  | [] => false
  | (i, unit) :: rest =>
    let (p, n) := remaining (database i) known
    if p = 0 ∧ n = 0 then true
    else if n = 0 ∧ p = point unit then
      unitPropagate database (known.1 ||| p, known.2) rest
    else if p = 0 ∧ n = point unit then
      unitPropagate database (known.1, known.2 ||| n) rest
    else false

private theorem unitPropagate_sound {database : Nat → Clause} {val : Nat → Bool}
    {known : Clause} {hints : List (Nat × Nat)} (hk : Extends val known)
    (hh : ∀ i ∈ hints, Holds val (database i.1))
    (checked : unitPropagate database known hints = true) : False := by
  induction hints generalizing known with
  | nil => simp [unitPropagate] at checked
  | cons hint rest ih =>
    rcases hint with ⟨i, unit⟩
    have hr := remaining_sound (hh (i, unit) (by simp)) hk
    simp only [unitPropagate] at checked
    generalize hpn : remaining (database i) known = pair at hr checked
    rcases pair with ⟨p, n⟩
    split at checked
    · rename_i h0
      change p = 0 ∧ n = 0 at h0
      exact not_holds_empty val (by simpa [h0.1, h0.2] using hr)
    · split at checked
      · rename_i hp
        change n = 0 ∧ p = point unit at hp
        have hu : val unit = true := positive_unit (by simpa only [← hp.2, hp.1] using hr)
        have hk' := extend_pos hk hu
        rw [← hp.2] at hk'
        exact ih hk' (fun j hj => hh j (List.mem_cons_of_mem _ hj)) checked
      · split at checked
        · rename_i hn
          change p = 0 ∧ n = point unit at hn
          have hu : val unit = false := negative_unit (by simpa only [← hn.2, hn.1] using hr)
          have hk' := extend_neg hk hu
          rw [← hn.2] at hk'
          exact ih hk' (fun j hj => hh j (List.mem_cons_of_mem _ hj)) checked
        · contradiction

private theorem rup_sound {database : Nat → Clause} {clause : Clause} {hints : List (Nat × Nat)}
    {val : Nat → Bool} (hh : ∀ i ∈ hints, Holds val (database i.1))
    (checked : unitPropagate database (clause.2, clause.1) hints = true) : Holds val clause := by
  apply Classical.byContradiction
  intro h
  apply unitPropagate_sound (val := val) (known := (clause.2, clause.1)) ?_ hh checked
  constructor
  · intro i hi
    cases he : val i
    · exact (h ⟨i, Or.inr ⟨hi, he⟩⟩).elim
    · rfl
  · intro i hi
    cases he : val i
    · rfl
    · exact (h ⟨i, Or.inl ⟨hi, he⟩⟩).elim

private def addLiteral (i : Nat) (b : Bool) (clause : Clause) : Clause :=
  if b then (point i ||| clause.1, clause.2) else (clause.1, point i ||| clause.2)

private theorem holds_add (val : Nat → Bool) (i : Nat) (b : Bool) (clause : Clause) :
    Holds val (addLiteral i b clause) ↔ val i = b ∨ Holds val clause := by
  cases b
  · simp only [addLiteral, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨j, hp | ⟨hn, hv⟩⟩
      · exact Or.inr ⟨j, Or.inl hp⟩
      · simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hn
        exact hn.elim (fun e => Or.inl (e.symm ▸ hv)) (fun hm => Or.inr ⟨j, Or.inr ⟨hm, hv⟩⟩)
    · rintro (hf | ⟨j, hp | hn⟩)
      · exact ⟨i, Or.inr ⟨by simp [Nat.testBit_or], hf⟩⟩
      · exact ⟨j, Or.inl hp⟩
      · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hn.1], hn.2⟩⟩
  · simp only [addLiteral, ↓reduceIte]
    constructor
    · rintro ⟨j, ⟨hp, hv⟩ | hn⟩
      · simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hp
        exact hp.elim (fun e => Or.inl (e.symm ▸ hv)) (fun hm => Or.inr ⟨j, Or.inl ⟨hm, hv⟩⟩)
      · exact Or.inr ⟨j, Or.inr hn⟩
    · rintro (ht | ⟨j, hp | hn⟩)
      · exact ⟨i, Or.inl ⟨by simp [Nat.testBit_or], ht⟩⟩
      · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hp.1], hp.2⟩⟩
      · exact ⟨j, Or.inr hn⟩

private def ofLiterals : List (Nat × Bool) → Clause
  | [] => (0, 0)
  | (i, b) :: rest => addLiteral i b (ofLiterals rest)

private theorem holds_ofLiterals (val : Nat → Bool) (xs : List (Nat × Bool)) :
    Holds val (ofLiterals xs) ↔ ∃ l ∈ xs, val l.1 = l.2 := by
  induction xs with
  | nil => simp [ofLiterals, not_holds_empty]
  | cons l ls ih => rcases l with ⟨i, b⟩; simp [ofLiterals, holds_add, ih]

private abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (h : Coloring) : Prop := ∀ a b c d, a < b → b < c → c < d →
  (h a b c = h a b d ∧ h a b d = h a c d) ∨
  (h a b c = h a b d ∧ h a c d = h b c d) ∨
  (h a b d = h a c d ∧ h a c d = h b c d)

private def CupCap (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private def Anchors (h : Coloring) : Prop :=
  h 6 7 8 = false ∧ h 7 8 9 = false ∧ h 5 6 7 = false ∧
    h 8 9 10 = true ∧ h 4 5 6 = true ∧ h 9 10 11 = true

private def atom (a b c : Fin 16) : Nat := 256 * a.val + 16 * b.val + c.val

private def value (h : Coloring) (i : Nat) : Bool :=
  h (Fin.ofNat 16 (i / 256)) (Fin.ofNat 16 (i / 16)) (Fin.ofNat 16 i)

@[simp] private theorem value_atom (h : Coloring) (a b c : Fin 16) :
    value h (atom a b c) = h a b c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold value atom
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> omega

private def lit (a b c : Fin 16) (bval : Bool) : Nat × Bool := (atom a b c, bval)

private theorem block_if (val : Nat → Bool) (test : Prop) [Decidable test]
    (xs : List (Nat × Bool)) (hs : test → ∃ l ∈ xs, val l.1 = l.2) :
    Holds val (ofLiterals (if test then xs else [(0, true), (0, false)])) := by
  rw [holds_ofLiterals]
  split
  · exact hs ‹test›
  · cases hv : val 0
    · exact ⟨(0, false), by simp, hv⟩
    · exact ⟨(0, true), by simp, hv⟩

private def packetVariables (a b c d : Fin 16) (skip : Fin 4) : Nat × Nat × Nat :=
  match skip with
  | ⟨0, _⟩ => (atom a b d, atom a c d, atom b c d)
  | ⟨1, _⟩ => (atom a b c, atom a c d, atom b c d)
  | ⟨2, _⟩ => (atom a b c, atom a b d, atom b c d)
  | ⟨3, _⟩ => (atom a b c, atom a b d, atom a c d)

private def packetLits (a b c d : Fin 16) (skip : Fin 4) (flip : Bool) : List (Nat × Bool) :=
  let (i, j, k) := packetVariables a b c d skip
  [(i, !flip), (j, flip), (k, !flip)]

private theorem packet_clause_sound (h : Coloring) (a b c d : Fin 16) (skip : Fin 4) (flip : Bool)
    (p : (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) :
    ∃ l ∈ packetLits a b c d skip flip, value h l.1 = l.2 := by
  rcases skip with ⟨s, hs⟩
  match s, hs with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    cases flip <;>
      simp [packetLits, packetVariables, value_atom] <;>
        cases e1 : h a b c <;> cases e2 : h a b d <;> cases e3 : h a c d <;>
        cases e4 : h b c d <;> simp_all

private def guard (p : Prop) [Decidable p] (xs : List (Nat × Bool)) : List (Nat × Bool) :=
  if p then xs else [(0, true), (0, false)]

private def slot (w j : Nat) : Fin 16 := Fin.ofNat 16 (w >>> (5 + 4 * j))

private def premise (w : Nat) : List (Nat × Bool) :=
  let a := slot w 0
  let b := slot w 1
  let c := slot w 2
  let d := slot w 3
  let e := slot w 4
  let f := slot w 5
  match w % 32 with
  | 0 => [lit 6 7 8 false]
  | 1 => [lit 7 8 9 false]
  | 2 => [lit 5 6 7 false]
  | 3 => [lit 8 9 10 true]
  | 4 => [lit 4 5 6 true]
  | 5 => [lit 9 10 11 true]
  | 14 => guard (a < b ∧ b < c ∧ c < d ∧ d < e)
      [lit a b c false, lit b c d false, lit c d e false]
  | 15 => guard (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f)
      [lit a b c true, lit b c d true, lit c d e true, lit d e f true]
  | 16 => guard (a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b)
      [lit a c d false, lit c d b false, lit a e f true, lit e f b true]
  | 17 => guard (a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b)
      [lit a c b false, lit a d e true, lit d e f true, lit e f b true]
  | i => guard (a < b ∧ b < c ∧ c < d)
      (packetLits a b c d (Fin.ofNat 4 ((i - 6) / 2)) (i % 2 == 0))

private theorem premise_sound {h : Coloring} (hp : Packet h) (ha : Anchors h)
    (hc : ¬ CupCap h) (w : Nat) : Holds (value h) (ofLiterals (premise w)) := by
  unfold premise
  split
  · simpa [holds_ofLiterals, lit] using ha.1
  · simpa [holds_ofLiterals, lit] using ha.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde⟩
    apply Classical.byContradiction
    intro hn
    have h1 : h (slot w 0) (slot w 1) (slot w 2) = true := by
      cases e : h (slot w 0) (slot w 1) (slot w 2)
      · exact (hn ⟨lit (slot w 0) (slot w 1) (slot w 2) false, by simp, by simp [lit, e]⟩).elim
      · rfl
    have h2 : h (slot w 1) (slot w 2) (slot w 3) = true := by
      cases e : h (slot w 1) (slot w 2) (slot w 3)
      · exact (hn ⟨lit (slot w 1) (slot w 2) (slot w 3) false, by simp, by simp [lit, e]⟩).elim
      · rfl
    have h3 : h (slot w 2) (slot w 3) (slot w 4) = true := by
      cases e : h (slot w 2) (slot w 3) (slot w 4)
      · exact (hn ⟨lit (slot w 2) (slot w 3) (slot w 4) false, by simp, by simp [lit, e]⟩).elim
      · rfl
    exact hc (Or.inl ⟨_, _, _, _, _, hab, hbc, hcd, hde, h1, h2, h3⟩)
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde, hef⟩
    apply Classical.byContradiction
    intro hn
    have h1 : h (slot w 0) (slot w 1) (slot w 2) = false := by
      cases e : h (slot w 0) (slot w 1) (slot w 2)
      · rfl
      · exact (hn ⟨lit (slot w 0) (slot w 1) (slot w 2) true, by simp, by simp [lit, e]⟩).elim
    have h2 : h (slot w 1) (slot w 2) (slot w 3) = false := by
      cases e : h (slot w 1) (slot w 2) (slot w 3)
      · rfl
      · exact (hn ⟨lit (slot w 1) (slot w 2) (slot w 3) true, by simp, by simp [lit, e]⟩).elim
    have h3 : h (slot w 2) (slot w 3) (slot w 4) = false := by
      cases e : h (slot w 2) (slot w 3) (slot w 4)
      · rfl
      · exact (hn ⟨lit (slot w 2) (slot w 3) (slot w 4) true, by simp, by simp [lit, e]⟩).elim
    have h4 : h (slot w 3) (slot w 4) (slot w 5) = false := by
      cases e : h (slot w 3) (slot w 4) (slot w 5)
      · rfl
      · exact (hn ⟨lit (slot w 3) (slot w 4) (slot w 5) true, by simp, by simp [lit, e]⟩).elim
    exact hc (Or.inr (Or.inl ⟨_, _, _, _, _, _, hab, hbc, hcd, hde, hef, h1, h2, h3, h4⟩))
  · apply block_if
    rintro ⟨hac, hcd, hdb, hae, hef, hfb⟩
    apply Classical.byContradiction
    intro hn
    have h1 : h (slot w 0) (slot w 2) (slot w 3) = true := by
      cases e : h (slot w 0) (slot w 2) (slot w 3)
      · exact (hn ⟨lit (slot w 0) (slot w 2) (slot w 3) false, by simp, by simp [lit, e]⟩).elim
      · rfl
    have h2 : h (slot w 2) (slot w 3) (slot w 1) = true := by
      cases e : h (slot w 2) (slot w 3) (slot w 1)
      · exact (hn ⟨lit (slot w 2) (slot w 3) (slot w 1) false, by simp, by simp [lit, e]⟩).elim
      · rfl
    have h3 : h (slot w 0) (slot w 4) (slot w 5) = false := by
      cases e : h (slot w 0) (slot w 4) (slot w 5)
      · rfl
      · exact (hn ⟨lit (slot w 0) (slot w 4) (slot w 5) true, by simp, by simp [lit, e]⟩).elim
    have h4 : h (slot w 4) (slot w 5) (slot w 1) = false := by
      cases e : h (slot w 4) (slot w 5) (slot w 1)
      · rfl
      · exact (hn ⟨lit (slot w 4) (slot w 5) (slot w 1) true, by simp, by simp [lit, e]⟩).elim
    exact hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hac, hcd, hdb, hae, hef, hfb, h1, h2, h3, h4⟩)))
  · apply block_if
    rintro ⟨hac, hcb, had, hde, hef, hfb⟩
    apply Classical.byContradiction
    intro hn
    have h1 : h (slot w 0) (slot w 2) (slot w 1) = true := by
      cases e : h (slot w 0) (slot w 2) (slot w 1)
      · exact (hn ⟨lit (slot w 0) (slot w 2) (slot w 1) false, by simp, by simp [lit, e]⟩).elim
      · rfl
    have h2 : h (slot w 0) (slot w 3) (slot w 4) = false := by
      cases e : h (slot w 0) (slot w 3) (slot w 4)
      · rfl
      · exact (hn ⟨lit (slot w 0) (slot w 3) (slot w 4) true, by simp, by simp [lit, e]⟩).elim
    have h3 : h (slot w 3) (slot w 4) (slot w 5) = false := by
      cases e : h (slot w 3) (slot w 4) (slot w 5)
      · rfl
      · exact (hn ⟨lit (slot w 3) (slot w 4) (slot w 5) true, by simp, by simp [lit, e]⟩).elim
    have h4 : h (slot w 4) (slot w 5) (slot w 1) = false := by
      cases e : h (slot w 4) (slot w 5) (slot w 1)
      · rfl
      · exact (hn ⟨lit (slot w 4) (slot w 5) (slot w 1) true, by simp, by simp [lit, e]⟩).elim
    exact hc (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, hac, hcb, had, hde, hef, hfb, h1, h2, h3, h4⟩)))
  · apply block_if
    rintro ⟨hab, hbc, hcd⟩
    exact packet_clause_sound h _ _ _ _ _ _ (hp _ _ _ _ hab hbc hcd)

private def premiseCount : Nat := 3020
private def finalIndex : Nat := 5419
private def premiseWords : Array Nat := #[
  0x19746b1b28bc711f92642f01db530e152498311af8bc901952a40f1b7d9ef01094d6501aeb3c91064294111f4a642f01aea64e1d7b5f1018a8420f0010e848000a862b1fdb8a8f1f952a4f0190820e1b52a62f1892da501d953f111b8a420f170b58911952a80f0010a64c152cba710170a86e1b949c7116ec9850001752a8,
  0x152a862f1b2c9c710ed91ab001b96c6e1d92642f0010ea8b1db92a0f1d952a8f14a8620f10f49a501fdb860f001fdb49000ec8660eb93a700a8334111db4be911fdb524f12c8b4310a8734511b795d1008642e101fdb286f01db0e8e0e48723008264e1000ec642e1db5262f1f88420f16f49870001d92a91fdaa64f14873a31,
  0x16ec42e1fdb92af01fdb4ce00170ec90012a847000a842b01972e8e0ed53ab010f4d6700015282d062c4e101b92842f192c642f0c86b831152878310108642e14c6ba5118c8bc51001b286b172a98701fdb242f1b2a620f192c420f1d513e711db59f311d28642f1fdb262f10873a51192cba51001aea881b972caf018e862e,
  0x1fd4842f0015264d10f8da70152b58711d52a82f16f95ad000152a6b194a864f001b94cb1fdb484f1b70a42f1db74a2f0174e84e00190e6801b6a84e001db8a901db94ae1db4820f1b974a8f0a6334111708b85110d4ba7017127a50000ca86c15387a5010c556311f8a642f14a53a310c94b6500e6a925000194cad18f53ab0,
  0x197b5f100174ec4e10c652310642b81100152649170c9871001b70ea10d67a5010f4da901952c86f169538501db96caf01fb950e16d93ab0001b92ab0e8c72500016ec2a01b90c8e17055a3100170e8a0018a8491b753cf0001b744b1fd952af01d9086e0174c86e1694b8501fdaa42f01f9686e01b8c84e1b92a42f1b52a86f,
  0x14c84d1b52420f152d9ab11db59e7110d89a5010a73451001970a6130e862f194b3a911974a86f16ca985010c8b25101fd8ece1f92a42f1283561101aec84e001752c61b97df511d952a6f1d97bf511fb2a64f1b513e7110b93a7010c4723101b96e8e196ddeb1130e864f1db8a40f001b6eca0008620d1fb92a4f0c64b811,
  0x152b9a711fdaa80f1b50c64f12c474311fdb740f12a934711d30ecaf018ec82e00130a4d1ca8420f1263561101970e2e16951a701948420f0eca90500108420e16f4d8701db4a42f12c4b8311f92420f128358111528b85114a9385116f95ab01972ecaf170c9a510196c84e0015284b150b9a711672fa5010d496700019526b,
  0x14e8b851192cba9101b9684e001b6ecc1d95be711db75e710a86321100152a89000a8627130ea64f194c642f00152a2b0e4a92301692d8701952a62f14a93a7116f498501db53f10150b3a711b513c9110ec723006284e10197dbf50000ca82a10d498501b753d100010ec670012a6281d7b9ef0108538310018ec4801b6e86e,
  0x130c6b1db4a60f1fdb952f0170864e0192a86e0ed4b85016fb1c901fd8a20f1b2a642f10d698701972ba5101d8ea4e18ca9a700170e42e152aba910012840b16d51ab001db930e10d4b8701b4ddeb10e6852301092d65018f49a701fd4a64f086a4c3015285831000ec84812a7561110c53431152a9a71000a620b0e749650,
  0xc95365016953a501086b2311b52bc511fdb464f16d4b89008653431000e864810a53a3101fdb4ee1526ba3110f8da9010d4b8901fca864f01d96c4e01d70e2e01970e0e1975deb11d52642f1db2c86f0a653431152cb851001b94c61fd4a42f1db94a4f0e77185001fb530e0ed71a9001d9530e016ea86e1d7b9ed0170b5a91,
  0x5001b970b01db0e2e10ec723110f4785001750e8e16f47a5001f90e8e1b52c84f12d4b6701db94a0f016ec80e197b5cf01b94a20f1952a64f01750e4e1528b83112b498700e529630152c98710019286912a5561101752e8e01b90e2e1db9742f10a55631191b3c901b92a64f106c52301b70c64f00190c8801b72a8e,
  0x1b793d101fdb0caf1a86420f01b8ec4e01fd930e001db4e814a8420f1db2620f08462c10192dbcb101b0c62e1fd8a86f16f2d8900c86b851152cba5118a93c711674ba501f48420f10ed56b11db8620f0e8a5030001b950d12a75851001528491d913eb1170d9ab112a95a71152ab851001b8a4918fb1cb0000e620a16f93ab0,
  0x1952ba910170e82e1b759c910016ec481db49e7110c8b2711892da7010d8ba900197530e1b50c86f000ec86c1fdb746f1694da501094b8501fa8642f1f86420f01b6ec8e192cba711fd4820f01db708e10f5369010e8b4311690f8700842b2111b52bc9110a934111952620f1fdaa62f10b93a5001b8ea4e001750aa0864ac11,
  0xec64a15287a3112c874511872fa500e94b870197b5d1001b7086e16ce785001cec64e1db9460f18d0ba701af53cb016f4ba9001fd8c6e1690d87019513c711d7b3f101fdaa82f000ec8680a86420f00152a6701db084e0ed8ba701fd52a8f0174c84e1950a84f1b0b5c711db75f311d7b9eb01b975c71194a842f001d70e8,
  0x168eb87001fb96ce01db730e1fd9220f01db0a8e01b72e8e1f52a62f001db94817193ad01b94bc7116f4da900016ec68190c9a51130e842f10c872511b52864f0010a849191b3cd0152c98511952a60f1fdb974f16f91ab0172d9ab11db2a20f152a7a5101b7262e01972a8e1d4a864f10f498501af91c90001f52a919513ab1,
  0x18d53ab01fdb2a6f1674da50016c420e001d8a690e86b25116c8b8711308620f1db4a86f16f93ad01672da500c9536701b4c420f01f7530e0a4338111d52be71192a642f1db8420f01db96ee0174ec0e01fdb90e1d52820f10f49a70152b9c511f952a8f0e6c92301db4a20f01b7084e10f4765001b70c4e0014c86d04287210,
  0x1b72c6e1db9746f01d90e6e197dbef0152658310014c86912879a510170e20e17347a501fda620f10d6985010ecb431001b50a90108620e01d8e84e1952c84f10c55a3101d9084e064c2e10001aec6a108632110010c64b130ec82f1d92420f10ea92700197086e1928620f1b52a82f1ea8642f16d95ab0084a6c301074d650,
  0x12a64c1b4a9c5119753d1000130ec912a534311b953c711fdb8a0f16c8ba711b974a2f00190e8a1692ba70010e864e1d52c86f018ea64e0170820e12a8420f16f4d8901faa420f042a92100170e60e01ae842e018ec20e00190e4810ec925110e8b45110ecb451064a2c101b52a80f0012c64c17129a50130e420f1db53eb1,
  0x1b92a20f01970c6e01b7062e00152ca901b8c86e00152ec9000ec86a0175308e0197286e1728ba710ed536901d9b3ef008642a11190c7c5100ca640e1aa93c5110ec947001d96c6e0018ec8a00152a8b1950c84f1db13e91000c86491db52a2f0c84b811152cb891152b5c9101fb6c6e00e8640e1db92a8f1b913c710ed518b0,
  0x1b4a864f0010ecab04286e10170d5ab118f73ab016a95871173478501ea8420f126358111690fa5001d8ec8e0c86b8110017530801b96e6e01aec82e1fd52caf01752e6e10e8b27117149a50001b264b150b385100ca420e1b751cf004286c10018ea84e001d52ab106252110eca90701fdb842f1d48420f000c864d1ea6420f,
  0x16d518b001b0864e18a6420f17349a50001db0a8152cbc5110d4b8501d52c84f1fb92a8f1daf3eb11714ba901d95beb1082a5210001b2a690c86b451001db96c0174a86e1b90c64f0188420e01f90e6e0194c64e0e8a32101fd8a42f1526b85101b8ec8e0862ac1112c6ba510ed4985001b70a4e000ca62a1b953d11190bbc71,
  0xe4832101fd5220f0c8a74501b2b9c711fd8a64f10d4965001b0c64e00192a6b01fdb66e001b2a891b28bc5101b70e6e001970c71970c64f01b4c86e1d48642f0ed49a5000170c8801b8a84e0eb53a50130ec62f1db95ef000190ecd01d96e4e00152c471d9b3f101fca420f1fdb840f17153ad001db94ee1db9220f1db0ecaf,
  0xed47a501fdb942f00192a691b975d3118fb1c9010a93451152b5e91152a9e71016ca84e1098da700c64b43101b970ee1926420f01b8e84e10a7385101fdb0ee0010a86a001b70aa001953060eb93a90001db52601972a6e1fb52a4f10773a5010c492311b4a842f16d518701af91cb0001b972d150d3ab1086c4e301916da90,
  0x192ea91d52620f01dae84e192a820f016e862e01972c8e19513cb11526b831001db96a0642ac110e8a72501fdb880f1d52a62f016ea64e1670ba500c62b8110842b4110e4c92301fdaa84f010e860e00152a6901d90c6e1f52a42f1db93e7118d0ba501094d8501f88642f0012e62b01daa84e00ec620e10d4b6501db52caf,
  0x1b96e4e0c82b81101d6ec4e152b589110ecd2b114ed38b11db93f100010eca91670d850000a642712e4b4311b759cb1001db2a900152a870190e86e1726ba51170b38511da8420f1db52a8f1b970caf0016ea881b52be71001d94ab1fdb924f001d53061b7d9eb00019528b10d4ba50130c620f1b52a42f1b913cb11fd8620f,
  0x1db75eb1001926491fb2a42f00170e4a0c86b2511fb4420f152a860f14eb3c910170e84e01fdb96e14eb3c711d2a820f001b0c880012c64d1b153c901e86420f0012864c0190864e0a8472311b974a6f01eec64e1b95262f064334111fd4a84f1fda820f0e4a7230169538700eb478500019750c1670f85010d536b01db8be91,
  0x175242e0e98da7010c958711b52620f1ca8642f10c756311b952a8f0ed738b001db90ee152c7a5101fd6e6e1b2a9c711972ba7101fd70ee10a5383112a854310e9538701064321110ea32101b8f3cb1018ec84e1972ba9110c99a5101752c8e018e820e10a55a311b759c710012a86801b72c8e16c8b8510c6556311fdb744f,
  0x1fdaa86f0170e80e0196864e170b587118a93a511694d8500015284d0128420e001b966a1b94420f0106420e15093a7101d6c86e1508b871000ec8460ed7189010773850191b5cd010ea52301db74a6f00ca842e001b968a0c42b8111ac8bc5101db6c4e0ec85030194c842f1db9520f01d96c8e0172c42e1d92be910186420e,
  0x16ec20e10ed3ab101db0c6e18f53ad016d4ba9012c49a31130ec42f10ed34b116d0ba901b72ecaf1db13e71152cbc711db53e9106285210010e840e1b52c62f16f4da70190dbcb11094da700eb49870170d58b114c6b85101b7042e14c8ba71001950ab16a93a5101970c8e10d4ba901d92a64f0c4a703010f498700ed4b870,
  0x175262e1b48420f0196e84e10a93a711726b8510e9476501b52a40f1672b8501b90c84f1f26420f00196e88042a72100c86b4311db8a64f166eb8501fda864f152ab87101d6a84e1b193cd01952be9110a75a511b2b9c5116f8ba901af97cb016c8ba510ed4ba5015249a3110ec72511db2842f00192a4b0190c64e15287851,
  0x174c42e0174ea4e1fdb882f00ca840e01970e8e1d92a42f1fdb440f001b90e6001286491508b8511db53f1110a53431082a4c1000e8642e130ec64f01f970ee10a95651001b73061b975c91172cba91001b94a7197dbf1001db970e10843211152cbe910e64b23114a7385110e8725101aca86e10c69231190bbc5110c85231,
  0x16d51a700000000101750c8e000e860a0174c64e01fdb6ce001b6e880e98ba501d973f1110c6b231001b90cd1b8a9e7112a8642f1d88642f10a93871016e864e1fd2642f0012a86c01db70ee12c8ba710c64b8311526420f1952a86f1b9d3ef01fc6420f152cbe71001950a9172a98500196ea8e1952a20f01daa86e00c8642e,
  0xedb3cb010a95671000000001890ba500826521010d47650001952ab001b950b194cba5101fdb70e1db2820f12ca98701b50a64f0014a849190d3ab1152a98711b4c842f0c84301012c498311fdb922f14eb38710019264b1d7b5ef010c958511b153cd00190c84e001db4a91f2a842f192a420f01fb6c8e001d90a916753a50,
  0x1952bc711b52ecaf00ca820e0017530a001750ea0010c86b00152a4b10a55831082650100e64321010ed38711fd2864f01aea86e12c8ba510190c42e0016ec8812a99a510190e64e0a8478311b92642f130ea84f0196e64e10d49a5010f4965019513e7101fdb6ee1db7442f10ec52311928642f1fdb920f00ec820e1ca6420f,
  0x170e62e1b0d5cb112a55831001db2891096d87001d6ec8e1db95eb10c4a723001d96e8e1f52a64f1b795cf001aec62e1b52c64f001fd2a90ed538b01528642f1fd4642f12a956311528ba51010e862e0175264e000a420b001b970701b8ec6e01fd6ece01fd6e8e1952a82f084630100010ec871db79f5110c432110010ea4b,
  0x1b9d3f1001db6ece01b90e8e1fd92caf18ed3ab1150cb8910e72d6501b2b9c91152c9a711fdb940f130eca4f1b7d3f100196ec6e062a4c1012a758111fd52a4f0c685030197d3f100012a64d1672f850001750e81b195cd001b70a8e01d6c84e195b3cb01fd4620f16953a701f52ecaf0018ec681b2a842f1b0b5c9101fb6e6e,
  0x1d90c64f01f96c8e19753a5108426a110edb9cb0152bbe7101fdb94e1d7b9f501fda642f16f538b0000a840b130eca0f1d8a642f170b5851001db2ab14c8ba3110ea723001dae86e1286b45101db50ee01d96ece14a93a51064832101712785000170e861094d670084c72301f2a642f1fdb2a4f1db53ef001b96ece17075831,
  0x196ea6e1db9286f0642b2111d90ecaf18ec9a501094b87014c4b831170958311d50ecaf0c64b41112a558111b72bc71001b74ab18c8bc710174e86e1f8a420f001b70c70197084e001b90ea01750a6e1b2bbe910c94b670001530cd01db8e8e16d0b8701242541101750c4e1fdb4a0f1718da90150738510014a86d0c643010,
  0x15285a31000c864c19513a71001d50a90a4334111fdb220f06435811152a9c511db73f110842b8111b953f1001750e2e001d2a891d913e910015240b001b50ad1d52a64f1db952af1db2a42f12ca94701f952a6f1952642f0019242b1db92a6f1b2a820f1870da5006428a11018e420e01b0e42e0012c84c10a95a51150c9a51,
  0x130ecb0a6432111b52bc71018ea86e01fdae6e10d49a70152a78500012a42916951a50016c642e01aca42e01fb966e1db8a82f1db75e91000c620a001daa490170c42e1af93cb001d8ea8e001b96ea01b92a8e1b4c642f0e4a32101fdb486f18f2da90001fd96801b7242e1b513eb110ec5230018c864e001b52a901db96ce,
  0x1b50cd18d71ab01728b871130ec84f1526ba51042c8e10000e864a016e640e10e8b231000ca84c1f52864f01db94ce1db95e9108435611152a820f14c6b83110d89a70190c7a510846321001b6ec4e10e6b2511284ba3100152c67000ec42a1728b85112a894511fca620f12c8b4110170c62e10e8523012a95671152b5e71,
  0x1db950e1f52a40f1b9d5f101db93f1101aec42e150cb87101f96e6e0196ec8e0eca50301db90a8f0eca7050001b90a601750c2e01d8ec6e1286420f1970ecaf130ec86f1fdb8a2f001d94e800152c870170c86e1b2d9cb110d6785001b0e64e1095367001752e2e10ecb47119513a911daa864f0010ec6b0170620e150b3871,
  0x8264c10000e840a0a86583112c654311fdb748f1890da50016ea84e10ed38b101d6e42e1f52a20f10d6b8501d95bf3114e93a511fdb520f1fdb2a8f1b791cf0197b3d10001db4ad1b52a20f0843381101daec4e1d2a420f18c8ba7116f49a70130e642f1694b870001973080175084e19751af015093a511fd8642f10d8ba70,
  0x1b8a890e84b2311262b4111892fa700a8734310ed4785019513eb101fb968e1b4a420f01fdac6e00ca620e1d88420f14ca9a70001b90a9150b3e911b913e711694da70190b5a711db90caf001b52ad1946420f16ec987000c8640e001d4a49001b950610c69251001970e81b50c84f14a8642f10f95ad01b953cb100000004,
  0x1d96e6e16a958510170e40e001b4a891db2420f1952420f1b0cbc711fdb6caf064830100ed8ba9001750a8e10f738d00864b43112435611152a9a500012842b1930ecaf00ca860e0010c42b152a842f0ed73ab001b9730e001952a61b2cbc511f52a60f108c72501690da700c82b4111db8a20f000c86481728ba31018e864e,
  0x14a538310196ea4e10f47a501fdb4a8f0086420e1d52a80f1b94a62f14e93c711fb52a8f01fdb06e1734d89001750e0e12c87851000a864b1f4a420f01970a6e001b952d0864341101972c4e06433811152dbeb1152cbc9101fdb30e18a93a710ed71ab018a93c5110ca92700e2852101975bcb110ec9270150cba9100108648,
  0x1eec86e12a556311952ecaf1fd92a8f1db52a6f01fdb8ce01fd96ce16ed38b101b6e84e0e8a705016d0ba501db50caf10d69a7012b496700018ca88152ab83101d8ec4e10f93ad018f51ab0196f3a911b53deb11953bcb101fd94ee1b94a42f1db51ef00012a42a10c956711b952a0f0172864e1b72bc910190e82e12435811,
  0x6482c1001db96ae12a7583100e8620e1b975cb100ec840e1974ba910c865030130ea80f1b4b3c71000a8647108a5230018e620e12c478311b92420f001f90a916d51a900012a629064a32101714b8901f30ecaf1daa642f10a9587100192a491950a42f0eb5387001fb970e00ec420e1728b83114a6420f1db9748f15073a51,
  0x1b72e4e086a4c1012c4b43101d9730e0a6556310170e64e01f96e8e1fb2420f17095a71104c72300010c64d062a5210152ddeb11fd8820f1db8a80f0e94b8500ed536b01b593d101b0b9c911f28642f150cbc911db9482f1db4be7101fdac8e1db70caf12ea74501db9440f0019286b010e640e1fd2a86f0c8a72501fd92a6f,
  0x10f2d69001db6c2e0194c86e01b90e6e152a420f10f536b01d2a842f016e820e0170420e0175304e1fd92a4f150c9c51172a9a7006482e1014c4ba311b7d9f5014a938710008642a1d52a60f1db9442f10b5367001fdb88e01f96ece107536501d50c62f0016e6480008620a166ed850016ca64e0012e42b001b70e8001752c8,
  0xe8432101fd94a8f0e6832101fca842f1b513cb11d8a864f01750c6e1705583101b72e6e1950ecaf1b74bc91152a620f1b7d9f101fdb4a4f0172c86e0864321118c8ba51194a862f150d3891001fb2a910ed9ab10a6558310012e64d1094ba50170b5a5115193ab0001974cb1da8642f01b6ea6e0196ec0e150938711d4c842f,
  0x14e93c511fb92a0f01db0e4e0014a8690ec87050001daa890174ec6e0012a6481fdb4a6f12a654311d952caf1db2a62f0e8652301b28420f18db1cb001fd950e01b90c6e0a6258110c64b2310197262e01b7064e01b70a6e1db2a64f10d4b6901fd4420f17349a7001b0c42e1fd4a62f01aca64e0e86321001db686e12c6b451,
  0x1b30ecaf150d3eb110c4b2310170e86e00c8420e1af51cb000152a0b1aa8420f001fdb8801d0e64e001970ec01fd970e10f8da50001b70c9150b3891016e420e064a8c100842741110a756511db8be710174ec8e0e6a5230018ca42e10a9585112c4b4111098ba5010c79a51152b5a7116fb5cb01b513e91001528690c653431,
  0x84a2c1010853a310013086b1952c62f10d87a50082a6c1001fb8ece0864b23100ec860e10c632111faa642f0e6a50301096b8501692da5016db5cb001fdb6ae018ec62e12a3581110ed34711094b650016e642e0eb53a700e973a700196c86e130c842f1fdb526f001b70ec10c79a3101b6842e0174a84e172cb851194a642f,
  0x12c494311fd92a2f152ab8111f2a864f0a9536700170842e10a734111fdb460f17095a511d86420f1db74a8f0e953850000e864612a894711fdb742f01d70e8e0eb87a50130eca2f01b6e42e062850101b93deb11b70c86f01b6ec6e1b97420f0190c62e10f4d69012c69a5101db8c8e16f93a90196d3ab11fdaa20f194a420f,
  0x190b5a5110ec72500eb538900012c62a1db2a84f01d70e6e0a95365010ec32111d52a40f1b86420f0c84b43100190e8816d0ba701b4b3c510012642901daea8e0e9536701b48642f1db52a0f001d90a812a934511b90c86f1fdb94af10ecb25117075a51196f3ab117195ad0194b3a71001f92891fdb2a0f10d6b8701fdb4caf,
  0x197062e1b2c7c51170d38b112a6420f01752e4e1286ba5101b9084e1db9522f152a640f0015260b018e842e1db92caf001fd74701b70c6e01fdb86e12a658310190640e1fca642f12d4b690109536501fdb946f001b94a901d8a84e001b926b00152cad1d50c84f001daa690170860e0c42b411152a642f1b974caf12c2b411,
  0x1db59eb11695185001aec86e150b3a9101db8ece1f48642f1b951cf01b8a642f18ed3cb1001db8ab016ec64e016e860e0175086e1fdaa60f0190c86e18d09a5012a8745108624a1116db3cb016d91cb01724b8311b953c911d46420f01b70c8e1aa6420f0196ec4e01db0c4e16751a50001aec8a001b70cb1aeb3c511fd94caf,
  0x192a9a511db90a6f01b96c8e150b3a5116f49a501fdb442f1b2c642f1fdb480f130a864f01fb930e0a653831194a620f042a8c101db2a40f1528ba711d913e71001b96ec1084b2310eb89a700a993a501fd8864f0e94d870197dbed016d0b89000194a6b1fc8420f16f53a70000ca20a0190860e1b70ecaf12a958111db2864f,
  0x170cb89101b8e86e1970c86f0172e62e0864ac310642b411190b3a910010ec47001b0ecd10a99a710196e42e1b50a84f150b9c710e72563010c758511726ba3112a95611016ca86e000ca80a1690b870194dbcb1108534310852d630170cba711b6d3cb100ec640e01db8e6e16d51890152a98511db2ecaf001fdb89150b3c71,
  0x152cb8711fb92a6f00ca642e086538310eb89a500e2872101b4a620f18e93a511d95be91150cb85110ea72501db9486f01b0e84e17075a310a85343101db706e171b5cd01098da501fb2864f00130c8b172cb89112c658311b4c864f01b7082e1886420f00130c4b1714d8901b2cbc710196ec2e192c842f0012842a19153ad0,
  0x1db2c64f0018ea881690ba700e98ba701086b2510865563101db966e0015280b1948642f14c8ba51000000031b193c9001752a2e0016ecab0a649831194cba911db9744f0e92d6701fdb264f1694d87010f538d01094d8700190642e001952a901970a8e016ec86e1d2bde710428701000194a8b0a6534111db94caf1d953f10,
  0xeb498500190a84e1af51c90001d974712a95831064c8e30001b92a918f71a901528b87116a95a71190bbc9101b6c84e195b3d10168ed85010b53650000ec6481b973cf10192c86e01db0e6e001b93061d97440f01db6e8e0196a86e01fb6e8e1fd2a64f0197282e1db4a84f1284341100130ea900130a8d0016ca881b95240f,
  0xa864c1672d85001db0c8e1b4cbc910c84b23118f71ab01daa420f0e6852101952842f152a864f1508ba51152aba511db94a2f1fdb948f01970e6e152ab891001d70a8016ea42e0015262b0190e62e00172e6a0c2650101b0b3c711d96ecaf18a95a5101d8a86e001d52c9152b9e711d753f100168642e10c83211170cb871,
  0x1670b8501db9484f0e42b21118eb3a7114a73a510012620b01fd8c8e001db52d1b0d3cb10010ec8b001db70818eb3a9112a95871190cba71188eba501db6ecaf14e93a711fb92a2f10d69a500a429811172cba511b52be91016ec84e001b2ea91952864f0172c62e0ed4b89001ae864e1db8820f0c8a50301b0b5c511d52a86f,
  0xe8a523010a934711af95cb010e692511f92a64f064c92301da6420f0175064e0a435811001b52ab18a95a7101db906e0864321001fd50ee152a785101970a4e1b093c511d92be710008420b00150ca91d52a84f10ec925010edbcb10108640e018ec64e01d70e4e1f52420f19753b10194bbc710e98da500e973a5012a65411,
  0x152b9a911db5240f1d513eb1108734510008642b001b52ac08433411001d8a89186eba5001fdaece001f92a916fb1cb01fdb944f12a2341101b70e2e1b88420f12c8b4511db13eb110e8b2510c6a503001b9530e1b95286f001b53061fd92a0f0006420a10ecb2710012e86d1db4620f10c558311db93e911f952a0f1b7d5f10,
  0x194cba711aed5cb10e9718701fb52a2f152a7a50130ea86f00168648018ca64e170cba911db2be711b2cbc911524b83101b6864e0015220b12c6b4310ed718b01b513c71000ec646001db52910f53ad00014a6491674b850001b50ab018c842e1db8a62f01b96c2e1928420f0e52763001d90e8e01cec42e1fdb820f18d0ba90,
  0x1fd96ee018ec86e1b950caf00170e881db74caf1890ba70150c987112a434110166420e1b935c711d4a420f1094da501306420f1694ba500e6a90500a85341101b96e2e0190862e18f4da901b28642f1f28420f1b52842f084c6e301db8642f00170e68084a6c100ed4ba901b50c62f1b0d3c51167518500e971a700197264e,
  0xeb536701690d8501b193cb00010c62b1508bc5117149a701fa8420f001db90801b6e64e10c4b4310eb5369012a9585101b92a6e16f53a90152a840f1b2a864f00172a690c84b41118ca9a500a4278110a993a701d9b5f101f52a86f0014c8491b50a42f12a756311b52a60f01b90a8e0016ec4a00ec842e0175284e08655811,
  0x1db9464f00196ecc1db72caf1d7b9f101fdb8caf10d478500872d65016f538d010e65231016e842e00172e8a1242b4111690b8501524ba3100152a4901b0c86e12d4b6501d513e9101b7286e18ed5ab101752a4e01fd968e1952c42f0c4a90301db94a8f1d4a642f1072d650170d3ab1016ec82e1b953cf001b9086e0a973850,
  0x1db8a60f01aea84e1086b85108462e1016d91ab01b7d9ed00e4a703001fd90ee042a6c10171b3c9000170e4812c47a311db93ef00e973870016ec62e12c6b85101db684e0019508b16951870018c420e000ec64c1db4642f1042721116f2da7012a85a31152cba911ac8bc71130a642f018ca86e01daec2e12a8640f00000002,
  0x18d09a70001db749000ec84a001d2a690172c84e001db969000ec62a1d52a42f1952a84f01b8ea8e18f2da70130a842f01d950ee1690da5010f2d65001d6ec6e1064b231130eca6f001b96e71b90a42f1db2c62f0168620e0012a42b010e642e1b9d5ef000ec862e086430101f52a82f1714785001daea4e0019506b01fb96ee,
  0x1b970a10e6b23110ecb29117147a5001970e4e0190840e0012a86900170ecd188eda7001b6ec2e001b96ca01b96c4e018e640e1d793f101fb92caf1d2a864f00ca862e1db2a80f001b508912c65a310018864810f536d01294b670152c9a5114c8b85101b7284e0190a86e01972c6e0a8538311b52642f172cba71104a7230,
  0x10f4d8901fb2a86f01fb6ece01b90c4e001d4a691042b211001970ea16fb3cb012a4543116f53ad014ed3cb11284b8311db74a4f1b2a862f0174ea6e01f96c6e0a87341110e87250010e620e01b7282e01fd966e001b94ad0012c86c190b3a510168640e1b4cbc511b2c864f1975bc7110f4d8501b952a4f08435811001b90e8,
  0x14eb3a910196842e1b0b3c511fda420f0c6a9250001950ea01750e6e01db6e4e12a474311aeb3c710e94ba501fdb8a6f17153a9016ed9ab101972e6e12c8b47110e8d2711970a84f190cba9110ea94701b92be9114eb3a711f2a420f0a8652311f52820f1b2c9c510a6438111db74a0f0012642b1975bc9116f4b8900ed49a70,
  0x1d952a4f1265583100195089194b3a511db2a86f0018a649001952cb1db8a84f0864b8311db2642f0c42b2110170862e0ed498700196e86e016e620e152698311728ba511b974a0f1d8a420f001fb4a9152bde9116f51ab0106a52300196a84e10e6b45116d538b0001b528b001b4ead01b7530e1714da90001b94e61fd8a62f,
  0xa8738511b913e910010e648152b9c91001d52a91692d850001b8a4b1db95f10001b4a690015282b0190842e1b52820f150538311fd52a0f001b506b174d9ab10e953650010e420e12c8b8710a97387001b70e8e001b2a491508ba7119753af0000ca42a1890da701fd94a6f1fca820f0012c86a130c642f001b95260010e866,
  0x1952c64f1faa620f1fb2642f0190620e1faa842f10ea925001b6c86e0e487210062a8c101b953d10170b5a71000ca64c1fdb2a2f01db6c8e016ca42e0010c84d1b952a2f001b94a6001b508b1b2c842f01d8ea6e104292110018ec6a0e94d67000170ecb086a2c1012e6b4511096ba50018e860e1b95de911ad91cb00e4c7230,
  0x152a987001fdb68e0006420b108c52301094b67006435611001b8ea71974ba711b4bde7110d4b6700190e84e1092d67014873831001b6ea91528620f01b9708e1d52be91042c6e10130c420f01db086e16f2da90130a420f1db95f311b753f10150d38b110a938511294b650197b1cf016ed3ab115053a3119513e911d2a642f,
  0x14eb38911734985010c2521115247a311b46420f12b4765018ec9a70010e820e001b948b018e642e01daea6e00196eca152bbc7101b0842e1974a42f01b70e4e170758511b713cb1172cb871001db94910ed58b11d952a0f1b95242f1fd8a84f14ed3ab10192c84e1d52420f1b95deb11d972caf10a95a710010a64a1db974af,
  0x172e64e0c48703010d8ba5001b90e4e10ea745010c7565100170e2a10a79a51001b8a6916f518b01db9524f01b8a86e1738da9001d970ee1675385001b6a86e0172c64e18a8642f1b52a64f00192a8916f95cb018e93a710197082e1670da501870ba501d50c86f1b72bc511f96ecaf00c8620e001b52c91b95df31192c864f,
  0x1fdb482f1b97462f1fdb8a4f1b92ecaf1308642f01daec8e0016ec8a001730e6152a9c7112a8583110a7585110c956510a4356111db91ef012865431106a925000ec864e1096ba701fdb52af01752c4e1fb952af000a864d1fb52caf1db2be911b6ddeb11db9480f126434111b52860f126556310012c84a0170642e1fdb462f,
  0x1752c6e001f97081b52c42f1b88642f1fdb522f1db53e711aa93c711b974a4f150d3cb1016c864e01db6e6e0842ac1101b6ec0e0012a86b0c84b8310e6c92501d952a2f10f496701db35e7110e472311b4a642f106c9250000e842a1b95220f0c8a7050001752881fb52a6f10d4987001d90c4e10e4b2311690f8501974a64f,
  0x1b74cb1692b8700010e64610c758311b52a84f18f29a701db94a6f1d9b5ef01b0cbc911264b4311726b83100e8420e1d28420f1db95e71150b3e7100c6420e1fdb4a2f001952c90e6a321018fb3cb01db4a64f190d5ab11db5284f171498501b4bde9116d53ab0001fb74900ca864e170958711f952caf0175286e1fd4a20f,
  0x1fb70ee1db92a4f001b70a8010e842e1d26420f1b90ecaf16ed5ab101d8e86e1950c86f152c642f1c86420f16edbcb10014c6491b26420f1282b4110ed93ab010f4d6501b52c86f001b9747018c642e01aec64e01b7264e1952820f0012a6490e973850001db9681db9420f16ca98701db59e9101fb94ee1fd52a6f1db5220f,
  0x190b3a71000a642b1fdaecaf001b2a6b1fdb2caf1db8a42f018e840e14d91a9012c6b4110188642e1284b4311fdaa40f14c8b871197dbeb001970c4e1690fa7012ea94501fd2420f01db6c6e01d7530e150c78510019524b150c9a711b90c62f0018ec88001b90ec1692da70001d4a890174a64e12a9565100170c4a1d50c64f,
  0x1286b8510010c86d1db52a4f01752a6e082a70101724ba31192a842f0170c64e0170640e12a75651170dbcb110ed3a911b952caf1b96ecaf16ed58b1152c864f1b0b3c910e2a5210001db5061d6dbeb10174ea8e150cbc7110f4d87001daec6e01972e4e1d52ecaf084a32101b94a86f001730cd00172a49108a725016f53870,
  0x1fd8420f0190420e0175282e0168420e016ec40e1b8a620f00152a29001d2ea901fb90ee1fdb420f17153cd01db92a2f1308420f1098ba7001d90c8e01b72c4e01d6a86e01fdb8ee170958511aed3cb11b92bc910e865210001b94ab001486491daa9e7101fdb50e1f52a84f1b4b3c91171b3cd01fa6420f16f53ab01f46420f,
  0x18f29a500e771a50000c842a1b093c7112a4943118f2ba90000c8647150cba711fd52a2f0ed8ba5000e6420e0170a84e1fdb74af1952a42f15265a310174864e10e4923118f51a900174ec2e150c7a510172e42e01fd6c6e190b5a910c86b411000e642a171538d00012a84915093851194bbc511528420f15269a311db2c84f,
  0x1b950ee18f53a9010a73a5101fdae8e0e463210018ec42e0c62b411194bbc911db8ecaf10e852310190e42e1952ba710197284e10ed5ab11b953f11001db0e800130eab001974ab0174ca0e1952be710175306e14e938711674d850001970a81b2a420f0197042e01b8ea6e001db3061b92bc711b973d111508bc7110ec9271,
  0x170840e01750a4e152b5a910e8c523016f538901db9462f150c7c511b0d9cb11d4a842f1db93eb11d9b7ef01694ba7001b0e86e18ceba7010b53690001b952b1b95de7101b6ea8e064a8c301950c64f0197242e000a8649001b946b001b52cb0eddbeb00e94ba70192a864f0e26521010e6523017095a310e6c523001b0c84e,
  0x1db2a82f18f2da5001752a8e1690ba500174a42e01b9706e0170c84e0e8c72301b50ecaf1b94bc910016ecad001fd9491fc8642f1b913c91197b5cd01fb52a0f016c842e0015264b1b92be71001fd5291db9240f1b952a6f1d52a20f150b3c911f52a80f06284c1018fb5cb0001970cb1f952a2f1f52620f0c6a54300e94d650,
  0x12c4ba311872da5010c6b25101db968e1950a64f12a3561116db1cb017193a90016ec60e130c864f1fd8a40f130ea42f16fb5cd01b0b9c5119513c911b6f3cb11486420f086254110015242b08642c1000170e6a01fd530e0016ca481aa8642f16f478501524783110d47a500197064e01cec86e1b4cbc7101fd6c8e000a642d,
  0x1952bc910016ec6a1db9740f016e840e001b97060010a82a12b496501b913eb117149870150b3c5101b6ea4e0012a42d
]
private def learned0 : Array (Nat × Nat) := #[
  (0x3c651e6936, 0x319356160),
  (0x2af5136, 0x331356160),
  (0x2b01136, 0x3e7356160),
  (0x2364d1e736, 0x3eb356160),
  (0x33e51a2936, 0x4ad356160),
  (0x226c914, 0x4b3356160),
  (0x1e6c6f4, 0x4e1356160),
  (0x22b3136, 0x4e9356160),
  (0x34655a6b36, 0x645356160),
  (0x1a6c8d4, 0x693356160),
  (0xa6c254, 0x6c1356160),
  (0xe6c274, 0x781356160),
  (0x5a2254, 0x1095e247fecf041e),
  (0x2bcd16248d, 0x858f123ff),
  (0x3c6cda273a, 0x86ccf041e),
  (0x2273136, 0x87b356160),
  (0x11e48d3, 0x888cf041e),
  (0xe6c474, 0x899356160),
  (0x15a24af, 0x11d9e247fecf041e),
  (0xbccd6826c, 0x920f123ff),
  (0x15a20af, 0x1255e247fecf041e),
  (0x457de2ead1, 0x970cf041e),
  (0x467de36ad1, 0x97acf041e),
  (0xbcc9a824e, 0x9c8f123ff),
  (0xcf4, 0x1401e247fecf041e),
  (0xbcc92824a, 0xa06f123ff),
  (0x1bcc8e24b4, 0xa18f123ff),
  (0x23cc5222b4, 0xa30f123ff),
  (0x11a248f, 0x1475e247fecf041e),
  (0xda46d1, 0xa46cf041e),
  (0x3c5cda26b6, 0xa4ccf041e),
  (0x1e6c2f4, 0xa4f356160)
]
private def learned1 : Array (Nat × Nat) := #[
  (0x2464d26736, 0xa51356160),
  (0x11a268f, 0x14c1e247fecf041e),
  (0x45ede32ad1, 0xa62cf041e),
  (0x1344d6446c, 0xa6ccf041e),
  (0xb4496424c, 0xa70cf041e),
  (0x1bcc8e2249, 0xa90f123ff),
  (0x3c6d5a2b3a, 0xab2cf041e),
  (0x3c76b38d5a, 0xac6cf041e),
  (0xd1806a, 0xb1e8ac561),
  (0x2276ad1, 0x1641e247fecf041e),
  (0x3c6e6f4d38, 0xb2acf041e),
  (0x1bcd1a868e, 0xb46f123ff),
  (0x3c76738d3a, 0xb9ecf041e),
  (0x15b48db, 0xba48ac561),
  (0x4d6de6ead1, 0xbbccf2be5),
  (0x2282ad1, 0x17b1e247fecf041e),
  (0x2bcd16208d, 0xbf0f123ff),
  (0x33e55a2b36, 0xc21356160),
  (0x1ab2d36, 0xc43356160),
  (0x1c648e6536, 0xc53356160),
  (0x2c64d66736, 0xc59356160),
  (0x226c514, 0xc6f356160),
  (0x3c655e6b36, 0xc77356160),
  (0x3c755a2b9c, 0xc98cf041e),
  (0x456de2ead1, 0xcaecf041e),
  (0x1344d2446a, 0xcf8cf041e),
  (0x11bc09208c, 0xd208ac561),
  (0x227aad1, 0x1a81e247fecf041e),
  (0x3c5cda2736, 0xd5ccf041e),
  (0x15a22af, 0x1b3de247fecf041e),
  (0x22e4d1a736, 0xdb9356160),
  (0x9a24b4, 0x1ba5e247fecf041e)
]
private def learned2 : Array (Nat × Nat) := #[
  (0x23e4d22736, 0xde1356160),
  (0x1a2034, 0x1be5e247fecf041e),
  (0x22e491a536, 0xdf5356160),
  (0x13ccda846e, 0xdfef123ff),
  (0x2464926536, 0xe1b356160),
  (0x1e6c4f4, 0xe39356160),
  (0x45f5e32ad1, 0xe86cf041e),
  (0x93c04e08c, 0xea88ac561),
  (0x4efde7aad1, 0xec6cf2be5),
  (0x11e08c, 0xedc8ac561),
  (0x15b068c, 0xede8ac561),
  (0x1a3acfc, 0xef0cf041e),
  (0x9e44d3, 0xef2cf041e),
  (0x13ccd6846c, 0xf2cf123ff),
  (0x3c6e6b4d36, 0xf58cf041e),
  (0x166c2b4, 0xf69356160),
  (0x15b08d9, 0xf848ac561),
  (0x1628af3, 0xf88f123ff),
  (0x2c64966536, 0xfa5356160),
  (0x5f862ff360, 0xfc91347b6),
  (0x11a48d1, 0x102ecf041e),
  (0x5e762f735c, 0x104b1347b6),
  (0x3c7d5a2bbe, 0x1054cf041e),
  (0x13cd1a848e, 0x1056f123ff),
  (0x1bcc8e2494, 0x107af123ff),
  (0xda26b4, 0x211de247fecf041e),
  (0x2b3935a, 0x10991347b6),
  (0x23cc9224b4, 0x109cf123ff),
  (0x3c766b8d36, 0x10dacf041e),
  (0x2bcd16268d, 0x10f6f123ff),
  (0x126c494, 0x1145356160),
  (0x2be5162936, 0x116d356160)
]
private def learned3 : Array (Nat × Nat) := #[
  (0x2be4d62736, 0x1181356160),
  (0x166c4b4, 0x1199356160),
  (0x1bcc4e2254, 0x11b0f123ff),
  (0x15b468c, 0x11c88ac561),
  (0x6af, 0x487bc48ffd9e083cace8e1),
  (0x1e32d36, 0x24ad9e083d356160),
  (0xd1826a, 0x12608ac561),
  (0x1a32cf8, 0x1272cf041e),
  (0x11a28b4, 0x24f9e247fecf041e),
  (0x1bcc4e22b4, 0x127ef123ff),
  (0x13ccd2846a, 0x129ef123ff),
  (0x3d7d9eeb3e, 0x12acace8e1),
  (0x23ccd226d4, 0x12e0f123ff),
  (0x3df59f2b9c, 0x12e6ace8e1),
  (0x157c, 0x26126ac2c11347b6),
  (0x23e4922536, 0x1361356160),
  (0x35655aeb9c, 0x136357ac3b),
  (0x1e32cf8, 0x1390cf041e),
  (0x66fe33b35e, 0x13af1347b6),
  (0x9bc05208c, 0x13b08ac561),
  (0x13cd16848c, 0x13b6f123ff),
  (0x3df59f2b3c, 0x13c8ace8e1),
  (0x5f062fb360, 0x13d31347b6),
  (0x3d759eeb3c, 0x1410ace8e1),
  (0x1e36b5a, 0x28319e083cace8e1),
  (0x5e85ef6cf9, 0x144aace8e1),
  (0x1a6c4d4, 0x149b356160),
  (0x273af3b, 0x29759e57caace8e1),
  (0x13cc4a22b4, 0x14c6f123ff),
  (0x12b2936, 0x14cf356160),
  (0x13cc4a2274, 0x14daf123ff),
  (0x1a6c6d4, 0x1501356160)
]
private def learned4 : Array (Nat × Nat) := #[
  (0x126c694, 0x1505356160),
  (0xd1846a, 0x150a8ac561),
  (0x2f835c0, 0x150d57ac3b),
  (0x1ab8d59, 0x154157ac3b),
  (0x2f3b59c, 0x155d57ac3b),
  (0x33f6738b3a, 0x1562ace8e1),
  (0x3dfd9f2bbe, 0x156aace8e1),
  (0x3df59f2b5c, 0x1574ace8e1),
  (0x233af1b, 0x2aed9e083cace8e1),
  (0x157e, 0x2b366ac2c11347b6),
  (0x6f85f7ecfd, 0x15bcace8e1),
  (0x26bef37, 0x2b9d9e57caace8e1),
  (0x3ded9f2b5a, 0x15e4ace8e1),
  (0x5e75ef6cf9, 0x15e6ace8e1),
  (0x3c751a293c, 0x15eacf041e),
  (0x166c6b4, 0x15fb356160),
  (0x3efd9fab3e, 0x161aace8e1),
  (0x126c294, 0x163d356160),
  (0x13cc4a2294, 0x1660f123ff),
  (0x6f86f7eb59, 0x166957ac3b),
  (0xda2694, 0x2d05e247fecf041e),
  (0x714, 0x2d326ac2c11347b6),
  (0x15e8af3, 0x16a0f123ff),
  (0x1e3ab5c, 0x2d4d9e083cace8e1),
  (0x23cc522254, 0x16aef123ff),
  (0x66fdf3acfb, 0x16b0ace8e1),
  (0xbcc8e8248, 0x16c8f123ff),
  (0x34077c0bbe, 0x16d0ace8e1),
  (0x11bc49228c, 0x16dc8ac561),
  (0x2c65166936, 0x16e5356160),
  (0x15f2ad8, 0x172cace8e1),
  (0x22baf17, 0x2e619e083cace8e1)
]
private def learned5 : Array (Nat × Nat) := #[
  (0x166c8b4, 0x173d356160),
  (0x2bc135e, 0x17571347b6),
  (0x2bcc96224d, 0x176af123ff),
  (0xd14, 0x8f5e247fecf041e),
  (0x157a, 0x179d1347b6),
  (0x1580, 0x179f1347b6),
  (0x914, 0x17a51347b6),
  (0x1159, 0x17a91347b6),
  (0x1139, 0x17b91347b6),
  (0x514, 0x18051347b6),
  (0x113f, 0x6d33c1079e247feace8e1),
  (0xad2, 0x9fd9e083cace8e1),
  (0xaf2, 0xc659e083cace8e1),
  (0xad4, 0x18e3c48ffd9e083cace8e1),
  (0x4af, 0x17beace8e1),
  (0xaf, 0x17c2ace8e1),
  (0x113b, 0x17ecace8e1),
  (0x1141, 0x17f8ace8e1),
  (0x113d, 0x1810ace8e1),
  (0x2af, 0x1814ace8e1),
  (0xb14, 0x183caf0c79),
  (0xaf4, 0x18c6af0c79),
  (0x99ab04b42378ad9e326f3, 0x16b091acd8da80b046ebe7),
  (0x234016c24946b8a40092471, 0x1614518fb6028633),
  (0x25335a234016c2b635d3c60daf37b1259a3d1a88d7, 0x5ad00997f44d8c2e68e26f36950723c0ce1a6d23848e91e1341da1231bd8a258ecf123ff),
  (0x266ae0ad89682b446a3c622fb17a, 0x13069164af46a37b1241d3c49152a48cc2424761413c24f11e07b8912c73),
  (0x166e026236a3cc09046a, 0x26f3593819a3891048cb78f123ff),
  (0xf37df0234096d17a34709256b2471, 0x6330233880a3862ce300e68f031278c62ac6687b337940379a58b9bc0643cd99626f51bcd3665223848800a16151a405e2b20f546a0438ad01d41692cad5689cbde20bc5eb04de2cfe4f1497a1463ed9bca718de17cead470825921d2cd0975a684b668e25aabc638c4db1d59e57caace8e156963d1c4b18aaf5877156c74),
  (0x94cd688d0347a3522f6d5a05b0ad8d746f3138092c924f1b, 0x16b40268fd1364451238ce00917008f096048b3c32353214da95d46cec269bc2a33c5afbd59d1c3136c75),
  (0x94c8d46b446823522f6f7b8ce356816c2b635d0ad0de624b, 0x23046a37b23d8fc491984868e26f27851ea3c11f9e3191249074f34652809bb0d9e247fe912c73),
  (0x9a86ba2374ded232493, 0x5071b4961da6c216912c73),
  (0x3680ad04e06d705b124523424b, 0x11fa026b5a02449d89b2228920e9e912c73)
]
private def learned6 : Array (Nat × Nat) := #[
  (0x1311b677e24936845e85684d41382675e34b592371b5c16c8f2, 0xf0ad3a00b3692c39260a389201a2248c8c35e387af784bef3d4ff19e15948c37a923a7d92258e7578c71),
  (0x25301311b677e24935a1a3d1a84b48bd1bcc56c2b426a5e7673a99d78d3562f3ef19, 0x6173690c789b2d69a7140e0265fd24637b09a0ed049152a8d46c7347137923b0a11e191a6ba5eb5de2d202d263cda80b046cc835ab0b71b3b0984dd86c512c767891ffd5e31c59e083cace8e1),
  (0x1e6fbe015bb3e4de4f18, 0x3fa2d6316737866ef78273bcd6111bdaeb22f0fe535a43facd613cd62fed59d1c2cf2be5),
  (0x4d7b7c02b72371ad89688d48bd09bc094f18, 0x587e6f0b75f349d13782fb47c56d34ea431a6c2aeb562382476141b4b042f345aa8f03dc27849e4ef16aaaf18e313ac7f),
  (0x6f8056ef19, 0x1d6f7882eb5616e8bd609d5eb0ed9e083cace8e1),
  (0x59b809891a8d1, 0x2c68921a7116586a48cbe9),
  (0x59b80988da6d1, 0xe06246a9135961311b0f499e083cf123ff),
  (0x1ad056cd5c34780a1e3a8f3, 0x3b41342fea350260d1c4def123ff),
  (0x34dc04c6f3479cefc8da6d034691c1f3a048, 0x8764695fc34ea458da556e8bc35c3463be1be24d08d8ece468c8759a12e891acd8559900ad2c7a),
  (0x135ebceef8116802c248092cd6a48f, 0x6b2b368a79bc16e8d5852337961ef9ab3b67c5642ce99d51f15b426a2020243604ef16a919d86aace8e1abc6389ab30c455990113ac7f),
  (0x4d7af3bbe05ae22d4d1acfb, 0x2812cd8d64eac43f3782ddcde587be6a33559d1c3578c71),
  (0x13608bd3c637c2b5c45ab3f449246f, 0x58c59b227cde86946acda57bc3ee8bd13eb45897c5158d26d09a3567470d5eb0ed5a18f0d12c70),
  (0x59b80988dc048, 0x6499b39d9c8d44a46acc31),
  (0x26c1be145ab3f4d1b7bf, 0xb18b365029bd0d29d5865559d1c357ac3b),
  (0xb3701323cc8d4048, 0x321c8d44a46acc31),
  (0x26c024ddf0a2d096b7bf, 0x14159b2efcde86946acda557ac3b),
  (0x4a6d5815b2f04d6c26d78c82da73a46a2361a3d1a8690, 0xc2e6d218f35d4ef89b2d69a7140e0265fd24615f09a0ed11a8d8e8f023536a1fe11b2754a258ec4acc7b),
  (0x166ecf81259a340508b5, 0x2fb919d01468ca2424628b89a0100914b1a4acc7b),
  (0x4cb37df009b2f3a6b6, 0x18aaf1822a8cd0f61462c7f3794024f0c1a128490ad5ab10d640f446a317125135d5e31c4a258ec4acc7b),
  (0x46ba341e300b614809248e46f2, 0x57c011b210e2d11046e61b),
  (0x4cf37df066fd1ae8d0235bc611e64f2, 0xb9745e1ae2560e08d152da6f0ca02384881a5165048d1304760c31470c593c8c585641ea77a2b805a0ab22d2320568fe97bc0e75ac622c5ea845e3147a24e9af78a0a8d66b09e6b17f6b3425d69a12dbceb056778b5519ac3f9ae62c1c4b18a268f6d156c74567470c4eb1fd5a58f4cf2be5),
  (0x68e127e6fc56c8b6269235526e8c09ae3c6a37f79d, 0x5ae26930f4de0b75a6881135c9f0aef057e6fac62334adcd1873268d468a3419a5a6ce1cd16ad25ab500c5e308aaf18e2ad0c78),
  (0x9b37fbe015a1a588e095a78d5e722fb35e, 0xc4e6f602427b348bde13b449d892f7a42727851edef039e33587f1347b6),
  (0x262471a391a0f18cdfd6756b6472, 0x53e8cd4aec571831a314ca6d0af94685cd11b19bb37d202d16b273696263de2366bbd3e0d345ab9ae651c5e99b0e2d7891782d5bcd65146f0b45e3558ef183824ac5cbcd686211786b88be20449a6269a288211a57f046ebf234935c9a51650de19402463762345283e6b1999f06995bca0d9ac267a3518f9ab0f44ad4708def37502d055916449a8b48c81475f423c0ce091d23cd144a626834f0ac83d4568fe8b34bfe67b3d3893179499c20cf123ff8ab63a344b1c159d1c2ad2c7a),
  (0x125e6feb3b59f5ad92351aa479bcf34dc9a935f, 0x1c55a70fff39a7573bc4a666fa8173bd72abde65daef138a2f16ad5a58f5138c7d),
  (0x131238d1c8d078c66feb3ab5b, 0x502e6f9d5d7bccbb39a0ff45e43b34e1ffda743ec7783783bd15c5ef039e6b994a8ba9dc5df4c6d6f84989a4c3d35a2e169a46cde71fa5ef04e779ab438bd15ac5e1fc8ded7586f0be723b44c11bacd91a54d648aa5112348811c329116449b3bc5aa15907a92c90e9169191bde6ea15a3fa12d17256b561424a26b12434e093179499c20d5bca0dace0924d6133d6697fccf67a789c63ec4d1ed95a58f4ace8e189e63b9c4b18a2758fe4acc7b),
  (0x78c66fdef46f2, 0xb43bcd139c5e1fc8ded75913cc77),
  (0x49eb5815b13ce37e6d29af4de84da46e, 0xb5cd3615726930f1ad1995a68810b5c45f68d15d1b4b042bbd8dcad0c78),
  (0x11ad9f624fcdfad60de68d515b0ad049379d17993ce37f35e, 0x2b21a28821168e1c8b244f69b4928a2b1a4da4cdc46cca81355f01ac974d66c6b33782dd1ab0a41b403092acbc4d16ad28bc5a19341a78d28b28f123ff567470b44b1c22798ef578c71),
  (0x235acdcde68d515a09266be46f, 0x1ae1a28821178b568b207c69a6260a2b1a4da4cdcf123ff),
  (0x46b67dacdc49ef18cdfbc696b06f346a8ad849379d, 0x41068a2044590d4a2fa7c2bbc15f9beb188cd2b73460e888d995535cca936806146f0b449e12782f00d568b569255978b7bc399178b4378d563be6b1989a0d3c69459449a6269a49ae45641eaf123ffabc638ab431e22798eed12c70),
  (0x8d6b5a269092526f9c1469cd7d6be68d, 0xa7d19a95d8ae306577a7c1a302688bc35c45f10222d0715a2894d156c74)
]
private def learned7 : Array (Nat × Nat) := #[
  (0x8d6b3768b89273824f39af9b4d16b19d, 0x18346b2a582353879a72e50d795d6bde4534ef4c645714fa7bc90135e4d659e133d7786a62798ef1347b6),
  (0x11ad66f59d5ad1bcd1aa2b42690924d2d9c168c13cd1a735f, 0x2960d6583469cb94235463a77a70cd6821c958a6568c4aec66b2b516441068acac36857c91b32a96b9378d144a649a6269a49ae5e247ff156c74),
  (0x2624711ad9f6b37127bc6337f59d5ad3de91aa2b6, 0x22d27353d46b25ef59c3a14d7ae204d450608ac0723657c89b141008d5f08b22083685329c5af10d14ac81584774ac3f9a2d04d37bc84ed1895dbde073c66b0fe6b995c8d0b9a8bd0f193c0cf5a2c7184f6320cdf480c5e0b56f3595647091034a2ca091acd88dd7ce4d069e25927c8ac83d44944d6f18c455ab5a7bde9d41f358cc6f0ca7356618bc48ffe268f6cad0c78389631344b1c2af18e24acc7b),
  (0x2cdf37e24945aef846b446f, 0x45a4e6a7a9670fb935e9053593818a2b1a48d53aa4acc7b),
  (0x988d6b37cdfd675ef8d18124cd7916a4d2, 0x39334694423781de99a5149af16d2579cecd294ca6988a136857c811b2648d99601584771ac16fa561fcf7bc84f7bc0e768c4aec5e878e33587f1347b6),
  (0x33f737f59d45a8a566c1be1, 0xcc01421f24e28b4514fb8b38c529cd4f505611dc6b05be8ac561),
  (0x45ec09317c48c80a84e635a, 0x33611c1660e2c9022904b9),
  (0x11ac0d6cfd3682cdc49f9bfacec5ecd248b52698124da717c, 0x19b08e069e716bc40194399a516bc06954c358cb313845e89b0b8c04c146028512145464a2c002122c374b165a84ac3058a5015c524590334b1a15934f1c4b18959d1c2d12c70),
  (0x59ba2d452b361, 0x43e14548280a25a12681f28ac561),
  (0x988d606b67e9b4166e24fcdfd675ef917b68c09266bc8b5, 0x1932046cb42364d19b41c4e2f41cf7bc427def6594d7b2d45245904d0cb134852e344b1c2268f6c912c73),
  (0x1311ac0d6cfd3682cdc49f9bfacead69ef86f38bda34c49335e, 0x27aa7349d935e55759c35785611dc0544a9bde42702364cdef039c564d3c46c9a38bd0dd1342574da0ce09165ed68c09a22d1590d144108b2cb68cd61fb458e30d214b91347b66896383c48ffd2258e6ad0c78),
  (0x4c46b59be7051a62499af9a35a342b5, 0x29f4571832334ce0d1465a3684d191b326408c4a802ab8aaef59c22f0d722ad8e8d12c70),
  (0x4c46b59b893d6b59c146989266be68d, 0xc4d49a6561a49ae49a0d3c2b2cb868c09a22d15916b9378d12c70),
  (0x988d606b67e9b4166e24fcdfd6756b4f7c379a3562f79c12798bcd1a6249, 0x2e50d394b09de9c33595f025629944d4204d1895d0155c5466b2b404c5c62b2cae68a25309b0f0c9a05906d0af91490f59a50ac48d98d202843e4ae12324d03e45140f88b220834565ccd732dda2c719156c7468963822b1585e247fead0c78),
  (0x126892c096cfd59be6feb3af7c379c5ec8e28b5, 0x213ef7a7aaf781cf39ac528bd2d42ce117962c010358aa645844900d1f14914b1a9340f9249612cd78baa6b923295860b14a59e12caf9e268f6cace8e1),
  (0x2624711ac0d604b67e9b4166e24f78c66feb3ab5a7bd3df11ab79c, 0x19644a0b1c516b3f2680f1c5e839cdf49f97bc427def4f54e693b16708bc358aa601a44c81292589158828b2cbb7de43fad704a6bbd8dd35c91925a21d4d78ba89657ce46eb3612365d2342e685e14744f033d68b1c60bda2409ec6419be9018bc16a89289ac490d386f0ca789a3db2b3a3855a18f04acc7b),
  (0x988d6b37127c5e86b0158346ace44924d3, 0x64c91b268c08c4a86d025f0155ddb45819c564d3cd12c70),
  (0x4c68e235b3ed66e24fcdfad60de62b7bcec6fcd1b35e, 0xc9902312a11b19840555024b412969a2042d7117da351a28d066968b0f193432f4da524ad3670e45a2b2091acd88dd7ce4b25df59b1acc5e839e6f05bb5dec6e125135a34afe22f16877bc91b1ab0a4055af295a18f0ace8e189a3db55e31c62798ee4acc7b),
  (0x8d6b379af89251815e1, 0x35c9a4b1345656709349f0),
  (0x9891c68e46866fde34b583798adef3a68d, 0x4a8046c990155c511b268c564d3c6d025f26856934599a51a080ed1856e8cd58c66f82bebbd97e8be20412359b11baf9d16838a4b29195ae4de4d732f84944d6468a5059a5ff33d9e9c498bca4ce1068bc5a1c6f0b477bc398f1aac77cd63333e0d31a258e0ad0c78abc638c4f31dd59d1c24acc7b),
  (0x46b59b893f37ef1abcea2d449335f, 0x1846d03a268b56934615b89a059119ab181490f59a50ac737c15e46cc6901421f257091abbc35228a07c8bc5a1a5597892681f2ad0c7868963855e31c5158ac313cc77),
  (0x11af37f79d124b465a366d3, 0x1e72570ac52f022e6940c24ab2f11a59eec6ac291578c71),
  (0x26235b3ed66e24fcdfd675e34b587be0adef3a4f3079a2d516e249, 0xab9ad1995a6cb5c26a0e52693701ac974c56469c29418e34a15880aaa052b958ad344085ae22fb468ae8da1984d1895d68b6589340b20da58202920b223663480a10f851489e93625859b1accde0b7633587f5dec6e9ae6609a491452acbc43561480ab5e546f0b477bc398f1aac77cd63324d03e5e247fead0c7868963822b158559d1c3578c71),
  (0x9891c68e4683c6337f59d, 0x1accde0b7566cbbf35c9192595f391bacd848d9868b42904591041a2b3001e02604f093c1ab0a445e2d0ef359782b4caf4695fc1bc329def4ea0f78c595ab5a7bc631156b194c24a26b23452801a1ae0090bf6cfa0b13670d72cd2ff99ecf4e24c5e52670833e6b1999f0698ace8e17891ffd5e31c62798ee4acc7b),
  (0xb37cdfcd6c8f22559af5ef973a8b5, 0x1c29a200cd6a06453100877a2b89de2d526696037bc01e02843e45c3f88a2911a2758fe8ac561),
  (0x126b3e737f35b23791c48f28d537c45f44ab35e, 0xbf39a1f7def2d534e23c67790326d2c4c9ad4abb4d091d17133248a06345966292e2b6d735874f7aa76bde073ace10696697fc6f2bd379a5fdc4eb1fe268f6cace8e1),
  (0x93491c24b67c893f37f59c23791e51aa0718ae670491af7d, 0xff13512e9ab4ffa2b858445e32e80aaa38ef45715bcb075ef3660acac577bc0bf39a1f769c478a3506a0da5898d56bff69a123a2e26649715b6d5807b5cd61d5ef2045670834b34bfe3795e9bcd2fee6b184eace8e1),
  (0x2cde6b66f88bec56a33cf7c, 0x89cef32a56700b6f7c8c37bca76),
  (0x1312399f224f78c66feb38248, 0x200cd68c38a6803877a2b8ade5838a6184f7bc01e02843ecef338a6726f5170fe228a446ace01ca2ca94491598eb9ac3abde408bdeb3226b998d19cbe378c31ec6695a337c1282524378ad63645630140dc45b17a2b537b5d63c525e91a54e26f0be723b44c11c0dd88dd66c46ca9112434e12caccd6697fc24a26b3795e9bcd2fee6b184e8ac5613896312b3a3862ad8e84acc7b),
  (0x33e737f35b124bdf51aa46f, 0xfbce6ac55a700a82b266e36962634d091d1709e828ac6959c20d2cd2ff9735874ace8e1),
  (0x33e48d624fcdfcd6c492f7d46a9bcc09228d, 0x2c3127060d39a1f749a626b4e0338d24d722b85841591f1934b11c0544a88bc35c69a1239a288211709e88b244659a5ff2e6b0e9e247feace8e1),
  (0x9ac51868d, 0x1f026a010)
]
private def learned8 : Array (Nat × Nat) := #[
  (0x48e3473c60dea8d4, 0x186c8dd4e26f0bf8),
  (0x999f246b1359341e319bf9ad89251aaf7d, 0x620009ad704d938204e59e1274d789ca6449e1820734bde3690a691c8891a6988e4d240e34c53e8a62011a703ee99a5809cd121a2e1fc411400e8b220834566600a10f85159966f061b237476011b2648d9994b9ac3a1262f2ace10696697fc4f2c1279a5fdbc48ffd158ac2ace8e1),
  (0x78c11baf7e6d4, 0x18222f5422d16af92786081b404815a18f0d12c70),
  (0x78c567af7e4f2, 0x5b158c058bd508bc5054559d1c3156c74),
  (0x8dd59e68bdefcd3517d, 0xaf936844d34598222b005aad0c78),
  (0x46b59b893de319bf9adc5ec492f7c01591b916ab9d, 0x1d73468aea738bba6d07e1cef318b45878ef7d58117acd135c43409a9165a7081c4d2c4769a0a69b4b33cd64822698a7d14c40246f0b46f7884e99a580def007ace1069e34d4d59c03945c3f8b4512989a0590292aaa49a07cd5eb0ee2ad8e8d12c70),
  (0x127cd6e2f602b23722ecdab1bf68ce78673c69a, 0xc2629840e4ce42cb4e0eb97396f2d1a2ba2696239b4026da6829aad0c78),
  (0x235893de3135b59dc5ec05646e45ad6791766962695efe37f17c, 0x574d1ab793680612e721652ac33c99c74c34c669ce717773bcc62d161e3bdf5601b4b33d5a18f157ac3b),
  (0x235acdc49ef189adc5ec492f1c01591b916b7bf, 0x3f34ce4de9a633466b81cf17acd48de168ef7910d67083559c039acf0f422e1fc4d28f7095831d68a2531340b205255549340f989a3db55eb0ee2ad8e8d12c70),
  (0x8d6b37124a2d52766962696f84da669b, 0x13ed2b5548d1a726ade00ec6f0c6a6b50c139e6e44cd53ea678b9a268f6d138c7d),
  (0x23589ad66e24f78c66fe6b717b124bdf0de628c, 0x7b214c1ef1ae1505334a20d1a7268de4dc91ab06a2b11346b241134c66b1b42be49e067ad16167def21393da5e62f47dd7bccd55cd66934512989a05906947b814955524e28b52b063b59e1e849a07ca2c8820d1599846cc6901421f2ce1069e34d4cad0c788ab63a344b1c1e247fe8ac561),
  (0x93f37e4d58beef86738d19, 0xce15c297b4e07617342cead0c78),
  (0x1311ad66e24fcdfcd6c49268ddf0b4611a646e, 0x52f15c4cc2e68664d30a20d1a7268de4dcc5611ecda15f359e3ad49a626b451298d24d724d069e1591f180a895008d9328b8a2f4cd190a2f88122ad8e8d12c70),
  (0x4c48e235acdc49ef18cdfcd6c492f7c3469354dab7be, 0x1cf3468666379372b9a52f8ac23dd67ae10570ba2d1465a1593371b4268c8d99b28d0b9a68b66c4e6817f7bc84f17a3ee59c20d22e28be2ad8e8d12c70),
  (0x8d6b379ad89251815a1, 0x6269a49ae526875a2b2b84),
  (0x91c8babdf934ab3cd18, 0x5b15847b8bd0f1a342e69a2894d156c74),
  (0x131238d1c8d078c66fcd1a2b4, 0x3ae69c0674e70d885702339de6315ce5bcdefab01a351a317a6084683c0345b3700544a959cbcc49c183011b26526989a46c66e34935c9341a7a2f05ab79ac5145e1ae46f0b477bc88759ecdb45f1025ef3368da58984d2c4769a123a2e28bd6697fcf1a6a67bd667234b334de57a6f34bfb12366489317966b184f59acc426708309a241c8d14a0cf67a7abd61dab431e1a258e0ace8e1),
  (0x1a39e30b3b8bda2eaf7f1bf15ad679a74d19, 0x6dfcef318ce70ebaf7d580d1a8d18bd3042341e02af5876ad0c78),
  (0x9891c68e4683c6337e68d, 0xb62b08f717a7134685cd345b379a28cb4d380543684d191b326408c4a959ca700151f18acb3763785a3bde443acf66ddef3368da58984d2c4769a123a2f881117145eb3841a59a5ff45e0b56f358a2f1a6a67bd667234b334de57a6f34bfb12366489317966b184f59acc426708309a241c8d14a0cf67a78ab63a344b1c2af5876ace8e1),
  (0x8d6b37127bc626b717b124bc72f7e8b5, 0xcd523663480a10f851488c8ac561),
  (0x8d6b37127bc626b717b124bc70d197bf, 0x14e159c02d1591e3c5630162f456a46e61b78a4bd1bc08211659c06f2bd379a5fdab3a3862ad8e8f123ff),
  (0x4c48e3472341e319bf, 0x4464591040a2b35cde17586f6a76bde6709a2b37de34d4cf7acce469666891b324de57a71782d579a5fdde6b1466b184f59acc423452809a241d6697fccf67a71262f29338419e247feace8e1),
  (0x8d6b37127bc6337c2499adef849e68b5, 0x19426f19ec534736bbcaf669d582345abe4da1134d144a62696239340b21a6829b17c3533696080a4aaa8d314fb7de49923663480a10fa2b0a813bc5524cd43022e844b37c53028a446acd1ad24d03e66b4b60b3a09259c20d4e6843d5a18f1156c7468963855f3159158ac3138c7d),
  (0x1a388d6b37127bc6273a2499adef851748c026ad6722b602d, 0xd842babc05de57b34eac122f86a77de4999de524e6fa5b1a2ca5893a98649c18323411ed26989ad144a634935c9341a785647c735a5b056863c55f315a2ad8e8d12c70),
  (0x4c48e3472341e302499adef84d1b59c, 0x5cd23411eda2d608d1465a8be1a9b4e9d68da13477de49923664ccef275337d01e0462541591a700ab3901e0b6af14c058ac2a0093179499c20cb3a09259c20d2cd2ff99ecf4f39a10fcde67122f88109a588e6d2c4c69a123a2e28bc8d14a08d2ccd3795e9bcd2fee2ad8e8d12c70abe62b3c48ffd59d1c3138c7d),
  (0x8d6b3778c09266b759d, 0xba934510422e8680de0c36934c4d2371e39a49ae45653a08b235a3795e9bcd2fede247feace8e1),
  (0x9891c68e4683c6049335b, 0x4108b2ce33784bd13c0545e2980a68ace58ac2a06f7926ab359cc468a5059a5ff33d9e9c498bca4ce106cde6713c48ffe2ad8e8ace8e1),
  (0x12399f339d9ad2cecdf117b38c45fe2b846f146ad777c22b5, 0x629aef06bdef86ac8ba8e7bef009b4d23651a54d75be87d7bc2d011c2be26b403b79c55002311356f2a427793a802a26015a07aacd2ff9674124712c6289a3db44eb1fc559900ace8e1),
  (0x91c68e67ca3ce73a2499ad2cec8e26f88bd9c622ff15c2378a3d6bbbe1, 0x58546a15902d1295ab4dc35bc01d9ad21f80a18cde697a6046af83791e391c244051d7d02b2ce856a3842cd2ff85158d31347b66795f2ab3a384e258c4ad2c7a),
  (0x91c68e4683c6337d7be124cd68d188b4, 0x1e39bcaf4c564492f3443f9ad61156f2c1ef3466fbdece95ad62a3dea9d8518fb646c1c08ad63645f1bece2d1111787f237b5d611b986de292f4b3811c3781041b386b96697fccf67a747819c123a47a73421ecf2be5567470c55b1d1e247ff138c7d),
  (0x1311ade30249df0cd7411802b23734dce6e9bf, 0x1880026b5c1364e0813967849d35e4f0c101395911b491e053465069a6452796093cd10fd59d1c2cf2be5),
  (0x78c4ef9ef44f2, 0x2a9bce2a813d8cf62f127913ac7f)
]
private def learned9 : Array (Nat × Nat) := #[
  (0x2b3f3be34b11b89a4b5a7bd270278117b, 0x14c8d18a658ce153a561e60da15f39de8a068b1c65e715422758fead0c78),
  (0x999f246b127bc6049359f45aef85efad37, 0x71ed183a28ce47c9b403092ad2c79de0ad68b5695e728ce2f19db3be4ac4df0c91a691e0da58204f0cec7bc62cbc631156b16b2bbc67b4de6759cd2f788e44484d2a7e9de2a92ceb108d28dde95a59dadf2dc22e844811444a46cc692681640a4a6d405087c28a20549a07ccd68076b78b7ab5ac5445a126acd2ff95a18f1578c7168963844d1ed959d1c28ac561),
  (0x1a5917a46ebcfb46633e9be, 0xe88da0184d1838f4ab4b1aef19ed5a18f1578c71),
  (0x235acdc49ef18124ef856bb3be34b4d76b808bd01591b89a44d578d13cd6b117a, 0x27dcda07446b4a6c68c0e791ab069a747366b210314d1941a699153799df19c8f9cef056b45ab4af39467578c71),
  (0x2cdc492b5d9aed7009a44f3cf0ad68da669c, 0x10e68c5321ad29b233915646ac1a8ad5651ac840da2894d156c74),
  (0x8d6b37124d67d16ab3d5aecefa6ba4d27bd13ce2f6b5a, 0x676cef92b137c32469acf136857cb458e30d28dde95a59d45a126d6f96e08d98d228a205cef4505e715415a18f113ac7f),
  (0x999f246b127bc6337c2499ad22d77c2f7d, 0x32fad633cb3bd14179c5508bc6782d581b89e19d979a1ee78c60d934b11def11b2d34cee2681640a4a6d48d98d202843e45d08956f96e051440b35a01d34a377d6f16f52b4b3b3bc5525ad62a2ceb10ab382489340f945a126acd2ffa2758ff578c7168963822b1586268f6cace8e1),
  (0x16b2b36, 0x3356160),
  (0x456f3c359f, 0x1513ec7e),
  (0x2b7d35c, 0x3b1347b6),
  (0xeb4759, 0x41578c71),
  (0x11648b1, 0x76af0c79),
  (0x33f6338b1a, 0x7cace8e1),
  (0x5e766f6d39, 0x84ad2c7a),
  (0x2cd99fb35c, 0xb2ace8e1),
  (0x1e32d18, 0xbacf041e),
  (0xd1e68c, 0xd26acc31),
  (0x22def3ab59, 0xdd578c71),
  (0x5efd6b22b7, 0xeb57ac3b),
  (0xab8559, 0x11557ac3b),
  (0x1b4c4de254, 0x13cd12c70),
  (0x23cc8d6691, 0x14cf123ff),
  (0x93c9a6274, 0x152d12c70),
  (0x57033c379f, 0x15b578c71),
  (0x5e773835e0, 0x15f578c71),
  (0x1ab2d38, 0x161356160),
  (0x12d091e8d3, 0x16ad12c70),
  (0x1a356b28b7, 0x16f578c71),
  (0x23cc4d6691, 0x172f123ff),
  (0x2e726bad37, 0x17cad2c7a),
  (0x26f6f39, 0x32159d1c2cf2be5),
  (0x22c89184d1, 0x1a4cf041e)
]
private def learned10 : Array (Nat × Nat) := #[
  (0x9684b3, 0x1b0512c76),
  (0x5eff7c2159, 0x1b957ac3b),
  (0xde46d3, 0x1cccf041e),
  (0x5efe2fb35e, 0x1cf1347b6),
  (0x51e28c, 0x1d28ac561),
  (0x6f82f435be, 0x1d5578c71),
  (0x1b505e626e, 0x1d8f123ff),
  (0x6f866c11bf, 0x1df1347b6),
  (0xd6246d, 0x3dde247feaf0c79),
  (0x930d1e26b, 0x2104acc7b),
  (0x337d39c, 0x21f138c7d),
  (0xda86d3, 0x240d12c70),
  (0x2b3d35a, 0x2491347b6),
  (0x2b8135c, 0x24d1347b6),
  (0x5e856b2be0, 0x25f578c71),
  (0x9ac568693, 0x27c912c73),
  (0x123ca6c8d9, 0x281356160),
  (0x13504e624e, 0x288712c62),
  (0x66fef3a359, 0x291578c71),
  (0x1e6c8f4, 0x295356160),
  (0x1e2c4f2, 0x2a3156c74),
  (0x1e2c8f2, 0x2b7156c74),
  (0x5a2274, 0x575e247fecf041e),
  (0x45f5738d19, 0x2cead0c78),
  (0x1e32b58, 0x5b959d1c2cf041e),
  (0x4e7d77cd3b, 0x2eead2c7a),
  (0x33c139e, 0x2f9138c7d),
  (0x6f8637ed1d, 0x2fead0c78),
  (0x5efe2fb39e, 0x301138c7d),
  (0x1a3c09246b, 0x3020acc7c),
  (0x1632b16, 0x305156c74),
  (0x5eff7c2759, 0x32b57ac3b)
]
private def learned11 : Array (Nat × Nat) := #[
  (0x1ad0d1e8d3, 0x336d12c70),
  (0x5efd33c959, 0x33d57ac3b),
  (0x4f022ff7e1, 0x36113ac7f),
  (0x4df5738d39, 0x394ad2c7a),
  (0x66fef3bbe1, 0x399578c71),
  (0x11d091e8d3, 0x3a4d12c70),
  (0x92d1e6491, 0x3a6f123ff),
  (0x2f7d37c, 0x3bd136c75),
  (0x9acd26029, 0x3f2912c73),
  (0x9b091e24b, 0x4046acc31),
  (0x1a311686f3, 0x410f123ff),
  (0x11a228f, 0x829e247fecf041e),
  (0x1acd26034, 0x418912c73),
  (0x3c5c56c2d1, 0x42acf041e),
  (0x66fef3a759, 0x43f578c71),
  (0x9c9e6251, 0x444f123ff),
  (0x11bc058049, 0x44c2acc80),
  (0x12d9e2e4d1, 0x44ecf041e),
  (0x9a2494, 0x8a5e247fecf041e),
  (0x5e7456eb59, 0x471578c71),
  (0x45ee6bd79f, 0x47d1347b6),
  (0x33ee2b4b16, 0x482ace8e1),
  (0x8d8048, 0x4a46acc31),
  (0x1e6ed36, 0x4b6cf2be5),
  (0x1a6eb36, 0x4baad2c7a),
  (0x1b44d188b2, 0x4cacf041e),
  (0xa40a8273, 0x4cc712c62),
  (0x498026, 0x4d64acc7b),
  (0x1ad11e6691, 0x4def123ff),
  (0x34de6bf5e1, 0x4e2ad2c7a),
  (0x45f5a32b5c, 0x4faad0c78),
  (0x66feb3b15b, 0x50513cc77)
]
private def learned12 : Array (Nat × Nat) := #[
  (0x4de26c, 0x5066acc31),
  (0x1a3c05226b, 0x50e0acc7c),
  (0x237ef1d, 0xa8559d1c2cf041e),
  (0x678678119f, 0x54f13ac7f),
  (0x1a36cfa, 0x554cf041e),
  (0xda226f, 0xab1e247fecf041e),
  (0x345d67915d, 0x586ad0c78),
  (0x93c9a6294, 0x590d12c70),
  (0x26b515b, 0x59d138c7d),
  (0x15b048c, 0x5b08ac561),
  (0x56fda6f35d, 0x5c2ad2c7a),
  (0x9c8de249, 0x5ee0acc7c),
  (0x1e76b3a, 0x600af2c82),
  (0x1b4c05226f, 0x608d12c70),
  (0x26bd15f, 0x61113cc77),
  (0x5e762f6d19, 0x61aad0c78),
  (0x5efd6b2b9e, 0x62b57ac3b),
  (0x6f8637f3a0, 0x635138c7d),
  (0x2ce9eb6cf7, 0x636ace8e1),
  (0x1a32b36, 0x17aaad0c78),
  (0x22f515b, 0x649156c74),
  (0x5e74d6eb59, 0x65b578c71),
  (0x5eff7c2559, 0x68357ac3b),
  (0x5efcf3c759, 0x68d57ac3b),
  (0x3cc56802c, 0x69cf123ff),
  (0x1248e6034, 0x69e712c62),
  (0x33ed67137a, 0x6b2ace8e1),
  (0x9285a2492, 0x6cecf041e),
  (0x91824a, 0x6d88ac561),
  (0x5efcd6eb59, 0x6db57ac3b),
  (0x12d05e624c, 0x6dcf123ff),
  (0x2d6a2f6d19, 0x718ad0c78)
]
private def learned13 : Array (Nat × Nat) := #[
  (0x467d77cd1b, 0x71ead0c78),
  (0x26faf39, 0xe5d59d1c2cf2be5),
  (0x1e2eb36, 0xe6559d1c2cf041e),
  (0x9a224f, 0xe69e247fecf041e),
  (0x1e3ab3c, 0xe7d59d1c2cf041e),
  (0x9a2474, 0xe95e247fecf041e),
  (0xa3d1a6254, 0x782d12c70),
  (0xa504de6d3, 0x786d12c70),
  (0x15b868c, 0x7888ac561),
  (0x11d11e6491, 0x78af123ff),
  (0x12c926034, 0x792912c73),
  (0x26f917d, 0x79f13ac7f),
  (0xda246f, 0xf49e247fecf041e),
  (0xa3c05604c, 0x7a84acc7b),
  (0x6f86b7f15d, 0x7ad13ec7e),
  (0x91804a, 0x7ba8ac561),
  (0x1b4c56826f, 0x7eed12c70),
  (0x45eef3f9e1, 0x7f113ec7e),
  (0x1a2c8d2, 0x7fd156c74),
  (0x346d67919d, 0x824ad0c78),
  (0x33fd6793be, 0x840ace8e1),
  (0x5efc4ae559, 0x84d57ac3b),
  (0x116248d, 0x17b4af0c79),
  (0x1e32f16, 0x879156c74),
  (0x51802a, 0x87c8ac561),
  (0x26baf37, 0x10fd59d1c2cf2be5),
  (0x9644b1, 0x882af0c79),
  (0x134c06804f, 0x884d12c70),
  (0x5efeb41be1, 0x88757ac3b),
  (0x4d6966ccfb, 0x8a4ace8e1),
  (0x46fd6bcd1d, 0x8bead0c78),
  (0x26c2f37, 0x119559d1c2cf2be5)
]
private def learned14 : Array (Nat × Nat) := #[
  (0x1eb2f16, 0x8d9156c74),
  (0x45ee7c17a1, 0x8df13cc77),
  (0x9bc05204c, 0x8e64acc7b),
  (0x45f67c17c1, 0x8eb13cc77),
  (0x33ed678f9d, 0x8f8ace8e1),
  (0x678673ed3b, 0x8faad2c7a),
  (0x46773833e0, 0x90113cc77),
  (0x5672fc39c0, 0x93357cc56),
  (0x33ff37cb9c, 0x938ace8e1),
  (0x5e74ab253c, 0x93d578c71),
  (0x1a2c4d2, 0x94d156c74),
  (0x1a6ed16, 0x954d12c70),
  (0x162c6b2, 0x95b156c74),
  (0x16b8b59, 0x96957ac3b),
  (0x22bef17, 0x17c4ace8e1),
  (0x233ef1b, 0x17c6ace8e1),
  (0x1e2c2f2, 0x9ab156c74),
  (0x46766c19c1, 0x9ad1347b6),
  (0x5efe2fbbe1, 0x9b113ec7e),
  (0x15b824c, 0x9ec4acc7b),
  (0x91e48c, 0xa2e4acc7b),
  (0x4efd73cd3d, 0xa56ad2c7a),
  (0x22f6f19, 0x17deace8e1),
  (0x1a2c2d2, 0xa69156c74),
  (0x66ff7c319d, 0xa7b13ec7e),
  (0x122c492, 0xa8b156c74),
  (0x26f517b, 0xa8d136c75),
  (0x4efa2f779f, 0xaa113ac7f),
  (0x1e36b3a, 0x17e6ace8e1),
  (0x5eff7c2959, 0xab957ac3b),
  (0x12508de6d3, 0xaced12c70),
  (0x66fda3719d, 0xadcad0c78)
]
private def learned15 : Array (Nat × Nat) := #[
  (0x4d8028, 0xaec6acc31),
  (0x11b8da8493, 0xb0e912c73),
  (0x2f3937a, 0xb17136c75),
  (0x33f66f8b38, 0xb18ace8e1),
  (0x162c8b2, 0xb2d156c74),
  (0x2ef96b379f, 0xb49578c71),
  (0x1a311686d3, 0xb4cd12c70),
  (0x33f62f8b18, 0xb50ace8e1),
  (0x37c13be, 0xb5513ac7f),
  (0x34de6c2bc0, 0xb58ad2c7a),
  (0x1e2c0f2, 0xb6b156c74),
  (0x345eb7f15d, 0xbaaad0c78),
  (0x33e5ef6b3a, 0xbb2ace8e1),
  (0x26b6f37, 0x17f6ace8e1),
  (0x66fef3a959, 0xbc5578c71),
  (0x12d052624c, 0xbea912c73),
  (0x116208d, 0x17faaf0c79),
  (0x5e75178959, 0xbf5578c71),
  (0x5efe2fad19, 0xc10ad0c78),
  (0x56fe73d15d, 0xc1f138c7d),
  (0x19f2b36, 0x17fcace8e1),
  (0x34de6c2be0, 0xc28ad2c7a),
  (0x1b504a626e, 0xc2e512c76),
  (0x2f3d37a, 0xc3b136c75),
  (0x1a3c09806b, 0xc3e4acc7b),
  (0x15b046c, 0xc486acc31),
  (0x567af839e0, 0xc6357ac3b),
  (0x1e32b36, 0x1806af0c79),
  (0x1ab4d59, 0xc8d578c71),
  (0x1e3ab9c, 0x1808ace8e1),
  (0x5efd17c959, 0xcad57ac3b),
  (0x22b6f17, 0x180aace8e1)
]
private def learned16 : Array (Nat × Nat) := #[
  (0x1a2c6d2, 0xcb5156c74),
  (0x15b846c, 0xcc86acc31),
  (0x4d6eb3ed37, 0xcecad2c7a),
  (0x15b424c, 0xd144acc7b),
  (0x93c5684d3, 0xd3cd12c70),
  (0x345e2c2b40, 0xd3ead0c78),
  (0x123c4968d3, 0xd50d12c70),
  (0x1b4c0de034, 0xd6ed12c70),
  (0xa3c05606c, 0xd766acc31),
  (0xd28693, 0xd7c912c73),
  (0x123c05804b, 0xd802acc80),
  (0x5e7406e359, 0xd93578c71),
  (0x5eff7c2359, 0xda557ac3b),
  (0x5efd16eb59, 0xdad57ac3b),
  (0x2b5ef3ad59, 0xe05578c71),
  (0x166ead6, 0xe10ad2c7a),
  (0x2fc35e0, 0xe2957ec72),
  (0x66fda7739d, 0xe2aad2c7a),
  (0x45eda32b3a, 0xe3cad0c78),
  (0x122c692, 0xe69156c74),
  (0x33ed67cf9f, 0xe70ace8e1),
  (0x22faf19, 0x1826ace8e1),
  (0x5e02c, 0xe8a2acc80),
  (0x92c568493, 0xe9e912c73),
  (0x338139c, 0xeaf138c7d),
  (0x11acd1a8b3, 0xeb0b12c81),
  (0x277ef3d, 0x182aace8e1),
  (0x1a3c49246b, 0xef82acc80),
  (0x9a84d3, 0xf0ed12c70),
  (0x11a88d3, 0xf1ad12c70),
  (0x8d8248, 0xf3c6acc31),
  (0x67866c119f, 0xf431347b6)
]
private def learned17 : Array (Nat × Nat) := #[
  (0x66fef3a559, 0xf61578c71),
  (0x19f2ad8, 0xf66ace8e1),
  (0x11ac968693, 0xf78912c73),
  (0x11688b3, 0xf86912c73),
  (0x5e7c0ae559, 0xf99578c71),
  (0x273919d, 0xf9b13ac7f),
  (0x456eb3f3be, 0xfa913ac7f),
  (0x2f3f59e, 0xfbb57cc56),
  (0x234c06808f, 0xfc4d12c70),
  (0x33e5ef779f, 0xfd2ace8e1),
  (0x1e7ab3c, 0x1012af2c82),
  (0x33e6f7ef7d, 0x1022ace8e1),
  (0x46fd67cd1d, 0x1030ad0c78),
  (0x1e3ebbe, 0x1846ace8e1),
  (0x1a2eb16, 0x105aad0c78),
  (0xe2c472, 0x1073156c74),
  (0x26b915d, 0x109513ac7f),
  (0x33ee2f4b18, 0x10e2ace8e1),
  (0x15b446c, 0x10f26acc31),
  (0x116268d, 0x1854af0c79),
  (0x33f5f7eb5e, 0x10feace8e1),
  (0x123c0d804b, 0x110e6acc31),
  (0x9248e6027, 0x1128712c62),
  (0x2b5ef7ed59, 0x113957ac3b),
  (0x5675a2f15b, 0x113cad0c78),
  (0x45f5a32b3c, 0x118aad0c78),
  (0x33ed6b8f9d, 0x119aace8e1),
  (0x5efe6fad39, 0x11bcad2c7a),
  (0x9248da6b3, 0x11cab12c81),
  (0x1d004e253, 0x11d4512c76),
  (0x93c04e06c, 0x11f06acc31),
  (0x924568473, 0x1220712c62)
]
private def learned18 : Array (Nat × Nat) := #[
  (0x92c91a8b3, 0x122ab12c81),
  (0x2f7f5be, 0x123f57ac3b),
  (0x1ad04d8253, 0x1242512c76),
  (0x4e77382d3b, 0x1264ad2c7a),
  (0x45fe7417e1, 0x1267138c7d),
  (0x5e7cf7c759, 0x128b578c71),
  (0x5efc96eb59, 0x12a957ac3b),
  (0x9c4a60b4, 0x12b6512c76),
  (0x5e7d37c959, 0x12c7578c71),
  (0x5efd6b20b7, 0x12cb57ac3b),
  (0x1e2c6f2, 0x12f5156c74),
  (0x9cc96824c, 0x1314712c62),
  (0x5e756b20b7, 0x131f578c71),
  (0x924da646f, 0x1346d12c70),
  (0x49e24c, 0x13504acc7b),
  (0x1a3c05806b, 0x138e2acc80),
  (0x2504a6027, 0x1396512c76),
  (0x15b024c, 0x13a44acc7b),
  (0x8de46c, 0x13aa4acc7b),
  (0x345d67515b, 0x13d0ad0c78),
  (0x12cc49a027, 0x13d6b12c81),
  (0x134c49e027, 0x13dcd12c70),
  (0x5e74d78759, 0x13f3578c71),
  (0x135052624e, 0x13fa912c73),
  (0x66fef3ab59, 0x1403578c71),
  (0x5e7e6f6d39, 0x1408ad2c7a),
  (0x9356b24b7, 0x1425578c71),
  (0xbc5a6054, 0x143cd12c70),
  (0x4d75a6f5c1, 0x1494ad2c7a),
  (0x22d0918473, 0x14a2712c62),
  (0x1e72f18, 0x14b3136c75),
  (0x11ac492693, 0x14b8912c73)
]
private def learned19 : Array (Nat × Nat) := #[
  (0x5e744ee759, 0x14bf578c71),
  (0x11b56b26b7, 0x14c3578c71),
  (0x12388e68d4, 0x14d6712c62),
  (0x123c496027, 0x14ea0acc7c),
  (0x345d67d15f, 0x14f0ad0c78),
  (0x5e756b24b7, 0x14f3578c71),
  (0x4d6eb42d37, 0x1506ad2c7a),
  (0x346d6b919d, 0x1516ad0c78),
  (0x6f8677ed3d, 0x15b8ad2c7a),
  (0x1ad08d8493, 0x15c4912c73),
  (0x1a72d18, 0x15c8d12c70),
  (0x4d6eb3ad37, 0x15e8ad2c7a),
  (0x346577d17f, 0x15ecad0c78),
  (0x92c926027, 0x1628912c73),
  (0x1e7eb3e, 0x1632af2c82),
  (0x66fef3b17b, 0x168713cc77),
  (0x277d1bf, 0x168b13cc77),
  (0x1ab0ad6, 0x169c0acc7c),
  (0x16b4b59, 0x169f578c71),
  (0x567738315b, 0x16a513ec7e),
  (0x46fd73cd1d, 0x16f2ad0c78),
  (0x162c4b2, 0x16ff156c74),
  (0x15b04d9, 0x17544acc7b),
  (0x96224d, 0x18deaf0c79),
  (0x1a3c8d68d3, 0x176ed12c70),
  (0x12d08de6d3, 0x177cd12c70),
  (0x66fef3a159, 0x1795578c71),
  (0x11ad66ef18124d67d16a4f3cf0bde89a535d, 0x28cef39a09178cf2adf2dc4ef206567506eb5a4e25ac32fa2d09366b83535deb95),
  (0x46b59bbc622fa249acfa2d77c24f3cf0bdeaf3a4d2, 0x352da2d5a4b5a5bd8bc61156f33da6b5c908b424d),
  (0x8beef84092337adfa464054473, 0xb171ad5b180d21cc520b30032d66),
  (0x8d606b67d9b4166e24f8be9a4916bbe1024de749a735c, 0xb1701a2d78d69e4cd29176716ba523872509c22f44d85c60260a30142890a2a324da04be8b012168b6a5a45881d62dbfc95aa605ad2dec5e308ab799ec8b424d14a02b8a4b5506696342b2dd1),
  (0x67c91ac0d6cfb368093de319be8be8926b3e8b5df093cc0939e1, 0xd850144da8a288166b5c96292d54268724de687b9ef18b2b5865f34871624d03e516849ab34dc1)
]
private def learned20 : Array (Nat × Nat) := #[
  (0x11ad66e24f78c66f84928b7df093cc8dd9e09aed70117b3be0159a589a4f7a, 0x8f069a64569a623a6f33bc9a59e0d16ad28bc6d446723e56ad9fd79c8a078c34b5e687b8da5820b5a4e2),
  (0x999f246b127bc6337c2499ad22d77c26f927991bb3c135d, 0xceb4de5ac9cd2b85a691b2b58c597bc726934355052536a6946ef0146c2cef15492b56fc08a22545d08956f96e051440ab3a837ace68ca4d03e516849ab34dc1),
  (0x2667c91ac0d6cfb368093de319be8be89266b48b5df09be49e646e, 0xad2268725c5e308af343dcf78c5968b6a5ad62c296b4b7b5bccf69ad727677b93008d932690e2cace68cd66b09d16849ab34dc1),
  (0x999f246b035b3ed9fa6d0127bc6337d7be124cd6916bbe1, 0x7baf35844f78c598bc64c2d62c296b4b7b5bccf69ad102cd7a4145158d246ce4f27819e93da5e4ded4ecf7acf38bd1f7566b09d16849ab34dc1),
  (0x999f246b127bc604928b79dfbdf6f3af9d01591b852935c, 0x5cf93e1315a7407e24ec5f3696081a72e509a4dc04f093c4ef5440a501be2f1844d34957adf68d56f33d92b4b3ab5ac54),
  (0x4ccf923581ad9f6cfd368093de319bebdf09266b48b5, 0xaf968b6ae1b42b2a2f07a315ab07bcf68956f0c3a6b5ca2d14d972686aa0a49058d34c8a46cc690146c2a6f117451574093a2b759d6213e6ac3ef3466ef7a4279de6daef7b94116849ab34dc1),
  (0x1a388d624f78c09251788be9aede777c02b4, 0x14b1a2dab88d05a28bc1e8c56ac1ef3da255bc18849a626b45365cd24d724d0dd1),
  (0x262471a391a0f181249a366bbbe0, 0xc188d0b9a68a6e6c5720cda2dab86d0e1a78a63645e0f448d993315ab07bcf6890118952b7849202a54e159729d77b2fe6b90333bcdb559a6e0893179499c20c8be20445e1ae5e687b9ef11b2d348e74696669bcaf4de69b0c8baba923452833d9e9e6b19cf9bcce2),
  (0x1311ad66e24f1249a366bad16, 0x95008d93202a54e23670d0acb744da1b9a4d0d97),
  (0x4c46b59b8924d1b35d68d45733c22b5, 0x3868da05d646cc998ce4558118952b7d0fa02a54e),
  (0x2624711ad66e24f1249a366baf7abcec676b7d17b, 0x405d6fa2ad26989b19ca6434935c9343744565cad9de8a0bce0ddc569689a312dc8d0b9a68b6ae22eaea517c408d14e55),
  (0x1a388d624f8be89251788c09ae9355e35be18bd5e7c1e62b4, 0x3610aeaf01779adad3a1cf8ce47ce77b412779492d18732adf405a4ea6191a10f0934c4d68b56900ab594d24d724d0dd1),
  (0x262471a391a0f188be8924d1b35d, 0x101d1a10f0d181cf68b12fb4e9d68da1c3519c8f923664ce77b41008c4a95be87d9de4ea00a9538565cb00f0130bce519c5e395eb7949dbdee548cd1ac5e687b9e31836f788d9369626134b11da691ce8d2ccd3795e9acea0dde69b0cb34dc167b3d3893179499c20d9bcce29ac673a2eaea517c408468a50),
  (0x1311acda0f18479e6fa2fa249346cd7056ed19, 0x192a46ebf23783f945e308808c4a8f9ab0fbcd19bcef36d40543cdbdea905ad6a5b4d0a908d4b675bccf6),
  (0x2667c91acda0f18479e6faf7c249346cd7056bbe0, 0xc952375f90118950de0fe402a1c98bc61134d255d675884f9ab0fbcd19bbde909e779b6a46a5b3),
  (0x67ce6fa2fa692acea2da6b8b5c, 0x184579a1ee8bc103bde316522c52cb58b0a),
  (0x263472341e308f3cdf45f449335a4604d716bbbe1, 0xc5f27833f0a4aac849cd231bcd1401421113d989e6bc79028c02f37b01234d2365ef03dd79ac2278d0f511bafc91a57f1178ba549a6269bc3280e2d1766926b92387060a3afa12b143069459415907aa350ac92b40620b44a515a5483569b848d14a0ad4ddc59a6e0b3d9e9eb3584f5bccf6),
  (0x9891c68e4683c62f7c249, 0x5cf93498789f098ad3a87615a72d093b1251a5848d16ad227849e13437462f1844d3495715972dbe6ac3ef3466ef7a4279de6daef7b9756b5cb935ae5945e1ae22f8811168ac868acea459729566b09e6b19ce690e2c67b3d391a29400d0d70cf834c67d0589b386b8498bca4ce10647819c123a47b3799c517a3ee),
  (0x126b3e5e319bebdf11c66b9be0, 0x5f39bc1fc896499d178c2259d6215e68cddef484f3bcdb5),
  (0x126b3ed66e24f78c66fa2fa471adfef8409b17a, 0x8e1282c7145849c9a15a46f876668b6a5be6b81c6b562eb5a0cf01a44c92d10e89657ce6f07f2),
  (0x33e449f9be5ce91cc8f28d5adfcd6b7c379c, 0x7fa2e8bb9a70ffe48ae2a26930f22c8934569520bbc40645a2dead6a52da691b2b58c597bc0f71de1ee9669b8339ad17),
  (0x49acf9025b3ec49ef18cdf2e76f7c47123991e51ab35c, 0x1214ad53022c224852967848a4962595f3812b980de0fe4b16dfe8bc6115e6b9877bdcbf3585b0ade67b2cd3706735a2f17a3ee),
  (0xb3723ccd744ab59ddf0ad6cef68b5, 0x32814d1d326f2d64051b0a534a32ace68c8a288166b06b48b424d),
  (0xcf946acd74df117f8ae6f8491ad37, 0x18a6f7c3565de1775f7804d1751cf5bee29),
  (0x24b67cad74df117f8ae6f8491a8bd, 0x277de356adf4c6bdf314d77d3b8bbc2ee),
  (0x24733e4df117fce0346d178bbe, 0x12dd19a8dd4685cd5f78d59a2dc72f7cc53),
  (0x247092d9f224fcdf11cc8f335d37c45ec0e317f8ae0956b3bbe1, 0x11bb19a96ebef1ab2342e69ef9768d167906ad3190ae9b09779ccc4d4b4a6ac3d8a2eb995a3063002aa8e2686e88aca74337d4988d41a89ac46cb55affda69cc848ae2a4597319de1eeaf358b4b58c597bc2d05e706eeb7949c8d2e2f5ad2712cd3704de57a6f34d86),
  (0x4c48e3472341e317be, 0x1975179530bde45368d514c6f0f2e7bdb1c4d0dd12457152342e6af3ca742b2249459187345b571ef18b4b3c492ade583de68cdcef45713bcdb5def733d6695004a486f15ac6c8ac6e645f1bec0dc45b1787f237b5d63c5385cde17ce6f2bd3259181acea0dde69b0d35ae6246971791da2608e06ec46eb3612372f092b520490d380485fb67c1a62cd37059ecf4e24c5e52670832e6b6573799c4cfcba4),
  (0x13123966e24f78c56fdef979d3cec6fc91a6f2, 0x131c8f06c2d1aa981231e3a2f19749a1ba26f2bd35ef2e62342e68564492f34d86adf627b45b5726b58457be4618bc3f91bdaeb08dcc3624869c),
  (0x9891c68e4683c637c048d, 0xb9f27c262934987849d8922b41e61590e480a895008d92a4f093c69d43b34d0e762f18448bc35c9ad72a091acd88dd7ce68ad374695fc1bc39a48d54968b258d12434e11a2940d9c35cb34dc11262f293384191e067048e91eade7075e6aa9cf34e251bc2d178d3533deb7e2f79cd0cf67a75ad70392c9339675b22f9ab0fcde67133e0d30495a913bcdb5),
  (0x1311ad9f6b37127bc62f7f79d9dfbe74d186f3, 0xb9f27c262b4e80fc49d8be69cb942693701b4b33c52482c4f093c4ef5440a501bc8d98d2028d8569a1cec5e308ab7da3495a59d12359b0a2ae8127456f35a30e45a12691baf9d165a6f5bce0e5ad70392c9339675b2224ad48),
  (0x4c48e3472341e31be0, 0xc66f2bd34591873cd361a6b58451787f223730d9bc39acd156d648ae6a7cd587cef36d48d14a0cf834c59a6e0b3d9e9c498bca4ce106ade7075e6aa9ef79cd19bcce2)
]
private def learned21 : Array (Nat × Nat) := #[
  (0x49acfd59bdeff7c24b5, 0xdb09bd0d2acd977e6bc5d4356dd9),
  (0x46b67e893de317bfdf0c5e84928b55ae3468929360, 0x279a579ced2f4ba86940c268d393345ab489a1aa82920b20146c28a2913cda074493692759b6d811b3262379a2937a1a50ab687255b6a8d2cf76356dd9),
  (0x235b3f566e24f78c5efe33bbe18bd12d049248c, 0x61345ab48da07444d0d542366349a51cec52596a28a9054af16d4d7b9b89240b8d18e345ad2dea2cb105168d475bce0e5ab630255b6a89e142317ad9f),
  (0x4c48e235acdc49f19d8be2d626b917a46a8924d1b361, 0x2540152ab811b264565ba246ce1a2685691b41c4da2ccd28d040768c3c0b4d0f21168ac88be204),
  (0x262471a391a0f18, 0xa9015a30f2d6b8d1a68f02d18732468334b45ab489a197a4d2b1159b6d84de86966bdce0d3670e45a2b21a2b4dd164b1a48ae6f12359b11baf9c965cda8d2c248bc0af9bc0ad49e142335aa4e1ab6ec855b4396ad8c117ad9fdef7364668d61e30d2cf78c5abcd553d6f383af79cd19bcce21256a40921a708d14a0cfa0b159a6e0b3d9e9c498bca4ce106),
  (0x1239e33be126a22d177e4f3, 0x17722e8f34915882d369124696124deb4d2f798c0b56d25),
  (0x235b4df7c37be124de7456c8b637c9352b7ed5c128a3545288bc, 0x99a68a20436951822f80c48d85ac95a54936a1c83dea5e49ec29c93634b9bc2d734d8f366f5a68694594),
  (0x11ada6fbe179c0926f3a8b645a2efc4a28bd, 0x67d34da8c26f15d046cc6927907a1b4933451435e68aba9),
  (0x11a046b69bef86f7c249bce8ad916c0b637c935126f5bf6ae09451788d5, 0x55900a1088525ce628c02f),
  (0x6f866fa2b434b24deb7ebbf024cde9272295, 0x22048e4bdc736667015361256a980574b042949b7),
  (0x131238d1c8d0df091c2f3b5bf, 0x3145f102256999cd14c687368812392450a4b9d8050b0a28c2ef49b12c13caba26f19f4d3665246973a8119810de14de956dbe45d73a093a6bc9e1ce4d5a6e15de2032d6b669e6dadd37ad34bde63002d3864dec856f78c5a34a2ca1349878498bca4ce106459126a2d33f9268a5a8d41a86ab6edab53771a698646926b915907a8ad35016ada4af16e7159a6e0b3d9e9c8d14a0246b36),
  (0x1312388d6f19df091c2f3ad5826a22d26babbf, 0xff0da8ae846cd3d34512a00a9b085749220466041461779bc29bd1a51ce956dbe45d73a093a6bc9e1ce4f36d6e9bd69a5ef31811699fc8d41a834a2ca0ad35016ada4a246b366ad511b4d30c89e5824f34d86),
  (0x9891c68e4686f848e179d, 0xba945d4739a2a5b51a57f06f069778e6fd2ef39e26b59ed5bce7745912693498791699fc2b4d406ab6ed91a2940498bca4ce10656a6ee2cd37059ecf4ef14d8469a6192d5b495e2dce2246b36),
  (0x9891c68e4686f848e0b9d, 0x5f22722e539a5ef09ba5388e49140260a301418f8a30bbc08cc0824e9af3785fc13c39c85242a08d22474593f88ae14bc1704748b800f5de03881a1ae0de5480f36d6e9bd69a5ef31811b0106d9a8dc56c0312b53771669b82cf67a72796093cd36e92698564924c32694654d6309eb34dd59bc3cabcd73cc5e368d6b1c7eb56d2569a6193c5b9c4498bca4ce106),
  (0x4c48e34723437c2470, 0x91227833f34db4c1e35b94b9ae7a2694654d6309eb34dd59bc3cabcd73c893179499c20d178da369a6192d638fe6f5a691bc816bde6302d5b4962f5bc4f16e71),
  (0x2472cdde33be15ce93509e79bf, 0x3f8a2cb9ca6b184e8b800f5de038d669ba96b1c7eb56d25),
  (0x123966ef19df0ae749a84f3, 0x36c9779ce579cdc4459126cde33e91699fd79a3cacde73e34da44a2f1b46b56d25),
  (0x47126a5e75ef579e, 0x23d34db3e8decb41378dc4),
  (0x262472341a6e719238935056cd38, 0x7db1231bb0a300bc8e118c8d291c),
  (0x1312391a0cf969bad677c271923893504a379d, 0x79a8ba1af4695388a283d0de52e44f2ae89bc67d34db9fd779b6579ce7e459126a2d33f8569a80f78c5a59a6e0bcdb5ba6f5a697bcc60),
  (0x91cf19df091c573b9bf, 0x14e26f2bd3469123bcd36ea6b184e8b800facd37534d30c96b1c7eb56d25),
  (0x262471a391a1be1, 0x135e24ee8027873e9349878569a8179a3cacde740ae6b729e34f9c6f0be723773d9c59e4637902d7bcc601262f2933841a2f1b4717ade269a61912c90e8969c4eb56d2578b738892b521669b82cf67a7),
  (0x4c48e34723408e28d4, 0x3221e697a624637637953891c38be2f1b464b4e275ab692bc5b9c4495a91bdee82),
  (0x4c48e347234337c471, 0x32ea2f21d8915c54d3abbf2381bb11e0d8448cfb628c02f469741af7b46ef3d4ff19e28d3785f38921a722f1b464b243a25a713892b522779b6a4d261e15a648893179499c20cd34c32459126a2d376af7882f17ade25ab692bc5b9c5669b82cf67a73cd3893c631563343d9bdee82),
  (0x262471a391a179d, 0x6df22eaea52ad4de68a96d34a2ca1bc10bc48d66c46ee8478c62ac6687b3379c4a468a5078a6c20ad3245169bb57bc417def74145eb7896ada4af16e71),
  (0x8d6f19bdf8924d2c6f3, 0x372d1786b8956a6f3454b6bc53611169bb4b56d25),
  (0x2341a6f7bf15b02d89a8937bce66fcdf2696128a2e917c8d5, 0x3207bc01213d85392b172e9365c3149559566b09e6f56220284229ac123b4d9e3051805f378daf),
  (0x3472341a6f7bf15b2e7c16c4d446b9252f399bf1249be4dea6f2024894573a68d, 0x54b09c8b94e6d55626e94e239245009828c050b0a28c2ef1492f213c988126d24f37ae0869b329234ba1c570b0802a25445e1ae22e196c0d0d7093452d79b685cde36bcd28b28468a50),
  (0xd1d7bf05b0ad11ae8b424a4def37e049128ae74d188d4, 0x1610570bc802a5ee14924511caaace6c09a02858545c27a0a30bbc5141e84f262049b493cdeb821a6cca4f36d0b),
  (0x5efd168f381248944da828c, 0xe0869b5184de98808d98d24f20f4),
  (0x131a391a0f19bdf8ad89a88d724a5e7337e470, 0x2816b3584ebde9a59ac123a2f3a1d1709e828ae8a0142110a300bd1a5d126d24cd3457442e6b72849d35e04660478d29493c26f8de1d0c6945943795201bda2e048d66c468a505ac71fbdeb7e1739aba0b4e1615907aa2c8935169bb4b56d2559a6e0b3d9e9d268a5ad34c32cdf2f345e368de6da17378daf),
  (0x131238d1c8d0, 0x18c9154139de69537932c22e1e32f39c4d37ae0869b73fa34ba0c8ddd16f36d0b38b5cde6f0cde6f1b5f79ae85249261a2c89351a83504d261e5ce6aea2d3769aadc082b4c91bde20bef7ba096ada4ad34c328bd6f145e368de2dce2ad4ddc1262f2acd370499c20ccf67a7)
]
private def learned22 : Array (Nat × Nat) := #[
  (0x9344968b5238ef822f99bf59b812def86f34599b415bb17b, 0x4e12c62959b78aef19cdec3583359b688373bd140b1600867d65dde735066bc5d535c9192356f5891afc8ab0c5a2549584ac3058a52cf1ef18b2b580b849d1d2124b096779b6a8b424dacd613cd62ccc9657cecf66ca),
  (0x26125a3448e3be0bdfc5f337eb37, 0x6b3acd977e6f05ba356d1fbcd16ac5e3a359f0892f9a3d956d6ba9b3b24e33587e68ade62342de11ab7ae6b92328b08921235f912caf9cde056af1a09a7bd3113c5b4956adbb4048d7c45a126922b248495a908b2c35),
  (0x1311c62f8b36, 0xd792365489b39b2848d7e4f7a62237870bbc5b7219edb82f14d6f),
  (0x984968d1238ef82f7f17c, 0x28e4b0a2858b28fac691895b1860356dd84ae040577b1b8d15bcc0347c524a06291e0d848d0b7935c919458449124b09448d7e44b2be78de1689bc0ad5e34134f16d253cd389366976ef3466eb56dda0246be66f3a3916849a9340f92456492cd3a3c495a908b2c35),
  (0x126a2d48e35bf78c4d7ef3ab37, 0x7f23785f3c5e308896523335a30e),
  (0x37c179d59e11ad5faf7b36c45ecd2a48c, 0x1749e21abef08767bdb1d79e9516bc361a2b95695adaacaf66e7),
  (0x26125a2d48e3be0adfbc626bf9be, 0x32e2c536c5678c748b0e0d2457491a4b13526930d15a5449ad4d4c5e1598dad796f7847457d42c1b3b5e52747484783612342de11b2a4492584a246bf259d2671bc385c96585ccf6dc178a6b7acd3a44f34e2579a337257722092b522779b6af34c58),
  (0x1322d48e35bf78c4d7f37f79d, 0x152246cd791235f91b391d19edb826f07f27bc2b32cd3a462f1c7824ad48),
  (0x12c04968d1cdfde708f26d078b457eb3e48d, 0x27a9de0ecb37d210af834d7cd224b3e20196b0ac48b4b78acd5b02d71376bbd0bcf5cc388ac17d2c536c567c80ab3c63a458706a2cb0d59e8cf4f56d8d),
  (0x5efe2fb9bf2359b41efa6d86bdc57deb959f56ca2ccd2ab3e, 0x6f0b3e1125f38032f9a982cef67ad66b5322b0540b14b8949e21acf7b642f7c48ad7a768),
  (0x19bf236b5edeb4ad99f035f4a74b16, 0x364f37d54719a8fcacd6a62c60b4a2b05406b0d99),
  (0x9344968d1238cefef7f17dcdfde708da46b23c9b419f0b36, 0x29bac620823356307784f52581eae6fa888668e3359ab608ac3492c53a5ca717189380559cd049b5e8916f7db213de7c859e74b1a4b135268ff00521119ac4c3a2c2248091af8ad6d5624574ad671159eb1abef5ac4478c6d4924b0959e8cf4b383db59d26745709a8de1c2ef56d8d35962e12cb0b9e29ade4aee449ce694bde9b29af007a6d6bcb),
  (0x4c24b46891c677f7bf8bee6fc490cf8, 0x27ae6f94f8ef064719a63d78c622ad62322b3584f358039ace01693c317e2b1b9915cd9b1273488a487ade29c2e4f619d0146c29bc2f9c99d8195de1a914503e12ca46516849a9340f959a74c092b522f35d2935cd1078b6f156f383916586a46adeb2342de11da260d9daf246ca91),
  (0x2624723448e33bfbdfc5f737e248, 0x4642d63166b35992f78ca71262f29bc2f9c99d8184b291945a126acd37059edd3224ad4812434e22cb0d5e2dbc535cd10),
  (0x4c48e46891c77c17bf, 0x7c145634acd35bc8d95f2f14e173686879bc2fc848dd359bce939ae688345b6fde2dbc517ae90ade7070921a7116586b3bcdb5),
  (0x45a91c737e249, 0x3115e30c7ab588c88cd61fd66b09e6b80f9358446145634a2d09348d8380b34d6f3675f53c5385cda1a1e6f0bf2),
  (0x4c8b5bdf1df5e319bf23ccd78a6e6f2, 0xe415ce42cc6f1f39a3545299c61378d6e51343550530038b9acc514955509317944a486f9de6710146c2933b030de57a759c03914522312caccde69b75358c2745c3d2566a32116849a9340f95ac622acd35be2b1b98f1863d037116bc5385c495a9119ac3f),
  (0x991a24713beb5f737f19c379a57a37eb37, 0x10e49605e4358aa658d2312c623f2b3584e0347c545844901235f15adaad358b3349a07c922b248495a9047689812374e22cb0d49657ce492c25),
  (0x13092d1a2471df05efb37f35e, 0x77673917d9de5ca58d17900c83eab385f43389b42582f401a1cd5629b62f58d5f1282c74562d811ed16624c1fd4586f32ce2d99679262cf467a268514d66adc5268ff04d6e4334560bbd5b635a34811358d8a56b543bc535bda69a8ab34e9e67c224be68f663785a295c08078d6b89250de967499c492c252595f39bc3a74a28e4a5344018ad6fecd6a06633587f5dec6e1256a44ef36d5ef484e77a2b86bd1fdbc5b78a2f482e4768983676bc91b2a44d1da044685bc12374e22cb0d51e17ba8d0c21),
  (0x1322d4efa46b23c9a4237ecf7adfc56d67cad8, 0x8be9ce0ee8ce26d16345e59de5ca28a39280c83e8960bd159c2fa8ad32e01a1cd44a0b1cb14db17ac6afa3d8c304983fa8b0de659c5b322bb8009adc86af6c6b34560b892b5209a1452d1adf9),
  (0x49a77d23591e637f15b34aa2cf3c2b17, 0xe9899c60e34c302ac68bc9270d244b05e8),
  (0x49a77d6be91ac8f206f8dfd6fe2b669556cac6d1679e1, 0x1dd0196ea4e737006706a46d0dcd8ad08812c3909a29bf6b14ea1),
  (0x24d125a2d48e277d6bee6fdaf646b23c9bccd6a06f8dfb3deb7f15b34aab65636b3f, 0x1d2eb1469229c5c624e0156734126f58d5f59c1edce7349f3bdd4405211145844901235f27bcf9048a63a2356f5891ba709657ce492c25),
  (0x49a24b2389df5afb9bf23691ac8f26f3037c6feb7f15b34aab6563648c, 0x1b326b02d258a34914e2e312700ab39a09359c1edce7349f3bdd4405211145844901235f09657ce492c25),
  (0x4c24b45a91c4efad7dcdfb5ecde66b5037c6fd9ef5bf8ad9a56338ad9, 0x1510ce26d0065ba82504a128a3929b437362b4cb8d14e209cd049ac536c56715f48b0e0d2457522cf3a8d6311f824ad482356f591a16f08ed130246e9c),
  (0x9916a77d23591e4d211bf67bd6fe2b6ad8, 0x24c5679d4068ac17),
  (0x26125a2d48e277d6bee6fdaf6690379ad61e2c6b5037c6feb7f59c, 0x351922b83516960a8b0db15ad0b82c51970968b8093c43559e3e40ce0a8a7bdb26032dd4cdf5519b43735eb1abed14db859c121c5695a2735be519aea55ac101ab5ba98d2589a9347f88ac5b04d6309c495a9046adeb2342de11da26092584acf467a7ab6c69b3b5e48d9522246e9c),
  (0x92d16a471cdf9bcd63719d, 0x44912298e9160a6eb3c302),
  (0x49a24b46891c4efb9bf3bdb5ec8d64793681bcd66cf1c8dfd674d2aad9, 0x79224544922d20191615e0b5856249e21aacf1f227bd444cf8449cdf58c3e68f66335d50b1882058d17912c0f54668e32b142a09ac4c391ab7ac48dd388b2c3535962e3c625ee2b1a98f14d6f),
  (0x96024b468e6fef3846b23c9b415f626b9afbc5ab3aad8, 0xaf88b480619a15f80c83e99f08935de83303439abe68d356b0ac515ce9547b1862cf24c515dc0048ad5657b6359a2b05d16586a68ed024785eea343086b39229158d4c),
  (0x984968d1238ef80efad7dcdfde726be6f3, 0x189a9347f8349754cd6261d5add5559aea7ade09bbd6b1119e8cf51bc2d10365dc3d5b635e35ae26b2c5c67b6e0bc535bd6ad9e8b3a4ce59a48c924b0949657cf3bcdb56bc49b1b3b5e48d9522af83b223b44c12bb910495a907783781342fe809a120d1da044685bc12374e22cb0d51e17ba8d0c21),
  (0x984968d1238ef82f7d9bf, 0x184f3bcce229801cace01ccd6309eb35190b58c4578c31ec66b7ca734486028d8559c1dc94d100533937a28a07c25948ccd68c3916849b5bcb0712921bacd35be2b58d9158dcc037116bc5385cde1d566f2bd379a62c4d73a7c8ed130246e9c3bc1bc5e6a46c495a908b2c353bd15c35e8fede2dbc517a417)
]
private def learned23 : Array (Nat × Nat) := #[
  (0x8b5df03c62f3a6f2, 0xc3ab7960f35ac2259a6b7c56b1b22f0fe4f14e17),
  (0x2624723448e3be0, 0x62233d19e9eb426ef56d8dade749bc535be6b9032b348379ad61145e1599ef08e86ced7967b62111b2a4567499c246bf22595f39bc3ab6f3466f9bceac78b6f13de909e2f482f7bce9b9de6da892b520490d388b2c35),
  (0x9916a24867bd6fa2baf7b36c5e75f3ab3c, 0x94c3bc312e77aa6499dae15be4e558a6d889307f567cdba8b0de626b7219a2b05d5acd86d7824fbce0aa3e714cdeb5888cf8d912342de11da260d9daf246ca91),
  (0x49a93a8cebc5a780ad9459b5fe6b79e1, 0x390896121ab1469258c396c562452339aa159c555),
  (0x49a24b45a91c77c26f323591e737cf167ad457566c69536c45ee2feb3d, 0x8a858a15012c20822b1be6b187d63bc4a6567172a3391f39deeb04de1d8cd6261daf9656d7824f34d02722c22495adaad7ded2fbce6d424e8adc9148c73be33e9de26724e015492584b19a35878c6d4ace020a735a2e4b2be7),
  (0x934497be124a91e6b3b5be8aead6167825301a9dedafead9, 0xe0d4586d89229a8d6283828b40b88ac441ad621aca293c64b406549d1d20ce936e778e5cb5a6b2),
  (0x984968d1df092548d64797ad5676b7d15d5ac1b6167979e12980d4ef79e0, 0x8d13bc4db5ac4030cea78d16850051488367c312ad688522b05f44ced7058a6d889307f5161bccb3c93126b7219a2b05d5add64d7cb2bbef273d671728495a908b2c35),
  (0x1323477c224878b56762bab3c12980d4ef6ad8, 0x8d13bc4db5ac4030cea78d168500514883ace48a33e18956b44291581c12676b82c536c44983fa8b0de626b7219a2b05c8d0b78476898),
  (0x92d16a471379c576b828b2, 0x202acf9394915124b14db1),
  (0x13092d1a2471df09bcde2cf5aaced6f967877b, 0x40aa2b9569f341c8af6a2cace67ae6fb9016b01711582a045a351ac51cf4915c1a8b0eb549d3c756f902a77da5f7deb2b6be7592b5bad33bdd66af83b225772222cb0d48d0b784768985ab67a1a4b135269116492c258be0d0bdf2445e2db08d7824fbce0aa3d6b1119e8cf4f56d8d7bc23a1b5af2c4a0942032dd43686e6b45354e2b491a06cbb867b6e0acd0c0e6b59ec4b2be71256a41b3b5e48d9522246bf2),
  (0x26125a3448e3be1379e6f9e2d5be, 0xeaf7cd4875e69ee8ef1d6cb3aeb18be0d0c5e1598dad796f7c9117bc23a3de9b28d2589acf6dc149a445acd0c0e2b491b35acf645961a924b0948d0b7847689878b6c25668a8deb1abecf467a7ab6c69b3b5e48d9522246bf259c0414e6b45c9657ce24ad48),
  (0x4c8d1238ef84de6f16adfbdfd67979d, 0x24317a3ee58b2d8def39b4d616bccfaae958d42abef2d452b54c11bcd148bc61122c224852967935e2ea9ad187122b248a74098b34dc19de4acb3d91d15ecb7ef7854425772222cb0d44a52144b2be71256a411ab7acd9daf246ca911235f93c5b6122b5af6f1ad71),
  (0x991a2471df09bce33b5bf8bf9decdb0b37, 0xd1c961040b1abba1ad58bac62ca9af96560347c54ad5305f7b082379a288b08920246be2b5b55852967935e2ea49a07c922b248495a908b2c352595f3924b0948ed130246bf2),
  (0x126892f7c249523cc676b7e77b6bdb5f566c8b3, 0x3bd2c620812747484b03d519a53e4ef21b962854135aa8756b6ab122b8362b02d715ad7b),
  (0x26125a3477c224878e1dedafab17246ad716b4336, 0x5d658d42793587f63796a224cd707de57493398959f510ccf880645a3c912c0f54495a904768983676bc91b2a4567c80a8b2c35),
  (0x4c24b46891c77c26f3cdf3c59efeb3c, 0x36299f0e793585b07cd030cd6a9f0669d76b58b0a5ad110acf9014915124b14db145875d2cd3ae5af559c6d6bcb67b6dcabe0ec9ef03dd7bcaa76bc2709de1eeaf35d70f1ad7125772222cb0d492584a4768988cd1ac3c636a6b34546f58d5f67a33d3d5b634d9daf246ca911235f92ce020a735a2e4b2be71256a456f3ade2f8342f16d84),
  (0x4c8d1238ef84de719dadfbdfe2ff1be59b8d7163477b, 0xa717798a6b1a34767b5e592c2080dadd7224ad4823b44c1b3b5e48d9522246bf2),
  (0x26125a3448e3be1379e6f9e2cf7f, 0x34758d42a92c20c55ecb7f178c227bc2a25e69ee8ef1d7ab161218bd1f72c62ca86b562f7bce6d4ad53000d1f159f55d2294b3c49a07cbef2d456690b6f1ac645ad2dea2d1a8d6adc7eb5858a9ac2d822c2248091af935a86e8de71e922918e77899cb3aebc8be0d092bb91116586a492c253676bc91b2a4448d7e519a35878c6d4ace020a735a2e4b2be71256a43c5b6122b5af75bceb7),
  (0x13092d1a2471df09bcf37cf16, 0x1b36ce339677add963468e6d89ca7ce29992c20c59f1bfcb16121bdf621c5e8fbaf79cdacfaae97de5a88d6ac5def58a8f1ac6401a3e2c5e30892b54c11bcd1456c6182d696f5161124048d7cbcd0f70a52cf26bc5d468a7f79ad18722d0934915924f78db949a5e8acd37059ed222f7cebeade75bbc5b61116586a492c252342de1b3b5e48d9522246bf259c0414e6b45c9657ce24ad48),
  (0x1269b4337cb3a9ae2b6e37cb5c1ae5f01630cf9, 0xd9b6719cb3bd6ecb1a34736c4e53e714cc961062cf8dfe8bc6115e687b9ef58a8f78db9),
  (0x984968d1238ef84de79be, 0xf7579ac223bc75cc5f06862f0acc6d6bcb7be488bde11d19edd80b16121bdf621c5e8fbaf79cdacfaae97de5a88d6ac5de358c80347c578b692ad6aa412b54c11bcd14ade67b2b630c1161124048d7c5ab7138ad03d452967935e2ea9ad1819a29fdd2681f248ac9225a4c42cd35bde29d7f19a35878c6d4ace020a735a2e8b2c352496128ac93e49657ce24ad482342de1b3b5e48d9522246bf2),
  (0x49a8b5df092d492a6d0cdf812de38b37, 0x62933eaba56708bcfbcb511ac553566b09e7353d51bcd1401a3e2cd62cce6bc5d49340f9),
  (0x13092d16a471df092d492a6d0cdfd6fd166f1c, 0x24d67016739a4bf9cf02424e1a4962822135aa87349626c562d81af559c9347f8acd08f5ef367cdad797358d8a8bd747b3db705e29adeb34ec267c224be68f64495a9119ada58ad6bdab5b558091af848ae0d),
  (0x24d25ae6fe338f1d, 0x3a359c6d492e2b6de3095cb9adca),
  (0x984968d1238ef84de75bf, 0x574b3ea219f785568b41a2acf2bd2d60f99eb1abf158b6067a33d5668479eadb1ab5a2219ac6c53c535bd67c80ab38afa59a649122a249629b628b0ec345961a924b0959f0892f9a3d978d76212caf9c495a9119ada5cde7609b3b5e48d9522246bf2),
  (0x24b46891c77c26f32359b4337eb588aeabdd6748b2, 0x165d9f55d28b89c07de14b9a28a417356ee53830957d4c2a2d0b1d67c80b39a6475ad10a122a249629b628b2c35),
  (0x4968d1238ef84de646b36866fd6b115d8adabddafab3a, 0x1b32b1469235816924e0154a70612b188fc9cd049ab5b558915c1a8b0ec624961291ab7ac48d7e519ada5),
  (0x4c24b46891c77c26f3, 0x3664d61472b1473d58d5dd24e8869af965659a264bef708c6f3579161124ad6d5612c388ce782cc9155f4b38ec76bd56745f06855e87be6d6bcb7be488c562d822b491af56d8d3496269acb171e2db90cf6dc178a6b7ad5b3d1269116b34303acd506cd6b3daf79c1d5bcec5cde7609b3b5e44d462e4685bc23654891ab7ac92584a246bf22595f392bb910495a908b2c35),
  (0x45aef84de59bf, 0x1f3a379372f1adcaacf0f42e6803e6b184e8b87a4acd4642d63115e30c7b19ada58ac6e622d0935669adef14e17),
  (0x1322d77c26f29ae91e6338f18, 0x398cef0f74252437bcd22501b88b62f456ab34d6facd2a04563731e29c2e6f2bd379a6c32d63115e306b19bcec9),
  (0x22df37cf19, 0x67f5e68f296ada4b178da3),
  (0x9891c8b5df09bc88df5be, 0x19193c317cef129824e691cef45593d867633843ccf6e6778c62a89490def3837719aeca23b44c11c0dd852536a24c5e512363480a361499d8186f2bd3145102d6f96e0964606f34d869ad67b092b520490d3915ac6c49a07cd6695022b1b986f6bac8bc3f901b88b62f8df6f16ecbcde764a2d0935669adef14e17)
]
private def learned24 : Array (Nat × Nat) := #[
  (0x1312391a2471, 0x22608ec772246c6959c0490a2a4149645d4b3a5529af68a4ef38f6378f9c7787ba78d6325e6b0896b4b7b35aa4eade76645e1fc9e2dd9739ad17cde764a2d09348d8380b34d6f3675f53c5385cda1a1e6f0ec8def757092b520490d388b2c35),
  (0x45a91c337c6f2, 0x24d45a765acd35bde2cc36f14e17),
  (0x45a89277c2b3778c2d722f446f, 0x3061a3473ccfac988de68a4d7a4145158d26d0e1a),
  (0x1322d44939bedf0acdc91935a8cec5e8da024f67db3f496806b, 0x7295ef39bc8d189c68a33a67b23a3de1599e2dd968b424d),
  (0x34722d77c2b3778c56fe2f424f67ecd81a3a68d, 0x21cc06962e03281b19a58d0d688404e5a062b2dd1268569345b52e2f47dc026a24bde64d09a01016b4b7a8b424d),
  (0x9916a249cdf6f8566e48c9ad46762f46d0127b3ed9fa68c, 0x1cdb7bce5225976811a31380d17ea24ad4867b23a3de1599e2dd968b424d),
  (0x34722d77c2b3778c56fe2f424f67ea464d1b360, 0x5209d698604e8fdc690a3f1396819341c9a2f47dcd1aed1bde64d46f34504d00807340db),
  (0x22d77c2b3778c56fe2f424f67e9a3923268d, 0x115535eed3),
  (0x131a391a2470cdf6f8566f35aadfc6762f46d0, 0x1da868aed248b1b8b3eaab19f105024c5e5267437922b2488d9d9eb5a5bd78b765a2d093448d66c8b2c35),
  (0xd1c8d1df0acdc918f18adfc6762f473734689b19fa24f, 0x1f7d630ade8b0a0358d0b19d6a905f38ba02747ee67c1b89ac0e0c4e5a06916ed42676b82be09a115dc011bcd14268569345b52e2f47dd7bcc9a9af4552d696f516849a8b2c35),
  (0x4c68e468892737dbe159bd6fe33b17a39b9a344d8cfd, 0x6ed5ce38546737b117106d9de0b45cd4fd3e7058df34e78b1aa0367c6ff1d6a3ad62c242b183f223a5c79ce10b5161a18472d722672f28933b5a2f47dd7bcc9a9cd68bbc5bb2d16849aaf826857d47fa2bb80091592495a4e934a369c6f34526bd1548b2c35),
  (0x4c68e46891c337dbe159bbc5eb7f17a, 0xe148b88365ce376ae6a7ea339bd8f9a73ccef05a33e37f9f382c6b1641f58d5019d5b8b4eb51d6b183f213a4bc11d2e3ce7085a8b0d0c25960611cb5c899ca98cfaed77de5a889a9956379a28026a2457d47fabe09a26bd1542680404577001a2b1388d08a2734c093496309acb098d9ddab79a2d51256a4091acda735a2e48ac9249a07cbc5bb2e6b06b4f1ac648cd1ac3c631156b1614b5a5bd45a126a2cb0d6b34a81158dcc),
  (0xa3916a470124acdd9f06d0, 0xa2402860014563481194648d8e6c6f61d5),
  (0x1be124656fe33b17d67c1cdcd1b3601362df49e6251, 0x448bef6103df21562f8fe0b1aa035be1d7a2c1f7d16cfaeb169d658c2b79d6a9044e8fdc6b08fa139625abd956915dc011bcd14),
  (0x4c24b34723448e19bedf0acdde2f35c, 0x8917de1a47be42aadf0ebd6354068b67d75cd41b1d6a3ad17016c474b8f26b0fea2c34308e5ae424cd702670ce93d9a4449ddb44f067e5bd4f989a995737db3d1bcd1457b2ad009b27a6bd1548aee0034562711a1144e69812692c613596131b3bb65ef48fecf6c598bd5e43de07baf7954ed784e1bcd61145e3b623346b0f18c455ac5853c6b1916b4b7b5bccf614669c091acd89159249340f945a126a2cb0d6b34a81158dcc),
  (0x261259a391a2470cdf6f8566ef17, 0x1ca4cf882867d55633d9cd8d9d8c2692a451262f291b31a48d189c068bf5bde707133b03051440a68a081ade52712c8c0e6b5db735835aacd2a04563730495a90246b3649a07cbc5bb2d16849a8b2c35),
  (0x4c8b5124e6fb7c2b37279b3e4da024f03591acdf35be, 0x1c9ecf88282366348a288162f47dd35acf6bde7074d6338de2dd968b424d),
  (0x98d1c8d123866fb7c2b3778b33e4da068c, 0xf73de3166f35844b58b0a8bc76aad696f66b549d5bcedd8cd1ac3c625ecded171158d55acd613bdeb3ce6b19c6468c4e0345fa891acd9e2dd968b424d45961a93c3484498bca4ce86f),
  (0x131238d1d9bedf0acdd9f26d0, 0x6115e687ba2f1dad19a3587bc62c89a99559f5558f1897b5ac572809a8908d89bf158d55acd4d156f33d8d652747340db13402011a2dae6b07d535a08134576f093179499d0df39ad172456493c5bb2d16849a8b2c3578a76e11bbb3519dd1824869c),
  (0x9891c68ecdf6f8566ecf9, 0x70a5ce376a2e20da339bd8b9a9facef05a3e69cf19f1bfcf9c16358b20fac6a80ceadc5a75a8eb58c1f909d25e08e971e73842d45868612cb0308e5ae44ce54c67d76bc5e308af343dcfbcb518cd1ac3de3165e358c826a65578c4bdad62b956b4b7b1bcd140135124563556b353455bccf657d47fabe09a26bd1542680409ac1f54d6820515dc0068ac4e2342289cd0bb0d258c26b2c2636776f892b52048d66d39ad1724564924d03e516849a8b2c3578a76e11bbb3519dd1824869c),
  (0x4939be24633e0e6e68d9b056fe37cf7a, 0xdeccef05a4671bb5f382c6b9c70a58d501a2e20d8eb51d6b9a9fa58c1f911d2e3ce7085af9a73c45868611cb5c99f142a4ce7279cd68babe09a15f51fe8aee00),
  (0x4c48e34766fb7c2b37, 0x692fbc890b7c3af7be42aa2d9f5d635406b9a8363ad475a2e02d88e971e4d61fd45868611cb5c8499ae04ce19d27b348893bb696f53e6f7a47f8bd5e45ef2a9daf09c379a5447bc770e6fb67a3346b0f1897b13532ac6f34522b1aab15adfdade67b2bd956804d93d35e8aa9ac1f54d6820515dc0068ac4e2342289cd0bb0d258c26b2c2636776cb3dbb809e1a42f14edc49a07c922b248490d3828cd3845961a891acd88ddd9a8cee8c),
  (0x258092cd1c8b5479e6fb7c2b3645811aa2b935c, 0x6aa47d17f4de8695f789067360d69af5c1855b43804d4497bc47f39a60689a3425ef560468e58113919723d8ef95ecb7e8f87bf2451343de15115f00c379a4e17cd39e35e261d9f1b153585b0247699ce6b45de29adecf6dc179a6a234d35155ad83a8d6a77),
  (0x125a34737dbe167c1a348d55bf39b04d866cf7a, 0xda2d68885169122b3e4052456863de91fc0917008b083fbde6cf9241dad628b9d17a7d948a597abe1efd22d7da8f85817cd39e1a43018d1d81acf8a15267393a3d8ef916586a48ed334785eea34308515dc0115ad7b),
  (0x24b45aef851b35bface8cd9af648d, 0xb0a5ac09dad68885168f24b3e405),
  (0x4c24b347234737dbe159b1a348d55bf, 0x47d09a81b449cd22026a2427b0ce89a15f0d68cfa4ced0c45a351922bb94d615c0b1874945841fac50a81af09c379a5447bc7721ce81184e57b0334a7c09a2a99cd1a9e7790dd35aee38ac0b5d6687662b5af64aee4445961aa3c2f751a1842b56cf467b6e093c3485e29adf19a35878c6d4ace020896585d39ad171256a422bb8015ad83a8d6a77),
  (0x4dbe167c13ccd1aad9adf123116e0296bdad68e6c4d0, 0x107e8b0b3558a1502c5b0062b1be66b08fa9de02309a9e68e741e224e691ace5162d69a109ec33af7c31e57b2ad22bb800d68cfa272bd8),
  (0x1249a348eab7f45dc5ff3817e1, 0x2d49cea7797343493bed2f),
  (0x98493be167c13ccd1aad9adf123116e0296bdd67526c736, 0x234ef37cce741e359ca2c5ad3423df1122fbddd19bee408be3f84560a8117016cb16c6a58a41f93587f5161a1824cd70267773adf0ebd16d816472bde1395ec2bd956915dc00b58ae5),
  (0x98493be167c13ccd1a69556cd6f89188b7014b5ee6b759d, 0x19d27b348933b5c849d8964729231391959cd3ba526909735acf6),
  (0x92737cf5859d1a3516f59c, 0x6b9133827c8e485acf4d5f39c3183d60a8d6b00e139ad17),
  (0x1309277c2b363469a555b35be2465674052d7b, 0x3baa6b130ecf6dc1278690bc535bd168d46b56cf4)
]
private def learned25 : Array (Nat × Nat) := #[
  (0x2659b56766b6474, 0xc4b12734889c8cac9ec33a734bde2676b933db7049e1a42f14d6f),
  (0x45aef859f0f1857cb5eaf3a4d0, 0x36a2778aa579c13259d373c5e15989ad148f78727),
  (0x116acf8346abe56b4d7abceac5a2ff79e, 0x4487be5165f7b4beb399eb3be95f8ac51bace9b9f3bcbb4f7848c),
  (0x2645a892673bbe159b1a36b7c48caceb5eaf3b35b, 0x5c32d683c5f3816873a046cef6bf4ef36a2f39ddf17c7f08bc05d2c5b1a962907eb183f25be1d7ade262516d81673409c39c21689c9bc88e5dda93484b29a505094af0456583824ad48349539abe09a16b15ca8b46a35ab67a33e237d161a184ceeee57b2ad22bb801e2db90cf6dc1),
  (0x984968b5124e6fb7c2b36346d6f8918d7a, 0xb865ad078be702d0e7408d9ded7e9de6d445e2d256f13128b6c0b58b6355e71230e692462726f249a445bde125c8e5ae4492d3f9ac77822c343099dddccf88dfbcd270b3db705e2db9135acf657c1342bd956915dc0159aeeb45a351ad5b3d16701044b2c2e9cd68b892b521eadb1af14d6f),
  (0x9849668e45a892737dbe159b1a36b7c48c, 0x1502c520fe2b0c848b0d0c348603133ac71229b4c04cd882486bb934365c0654d2d14d5319a2be2cea54ce7085a73409c13451211cbbb4a69414026eec9ac4c3b5e3bc6b35dd68b46a30246be2d5b3d19edb82f56d8d1295e08acb0716701044b2c2e9cd68b892b520d254e6ad6c1d46b53b91a0fd22b491af14d6f),
  (0x4dbe159b11a8d2a8d9024c57567827545b56762b4d7b, 0x2119d26d89a28fc0649fe24c5e5235562133b018d68dca69037534a5989ce81192ad89495a92e9de23424d212d228ecab5813b9ac4c3ad5b3d0d658b8ad6c1d2686cbb45354eb39228f14d6f),
  (0xcf878e46f9af44d0, 0x995e727949ad148f78727),
  (0x92024959b22c08d4b3cae0567daf579d7cecd6c8eb79e, 0x2a65f38424f5a81047c5159a38fc4e753bc8f630c9df2aaabd9b9f3bcbb4f7848c67b6e0a3d01d1eadb1af14d6f),
  (0x98496490124ef8566c8b02354575678275ae046fab3b59f6bd5e75f3b35b, 0x6d31241afd2286ea33a4db39d0234ef2a352345b8af87bf47c2c080cb038d1d81af9c0b4067321a3d8efb3bda08f789e5bce77a9cd0cac8e5ddacf88df348603133bbd1e35ae2cf6dc1),
  (0x92c921be167c22c08d515d59e09d6b811be67d1a4ce6d79f, 0xda624835fa450dd46749b673a0469de546a468b715f0f7e8f85810196071a3b035f381680ce64347b1df677b411ef13caf1ad71),
  (0x4c24b248092737dbe159b22c08d469546c81266bb15d7beacf04eab17ae022da37d59d, 0x13bc73a8109df12abd6aa65f384248f83503471f8a3dadf33bcbb4f7848cbce77b9cd248d269116472d7224969fcd63bd8d2180c4ceef47cd48733e237ef349c2d78ef3ace48a45607059edb828f40747ab6c6bc535bde35ae2f3adf7),
  (0x261259a391a2249cdf6f8566c68d, 0x9b633a6bf9de4aca4684695ec6188f63f12486d31a3ad2def889091464239c216df7b65006581c690c062396b966faf1419c3da4ce09f58c1c433d357e2b0a80f582a3acd77c46f213d16858eb1a86a5ad10a56f9395629b6227232e59f202ace918d161c1a48aef27bd23fc5692366b59ed7bce0eade77301195a91ad4ee692a732341fa22bb80116586acf6dc147a03a3d5b635e29ade48ed334785eea3430863346b0f18da959c04112cb0ba735a2e24ad48),
  (0x337d19d48ba502fc359c, 0x4dfa4623bf37db29158540),
  (0xcdf33e233a91759e25012795c058b2bed5f33be, 0x1a099de0b4bce24633e3509ef146f158525acd77d5f79121ef92b2f9ca8d),
  (0x93737dbe167c4674d1891759e25012795c08df2c5806a8b0, 0x68267782d2f38918cf8d427bc51bc561496b35df57de4487be42abe7058d63427033a4db9de77dabd848d5f09fa4b0e42),
  (0x49a249cdf6f859f0af78ce9a3167915d, 0x4555f102af9ca997cd39e67797699f1a84d782a08ac292d668a8ef382a8f785bf7ac5103d6a6015ed8588aeefc019328811b50c8d5c126b0d9958a39ec6f092eb7cd0693a88d49f306a4e10912688a28b0d463496309b39cd88d9c346d0dcd68a6a9a46a73ab79af64aee4456b60ba453780d21c58468c4e),
  (0x25866f9e2c68c8ae456926cb16, 0x18588ae4fd57b2dfabe1739ef0a88f9a73cbcd270b3e3509af0540ad6c17),
  (0x1311c337dbe159b2b648d715c49b250162e8b1, 0x6e49ac3fa6f810a1266b83e69cf099ca98cf899467d4b09b39cd88d980e04651937b2a49a504e86694f935ab719ac4c3b5e1386f34a88fbc5c87bd5e13de16fe2bcae4af6c2c0456dea2c33e095dc88246b3667b6e0a5628612b47295bc48d78a6b7d6695a23346b0f18da959c04112cb0ba735a2e24ad48),
  (0x6f85e2ccf84a0257162e13634b01249a08b3, 0x2584d9ce6ccfa54c236603bef172011430f15e572),
  (0x51c24945b84d809246f, 0xc8050c0028ac69),
  (0x4c28e23866fb7c2b363464570d2af7b, 0x1b926b0fe9be0428499ae0f9a73c26778033e2651161a8c6ce7362367808119464deca9269413a19a53e04d154def48ff35ab71bde553b5e13866b092f79a54467b6e0a2d0a416ad9e8958a184ad1ca56f1236b34ad0af612345777fac53bfa2b02d719a35878c6d4ace020896585d39ad1778a6b792bb910495a9093e60d49a228891acd88d189cad6c17),
  (0x2614711c337dbe159b1a322b8695, 0xa9269413a7bd23f8cd29f2f79b3f35a0618bd3fdac5b1a9f34e788b0d4667c50a9b391d0dec856f78f0257c27ea2bbbfd629dfc95a39449f306a4d114495dc88246b3667b6e0ab5b05c8d189d5bc48d78a6b7c5605ae3346b0f18da959c04112cb0ba735a2e24ad48),
  (0x130a388e19bedf0acd8d1915c, 0xaaa9ac4c38a4b17c050c00d789351273488119466f34a884d68a427b0ce9bd8755ef08e846c7362674379b3b18526989a692f0367b6e093c3485e29adead6c17),
  (0x262471a3b37dbe1, 0x73636763091b387cd2511a46a11849d15bacebbf62b5e08468c4e34577cc668d61e31b52af43df59c0413d5b634d658b84b2c2e67b6e0bc535bd669dc44aee441256a40921a70519a708b2c3512359b11bbb3519dd1939ad17),
  (0xa3916a470124de759f06d0, 0x354da29b9ab3a1188ad2a21acb171e29ade6d0e1a23570fbde11d1669db246c736),
  (0xdf05e759f068c49e2cf15ef5be, 0x246af66e74574c03de18a9eb426f79ed12),
  (0x1323444939bedf033e0da268c, 0x3d52581740cd2a849b11da032c0e1266b8033990c99ce4eb14efe7bc2a245683b6b79e0eaf43df58d5783d5b6363785a335a20078a6b7c561495e358b6b3a2b759a07ca4ea23527808e9344514586a32453780d21c58468c4e56c61812bb910495a908b2c35bcd19bd669269b34bb6692c61),
  (0x1258925b3b1bfadfde848ea69301a936d22f35d, 0x3f039e59ecf7b639234e631784af2483b5a45afb4669542734923),
  (0x26125a3477c119dbceb6759f068d56dd6fc9a335c, 0x1ac56f4faf7bcd1045b4c4c5e947d6f0174b1641f58c3bd1d5b8b4eb508a8b0d0c13a4bc009b27a6b900248ac928bc6112cd0800495a908b2c3525960624e8e90925a7f3bcdb5),
  (0x4c24b46889277c119dbceb675f3acf8346ab6e2b8f7a, 0x58147c5979a3b035229e127349239ad78513623b406581c690c062396b909335c019cc8779e62a267393a3d8ef891da668f0bdd46861091a0fd23785a2f1ad7159d4ce4ef36d516586b5bcb07),
  (0x26125a344493be08cede75b3af9d67c1a355b715c, 0x30e59a6b7cd6b089e28a891785667bc785d6f2c1d16586af16c3e)
]
private def learned26 : Array (Nat × Nat) := #[
  (0x24b34722d51e7be045811aa2baaf8, 0x102073a1797ad09b809a892b78cb8268d0958a6d89a38fc44e465cb3c63a458706a3d8c30914ab53bcdb547a03a3d5b635e298d848ed33),
  (0x4968b58ae9346b7e8b2, 0x31d2cf1970915a18b14db1),
  (0x13092cd1c8d123866fb7c0cf8, 0x3f039e53d4f7b6397795a7178b495bc4c4a2ea2b962d8d448ae0d45878722db02ce692464d88ed49a54556f34488e5ae424cd7024969fde798a899ce4ef786e757b786cd6b7f62b5e18ad8bfa46c271acea6708d07e88aee003457841b3bc18519a708b2c354785eea34308448d66d3bcdb58cd0f65e68cddb34bb6f9ab0f),
  (0x1322d44939be67ca4de6b535d, 0x39499f1050cfaaac3676308931794d2548a4cec0cbde70711b31a48d189c068bf5259181d6f0c3851440a68a0811256a43c5bb2d16849ab34dc1),
  (0x1322d44933bfbcebe759f2f189ae11ac49ef7d, 0xe5114920b11b31a4051b0a28aba049d15baceb10916849ab34dc1),
  (0x2614722d48e06f3df05e75f3acf949bbc626b868c, 0x5120143000a2b1a408d26846c82837c23233e39aef7884ef7af111262f2933a1bcd9d8c2692451234627091acda779b6ab34dc1),
  (0x4efe33b79d24613ccd1a73701489b1632251, 0x20fa2c1f7ceadc5ab18ae039d0bc89d1fb8d611f4272c4b),
  (0x131238d1d9be, 0x7169d5907c4e92f08b0d0c25960613383889f098a24ef1358b28fc5eb4404d4cab7bc42756c6ff809a8919f1b22f7ac422352fb4d72004e681b626804059d4ce1aca4e8d15e244f093c8bc6114d6bc41e2dd9735835a45a126922b2492697a2b34dc167b787be6ac3db34bb759a49abcd19bc6687b2779b6bbdef05378767092b520490d3828cd3845961a891acd88ddd9a8cee8c),
  (0x8b5124e6fc919be0346cd796b979d, 0x2ae5cd29aa2e26b563477a736a4439d4cba2c34308e5ae44ce17d67c64bcde0b746ada3ef9a3d98cd61fbc6b5c56753393bcdb5),
  (0x49b9bf59b92337c068dacec5f2f3cb18, 0x5bd9d609ed6f075227497845b0393ef215c965a1ab7aabe67d6da12c0a115f51fe8aee00),
  (0x2634722d44939bf67c92337c068d, 0x5bd9d60df44e8fdc6b0383139681893179499da188b000858b78b134078da2dad979cd418bc16ade6bc562f5a2095879513532aad62c2af7884ef16d25acd613809a8916b4adaf7ac425ab6844d60faa6b90027340db34a36989a01016753386b293a1256a422d0935669b833bcdb5),
  (0x4c8d345a892737eb3703591acda024f9af45ecde717c, 0xe1a2365561b41c4d9f596ed16d6c5ac464566b09e6b19c0f1a09a7bd3115ef0fb916849af16da3),
  (0x26469a2d48e19bf67cef800d626b2359b426bd17b, 0x8c85ac62cd66b09def09db358cce7bd213def34422f5e306f061bbcd71e3c5b68d1a5bd4246b3645a126acd3704498bca4ce86f),
  (0x46722f517d, 0x128179a44a),
  (0x4c48e34733e77c135e, 0x19862b4caf67c224ad62321f35e2559ac510780983c625689e1278f78566bcd16a9bc2eb1e2da4a6f68b85ab6ed3deb7e2f7882f17af1a8bc78ccd6a06633587e28cd384696f5234308516849b3bcdb50345fa89a30cc498bca4ce86f3676309a491448d189c68af172456492cd3707379e288b2c3512359b24d2f448ddd9a8cee8c),
  (0x8b5124e6fd66e46b127cd7e2f4f18, 0x3305e312b579a2d5),
  (0x22df7c0f19, 0x6ed5ef105d6ada4b17ade2),
  (0x1323544939bf67ca2dc4d646b2683c62f38f7d, 0x8c85ac62cd66b09def09db358cce),
  (0x262471a399f3be0, 0x1978f78c595ac464566b09e6b19aef7af1ebcd71e45e3c70de0c36f16f1d67d55611b31a45140f935cf1b1262f2933a1bcd9d8c269245123462709a30cc0d17ea68af174696f5234308448d66c46eecdcde78a24d2f4516849a8b2c350246be122b249669b828cee8c),
  (0x9891c68e67c91ade3159d, 0x55633eb2f08d9960f78c591ac16fad61ba8091af848ac920345fa8931795ef5e3d79ad31def78f933a1bcd9d8c269245149a5e889a30ccd147e88b424d59a6e0a2cb0d7379e28246b36237766a34b7a91a18428cee8c),
  (0x4c48e34733e48d6f18, 0xcd71452234d6309eb35e40f7af1e8bc16aa34b7a91a18428b424d59a6e0de6b4c4de1d93bdef1fcde78a09a30ccd147e88b2c351262f2933a1bcd9d8c269245112359b24d2f448ddd9a8cee8c),
  (0xcdfa2df7c2f19, 0xd0a5cd007cd6b3d9170f495bc5bd5ac71fad6b6696ada4ad34c32),
  (0x131238d1ccf9, 0x1722ef0a71175158b1a0aa39c4cf9ac2fc08e5ae44ce54c67d6292ce2051f796a23582df3ac3863c6b192b3584eb5a6789cd4f546f3452b799ed3583ea35a33ecd7a2aa6b410246a80034562711a3c85e2de45bdef1f45a126922b249669b828b2c3512359b11bbb3519dd199bcf14),
  (0x116a249cdfb3e0d1a48c9b011b2b3bbe1, 0x1722ef0a71175158b1a0aa39c4cf9ac2fc08e5ae44ce50d7bd0b0ace20506b05be75870c9cd4f546f34515ecab48aee00),
  (0x126e6fcd1ab372461cde6bd59d4ad6f822f64d1, 0x84ef7a1cbbde6882c617aa2f5e2c7588e058b00411d2e3d161a18472d7257b2ad22bb80233587f79cd41),
  (0x13092d1a2249cdfb3e0d1ab37, 0x59aac58df5160bd4758b7b13a3f71ac23e84e589624e69158c0e593d8675ef4a1a4cef258bc16ade6bc577bde484f0a3d78c622a561e556b1190b5a1f8acd61389a995633587f5bccf657b2ad11a9c0e6b07d4026c9e9af4554d72004e681b66946d39ad040a2d093491592424ad4878b61f22bb800d652748b2c35),
  (0xd1c68d5ac13cc4a233639b04d916448c, 0x3689aa3e804d4486b0c011342be1ad19f562d66a8b46a3),
  (0x13092cd1c8b5124e6fd9f068d46cacdab3a4d0, 0x13b5ac2b122d1e49678c7448af2745841f84d0d94e68996472eed19a38cac50a826b130ed78935bcd71e0939a462f0acc4d68a427b0cebde1c9de2d87cad6c1d5ab67a13c3485e29adf158d4c),
  (0x1240492cf82353c5b7c159d268cd6d6808b658bad69af579c, 0x3786b48c747c16991aafc1f35210f5c5b93583b0ad71376bbd0bc73c3f08ae1353de9760d1c7e33dea22bde1fda3da58b37c3bed7a9367bc24123d01d1eadb1a472d72),
  (0x24b468892737ecf82352365e2dbe0ace93466b648d, 0x1a0b9be6baaef42f3e6acbe2b8fbc8f858147d402bef215cd1d81acfa0fd48a3b5a3d8ef9af4ed04904af7bc2a25ef246e2f1c7979af296bc09db3e20196b0ac515af0e58a6d8a2d1e4967c80ab3c63a458706a2cb0d491da668f0bdd468610ab5b076b7941a33471948b5f69cd132c8e5ae4690c06),
  (0x125a3444939bf67c11a91b2f16df056749a335b, 0x120af35c78f78a378bc5a4ac520fd62d8d48b0d0c5bc4c4abd9568915e548b6c0b39a265a4d212d15dc00692a7334562722cb0d62b1a98472d72),
  (0x22d44939bf67c1a3566dbe0adf93466b448c, 0x98945b605ade2d24e6825cb1641f9ae78a9d5b4ee2f1c7979a4827bc24bad687e1161a18af655a45a351a2bb8016ad9e8472d72)
]
private def learned27 : Array (Nat × Nat) := #[
  (0x49646a59b1a4d9f4b4058bde762f48f98be00d5f7e736, 0x3ef2451dae2b90bc3342bfaef682e6f9aea6b836af9a7d957d021a3e16051f500a4904af347606a45afb515dc0068ac4e),
  (0x24b248092737ecf82352b6566dbe023a9a4d9f48b259f2d022b979d, 0x4029a3a3cd1f05a68fa0439bc16ebe6a30d5f436b35c12e39a796bef215c06581ccfa0fd8bd507833990d1ec77c736a446bd3b42c59ea1ef0a88356d1fbde48dc5e38f115dc0068ac4e78a6b7bcd3511a69a8ab14db1),
  (0x4c24b34723444939bf67c11ab7c159d, 0xfc0e78b733de3e97ae4843e68b4d1f06a073412eaef42f1a38fc66b811715c26a47b1863deadbef787f6af6497cdf0efb5ea4d9ef090579af2e79e71dc56bc39629b62b3e40559e31d22c3834915e58d7898767c6c54d63cacd2180c472d7226779456f283516586a8aee0056b60ea35a9dde69a88d34d4547a03a3d5b635e29adeb34f26345627123b4cd1e17ba8d0c21),
  (0x490124bc611ef59e23a9cdaf7e691, 0xf0e7169739cd297ac22b45e9889ef4bb08f6c0d),
  (0x496490124b3e08d4ad947bef822b6b3e59d2d02b3cb1b23a9a4ce6d7bf, 0x71a46070c6703bb19c1682486d300cb03b3bdb8e91464206753a5efa578e70078f7abb19ce277abd8c315f40868f63f147d4029a3bcc1f790aecfa0fd6bd3b43c5b0f915dc0068ac4e),
  (0x92c920249cdfb3e11ae46a46c8124d6a8f7df04d6e2b6b3e59d2d0162e4d1, 0x15b29180e36ad02f0ce0a8ab78cb80324ff8ad2f812436988d57e09146423582909ce10b6734126d7a3fbbde7989cd132cd2180c472d7256b60ed670bea334604b18388),
  (0x13092d16a490124e6fd9f08d72352364092b36df04d6e2b648d, 0x4fa09a28fcd296626906424ab6251ce00f1268d04472bde4ac4cf0ce0a8a73917c73402648a2f84e6824d63473135aa878ad32e35e8feeb7826f7bc4567ad6223d6357c065b10cf409f02658e3de9434498bca4cef322686cbd670be9a29c40b14db11391972cf90156715f4b3c63a4587069a4a9ccd65274ad6c1d47a03a3d5b635e29adf1bc2d178d6b8acea672779b6a68ac4e),
  (0x98d1c24967c1a3566dbe059e56709184d0, 0x107eb1498b45859ac56b70162d80339c03c35847d11caf784d4eaa73402601351256f04dc4e5896738630134327bd6b11049cd2335ab025ac064b3d027c9ec33af7a50d278690bd5b635e29adeaf655a4577001ad19f5168d46b56cf4),
  (0x492cf8df02be48eab165ae45f62fe73b, 0xdc0ade342456a62def8890f7a427bef708def34a673c03d39c03c),
  (0x4c24b34723444939bf67c235c8d5be0, 0x3075ce0b8e77b3d4e787e159c83e9ef6c83ef215ef7d2bccfa0a47bd064ad618c0e71e6b17c7f08bd55f22e0ab96f875eb7a0725cd4e7a2db02d6b41e2b16c6a58a41f9cd132ce7532e9347f845868611cb5c8925a7e4cef3457b2ad2bea3fd168d4648af338ac5b04d6309eb35e5eb3a99c9de6daa2cb0d491da668f0bdd468610a35a9dc08cad48aee005ab67a3c535bd669e4c68ac4e),
  (0x496249cdfb3e0d1ab36df091d5170b16, 0x2155634eeef7c4483cd444df7b846379abc47840b9cf00f1ce18c16b0192f7a47fbde6cfd66847a2f8fe117aabe9ac24badf0ebd6f40e4af655a45a351922b835161b62b16d2b4577002d5b3d1ef090579ad31),
  (0x12c0920249cdfb3e08d4b36df091d4e6c93658bace968073b, 0xb6735a3509a38fc48d45e68f68b357b5813de91fef79b126ae6abacf2bd2d60f996b444335a04847d17f2bea40e2b16c15bc48d7de47a5668b7e2b4c8f39e01e1ac4cfce690b5e29adef38d59),
  (0x1a391e6490124e6fde2dbe147d9344e6cb1759d2d00e74691, 0xc8f15a48d9cd15156f0884670eacb5ab6735c3de9ad1a851f45fc46abf07de1559ac1486b3caf4b583e68ac5b000ca06eb3423c026a247ac5a5cd60d404d1a128f40747ab6c689c9bc88e5ae4b9ab77),
  (0x125e6ff7c248d5ce24e91f2f7d, 0x4920ce103517075539a6c4),
  (0x96024b34722d51e6249cdfb3e08d4b36df0a3ec9a2736, 0x1b1359e57abde23fc562d81ef5e7559a11e9ac5be23d8fc4d1de7293814c39c79c2e6addd67c80ab38afa24568622c20fd629e6e8b6c0b49a341123b4ccd254e668ac4e78a6b7bde120af35a62472d72),
  (0x4b01259a3916a8f3124e6fd9f046a59b6f851f64d1, 0x192c8d57e06b87bd35805523e8bf96343b8fbc4839cd4f546f34526bd706026a24134684ae6addcd1c7e2b3e4054587069ce267d1ec61848a55a1ac5532bd925eb3584e034a469ac2659cd3cec4e4de4472d7224769981195a915dc0068ac4e79a6a234d3515ef090579ad31),
  (0x4968d1cdfab677c24d067bc56dafa48d, 0xb2ecfa54c45c4923ef0aac67081b59e57a5cd5bbce6824deb1abeb14db159f202ace2be9161c1a8b2c35),
  (0x261259a391a2249cdfb3e11ae46a, 0xb3545841fac5b005629e6e6b08fa45b60591caf784d4eaa73435d01351209a193cd68cfa8b46a324579ead6080e6b550ed7a368139625def367e2b16c024e6918bd311566bca19e813e4d68a427b0cebde943499de788f82d37cd1ecbc6bb12335b4bbdef367ab6c693c348496585cf14d6f5ab67a2cd3c995ad83a8d6a7734562712bb910495a908b2c35247699a3c2f751a1842f16c3e),
  (0x1249ad62b646f, 0xe2068a6e6ace07c0da1c3446ae1f),
  (0xa3916a470124b3e08d6b37, 0x6309a49144d9ddb29340f9),
  (0x92737e46b56cbc589a0d7b9ad9b4516759d, 0x5f5f34e74cf89948ae5c49a504e962854095872b19a38cc56353127808e692c61),
  (0x49a8d345a892737e46b78b1341efa4d8027b5ee6b66d1, 0x1510ce0d4a734126b188fc0196c435e8da09a1b2e4b0e42bde22b466ae4da28c9cb14692ace5d924623be2b16c159af417ac6aface28b527084893c0474586a31a4b1855ad82e68a3f448a6f01a438b19e813ef56d8d),
  (0x49a28e469a2d48e0249cdfb3e08d64d0, 0x1b284d3c06b356c00465198ac79f9bd87548d8e6c6cef429ac4c3b5e24d6f35c7917856602658e135a291ef4a1af7872778b61f2b5b05de29ade6b2c5c45a1482d5b3d1669e8068a3f4),
  (0x9348e0249cdf91ad5b2f1626ca2cd27cf1c9adb5edef759d, 0x9aaf787f6f7a8b86bd2eb1bd80916355e115cb892581ea9a504ea3785a2b142a04ac3958cd1c677bc23d158d4c),
  (0x2bdd27448c59f5679efb7bf, 0x51022b9569eb08acaf6bb1),
  (0x126e6fd67519c25980d5efaaf9, 0x1510ce0d4a7342c2b181cb),
  (0x24d124e6fc8d6ad94a056823384b3bdf1ac5eb433a, 0x90357d3a73ef0aad335087bde3fb6bd47e2c60d48d30f3a4aee44),
  (0x49a249cdf91ad5b2af749d2500918b3e59d567ab4119c25991b006af7d, 0x2ab7de481ef78fed5f459ad7a0939cd1510ce3d1deb14406ae2f34572ad2bdbd1af79e8a4aee44),
  (0x24d124e6fd9f046b3462bdcd2a8b32462cf967515b, 0x35219c0eeac60b167389df19c4d37de42babe90d33bdb8fbded894576165efa57af788fecfa0a457b5e13debd20064ca2046d4323570492c3908d61b3319ab93acf4f12c51a4ab397649188ef2577222b5b05d229bc0690e2c49a228a4f011d27084893e60d),
  (0x12691c337ecf8346245d26c94058c2cf92b5be019b1a599f4f7c, 0xd3715c8cf58a1ead77b4149610639be6ba8bc71e3e68d36f34904afa43457c27ebde0091f790ae8aec2c37b45c33e82915ed7844aee44),
  (0x24d26cacfa2b9be019b2c71efaaf9, 0x5d62581eab5e8fed6293177bcbb1),
  (0x9348e0249cdfb3e08d668c78b1b449b248c78e2cfab3b35b, 0x38d357179abe060c8d5c12f9a9083586ccd77a33d62971315c26abde1fde6f877daf526cf5c3396bc7a25e69f4115cab4f785bf57b7a5bdebd299f1328b1aaf034a09d46f0b44668e33bde11e56b60babd0f7deadb1a4aee4449f306ac5b1a9161a8c93445179e71da561cae2b41db5bca0d49e0239a4b185229bc0690e2c)
]
private def learned28 : Array (Nat × Nat) := #[
  (0x25866fd22ef1649b24f928048c79f4d69af4af8, 0x467d77a4222b8e74f9a183cdf0efabe1bf9eb867379a7d04572ad3de16fd5e87bef56d8d),
  (0x9891c68e, 0x3d519a15fac51a6e6b836b15c8cf7de42bd77b4159f41fa4b0831cdf35d35e9da006581dbded318bc71e3e68d36f792360ce643bcd2412be90d15f09faf784974576162bdbd359f1b14d789879ac7a6566ad822b1e92f3ce3b59c516acf1351e358b6b16c6a245706a4f983527084893c04749d446a4d1145161a8c692c6126b0fe9b3a1bc499ae04cef4357a1efbd5b635e29adeb34f4048a6f02b5b05cd21c5868a3f423479f23506a1aada0cd36e3768b61a33dbc8f379e28246b36237766a2cb0d51a184228cd3846774612bb910495a9024869c),
  (0x25b3f566e24fcdfd6762f6d1835a9a4c8d917c, 0x2408d62a984e088a03487338b3360099954065aee470a021351c19240794d606fa916a843ac5bd89d1fb8669634272d031596e8ac5b6d09a03c67342ec),
  (0x67eacdf37f59d35aef8452a26d, 0x9d88b2cb29cd4f52ce17fa6bc3b43582df),
  (0x48e347892449f9bf9af56756b517b, 0x4ec59c16f22cb2ca7353d47382789af5c1809b6b44d5ea0292d541396819342575a306bc1584773ac3866f7909ef79a2117af4f2353819cd0bb0d208766b2d2d4685cd345b5b0090bf6cfa0b159a6e0c66b0fdef4ea0f78c5967b4053e6b1999f06988cebee),
  (0x9891d9bf9adef862f97be, 0x293493ec09a014cd712ea2b852f5cd698093a6bd269856d3691c278612124930d1a412e4d28ca69a6193c58fba6f5a6824c5e526708313cb049e69b748d80836cd46e2b601896b0f52ad4ddc59a6e0b3da02919d7dc68cf4e),
  (0x9891d9bfdf04d6de3b17c, 0x193893a6bc4d50d06b207a2786121ae2b50d69ad48d209746a0d42d5b495a69864d56e0478b04d5ef105d5a9bb84f2c1279a6dd2e6b729ab17e959a4cf59a6e0b3da02919d7dc68cf4e),
  (0x48e347e6fe6b6b9d6ad92e91e6f7d1288146b7e6b4, 0xbe44e56b82b85840136a700ab8704d00520689d93493ec1cd2f792691664722249ad6ab9349a89a697fed36d066ab0d42352b511ec7e26b88683476a489a8c9c8d049446cb3a2796093cd36ea6f1b5f79ac51acd267acd37059ed0148cebee),
  (0x9891d9bfdf04d6de3a4f2, 0x1600a48148051baa934c2b146177924930d1a412e4d28ca13c180b4d255f3bcce2026dad3ce15ecd69772b3815c06a1cd1350791acbd52b7960f15ac6c8ac6e6013967849d35ef14d211262f2933841a779b6a4f2c1279a6dd2ceb5c5ab17e959a4cf59a6e0b3da0289715b6b9adca1256a423c0ce091d23c8cebee3467a73de9a99e2dbc517af53),
  (0x4c48ecdfef826b6f1d, 0x17f2d385f39cd26489e05b404db5a6b2c1a3cd51c09aa1a08d47666b8ad446a0d4134b11daad7fed3409746961213c3d55ab17e8b9adca1262f2933841ab3499eb3841a59a6e0b3da02919d7dc68cf4e),
  (0xb3b8dfb465a3af1835ad67a738d3a, 0xdc7cef300defab0273875d17a1d8),
  (0xb37127e6fe6b71bf68cb475a6c6b5, 0x158117a2a4bdf6e3cd683833bc60279a16d13c2f9b4e3d5cf383f8026dad9cd264d6702b8d7076026a0f259c20d2e73905e2d8644d2c47),
  (0x91c68f124893f37fbe09adc6fd1a44f3, 0x12cd1b01066bc70f6cd09536723ed7bd4919de089bdf5603568e25af4fab59c46b8bd3731ae97ad1ac3f4d58ad45de6341ae12519fc65846ac1a3676131acbd61af05691782d546a0d43c5b0c9aad7fed3409746961211b2ce95adbdd79ac51acd267acd37059ed0148cebee68c203b45ae69739c82d1ab61),
  (0x2471a3f37f59c68c93c84dad36, 0x4341ae2b51735a48d586e68bd508a3506a1e2d864d56bff),
  (0x24d2471a3f37fbe09ada3cda32b9f2790946b7e6b4, 0x59e0277aa3c5b789ef484f17a4175cd61edef3811aac3508d4ad425c1451ae26073bcce2d58a8face6e7b4d3d684d464ead4ddcacd267acd37059ed0148cebee2796093cd36ea2b1b98f14d21),
  (0x4c48ecdfef826b68d2, 0x6b55ef105d6ada4b17ade278b2cf0138b005240a4028dd549a6158a30bbc92498627830146904b934a32b3bcce279c1fc0136d6b4d3d62b3815c6b83b00350e689a83c8d680f46b2f5bade57745637322b9b3624e9af78a69093c3d65739c82d1ab6168b5cd092b52048cb7846824a59a6e0b3da028498bca4ce1062796093cd36e91e0f2848e91e4675f71a33d3a3785a2f1af56),
  (0x2624766ff7c135b, 0x12af35a5dc7bd213d6f2c1ef7805b158ab88ad0cbc5e878da29b2e4d0d0368b3bf09c861a2f05aa026dad78b61956702b84d41e47342ec69a04b9acb4b51a5bd48d0f5cbcd628d66933d669b82cf680a1262f2933841919d7dc68cf4e),
  (0x91c24b347893f37e8b435aad6af7f17d, 0x5bc22d04d0915882d1895d27819ec6694f89ec6419be901bcd71e457289e2f15a4d14d9726868189c8bfc04db5a26a2f4aef5512d726f11a173535cd1068b6df9cd0bb1669b82f78c5967b405233afb9e2da4ab56e3f),
  (0x33ef37e6b539b89d6f3a029, 0x1aceb368b09bc16e9cd835a6b85fe156e47),
  (0x4b67db3f566e24fcdfa2d2b3a6b523645f0d26d18, 0xe34de0b7566d14f35c2f41356d6809bd7c6ada3f79a2d5139681c5e3d3c9a03c67342ec78b692ad5b8fd6b15346b407a),
  (0x68f025b3ed9fab37127e6fd16959d35a91b22f88d3, 0x1a7779a2d53ab2e345e1df9a2dec069043b78b692ad5b8fd6b15346b407a),
  (0x91c24b347892449f9bf45a6f82b3a6b5, 0x3744e88ce4d25ae0136d6cde0b75a6881026a6659ae55134d9c391a58495ded0545a5bc1d72572f345ab9beb185ae6c5c5e35b2335b58d1ab6168b5cd346101d1a1ec248ac41278508c5ebd7af7884f1bc2d17bd3a83c5b495e3558ef78c595ab71fbc631156b153446a70335a03d01217ed9f4162b34dc167b4053e6b1999f06988cebee),
  (0x1238d1f9bfdf01ad1e3179d, 0x6c5ad70426bbda0b1bc2d135a255e6fac608d5834f1a6a646b0633c625689e1278f7a90e6bc04aad5b8962f1c78ad6dee67b4053e6b1999f06988cebee68d5b0c66b6b1a3080e8d0d2d),
  (0x4c48ecdfef80d68f18, 0x43409ab83cd719142506387bc34b145a3d9e3147a4f0c2415907aa34a5c5734e160b415635a54d0ad1fd1a6964eb58d6c8bc16ade6bd8cde0c3624869c23412511ba3b099c20c46cb3a6ac3d1566b09e6b1ebaad4ddc59a6e0b3da02919d7dcd16b9a8cd6d6346101d1a1a5a68cf4e),
  (0x2624766fd169be0, 0x10d06b851e34901489a8c9d26d24e4f26209bd704093a6bda6d2384f0c2479b685a34a5c66f1b5eb9a3cc35a6b5124ab584d076979ae255ad6cd24d14b6f7882e2b4c915ab692b4d30ca2f5bc4f16f643597b123506a1aadb92d587a2acd613cd63d74490d382465bc234125093179499c20cad4ddc59a6e0b3da02919d7dc68cf4e),
  (0x2624766ff7c2f19, 0x309e6b1ea559a6eabde6302d638fd6ada4b17ade2),
  (0x4c48ecdfef85a3317d, 0x291274d79a49f609e1848934c2b4694d709a014c9249866b897515c297934b361a703b0b9ad241262f2933841a7340beb38ddf46c041b66a3715b00c4ad4ddc59a6e0b3da02919d7dc68cf4e2796093cd36ea6b184f59a6ea5ac6b645e0b55e2decd79ad31),
  (0x2624766ff7c26b4, 0x4ab35a350a359f548d5834d7a5995ab63013c2846f787dd17af675ac6b6345ae691a1a5a2465bc2341252b5b7b99ed0148cebee3467a745e0b55e2decd79ad31),
  (0x48e347892449f9bfdf0c5ecd6b7bf, 0x134cb58f51acd613d6734666b95453584ccaef01ad67b626b79c1d9de76235a03d2cd37059ed0148cebee),
  (0x1259a3d9f224fcdfa2d37c2f1835adef91a6b5b, 0x704d6b3d8f342db5bc67813c2172d68e15170332d1a7268de4dcc562ae1168344d14d97245620934340c9e067a27218627b4bc809b6b5ef587559e4cc1350792e6a5d66b184e6b8748acd3751ad01e8e685d8b34dc1),
  (0x48e347893f7c2f7a8cede74d6b17b, 0x8ab8ad0cbc672991a29b2e4d0d03cef45009c8d76f39b50d186eb0136d6cef07fd1a173426a00cadf5332cea0dda2dab935ac2239a1762cd37059ed0148cebee),
  (0x25acdc49fbe18be9ad62f4b1938c934cd275bf, 0x3c98d6ac5c4e088a03487301332a80cb5dc4d47064904af3584eb2459860eb5482334b1a1596e889d1fb84e5a067342ec)
]
private def learned29 : Array (Nat × Nat) := #[
  (0x91c68f127ef862fa6b58bd2c64e32d18, 0x1b5a02635d1350064d6b3dab79ed8272d0334821d9342b491a17340485fb39a1762cd37059ed0148cebee),
  (0x49a48e347892449e8b2df0bc622faf1a7bd4676f3a6b5, 0x42e7bc70613d47aaef35b5a7439f19c8f9269623809b6b73bda08d34aaf13500656fa99a6b59ec6baadd9de0ffd6f19e1a3080eb3ae065ad6a5a341b2da2deda716ba523800312c01d91a5848b167a827849e5e728ce2f1ed646a70335a03d2cd37059ed0148cebee),
  (0x93491c68f124893f37c8b2df0bc622fab5a, 0x1a9df7abb62f9c72bbe6b65de0111ae8e25ab57255bca4e6be234b5e031a6b45488d64ab69a4b89ad29b08d58348d2c2427849e5e728ce2f1ad8b5ae3468b5cd346101d1a1a5a6b2f6e46a0d4355b76ef343dd19a3587bc62cad5b8fde3188aad6dee56a6ee2cd37059ed0148cebee),
  (0x2471a3c492b5b68dde7de3446d46b9adab7cbbe, 0x7126ba6b66ad5c92ef8a55af018d9de8f946b255c6735b56adb6559cdf4),
  (0x91c68f124e6fb7c2f188bead6cd6917a, 0x18cd78b9246b11cb568e24d7430abbcf70ade5274d68a91a692e26b45ba46a0d411ab0691a584826abe06ab6edd669501e312b44f093c17806ade728cef34795158d6156a6ee2cd37059ed0148cebee68c203b5e9a4da2d7348d0d2d),
  (0x68f78c3466b7c8d76bfe7011b66bc, 0x353bef09145f1e41b34a94d5a389),
  (0x4c48ecdf6f85e306b46bdbdee6ba4f3, 0x1a9df7abb62f9c72bbe6b65de0111aebdc91b00044f6691127624e6fa9305653a159a5156ac56a35f11a51a83508d61fa9ac46cb55affcd70e72d34aaf23560d234b09048cb7846824a56b6f7345ae691a1a5ab9ad9567e0dc1b3b0988d96755bca4e59a6e0b3da02919d7dc68cf4e),
  (0x4c48ecdf6f85e306b49bdb5edef735d, 0x13615d36109cad70055c38026d4e0344ec89a00a4d24ea4734bde49a5be11c88926b1c704d26a269a5ffb4db419aac3508d438925c4dd1ae861497410b59a5406ad3c82ef38e44d464f158dcc8be413813967849d35ef14d212787b993cb04ab7949cf34d861256a42cd37059ed014d16b9a468696a3d8fc4d1da928f033824748f233afb88d0494b9ad9567e0dc1b3b0988d967468cf4e),
  (0x13123b37dbe178c45f56b66b4, 0x58d9ae32144d5c1e026c9412831c3c699f8a2d1ec6d43fc46a0d413c3091aad8a08d297105a2528ad2a40d68cf0d5a6e169a15256f33da6b5ee8f781ee6bc15a5e6b5726f1b4f178f718de6942d6b52d735b2ad1ab6168b5cd346101d9f83708d0d2d3676130921a708d96742465bc2341252b53771669b82cf680a47819c123a47919d7dc68cf4e),
  (0x139ddf0ad6cd6f35c, 0x5852d699e2b353455bccf6),
  (0x24d2471a3c49224fcdf22cb7c2f188be9ad66b4d36, 0x3dba3346b179a1ee78c60dbde23659ed0148cebee),
  (0x13123b37c8b2df0bc622fb35a, 0x2c00146ea8a486fc5185de934c2b0272cf093a6bc9254864f0c24469557b4d3ddc4f442e7bc824ace68c81aa2989e5824f34d860136d689a80326b5eec6b407a9cd68b9acbdd56b1ede24c5e526708309196f08d049424ad4859a6e0b3da02919d7dc68cf4e),
  (0x9891d9be4596f86f7cf18, 0x23d44f442e4d2c473de38334d2abda75608bbce3946961245f0d4da2d7344f0d21bef6ca2342ae1e29b999be79f8ac2a02ce106ab35717358f7868a6cb934340c4e46ba026dad35d56ecef07fc4d4018b3a8379ad7bb1cd0bb0d680f46b2f755ac7b7c5e8fb8495a902465bc2341252cd37059ed01424c5e5267083233afb8d19e9d39ad17),
  (0x4c48ecdf22cb7c37be, 0x12b9ae8614d2405226a3275de6d924dad509e55d179cdc49bc67d093a6bda6d2382683b427873e924930d1a52e26b207a46a0d42e69c2c9a4c3c6b4d626ab6edd669500569a80b58e3fbcd1e545637316ada4ad34c328bc6d1bc53611e2def2f36d6e9bd69a093179499c20cad4ddc59a6e0b3da02919d7dc68cf4e),
  (0x166e8b4df0defcd6a26d, 0x1419bd0d2acda29e6bc3b4356dd9),
  (0x2624766f9169be1, 0x6966f555735eb8339b06b009b6b44d5ef6272d03239120134078c8d4e06d165c6359696a34101da31c6919a3585ad33c3c61a58d68956734bd07bc62d2359f55e2da4a156d0e8bd6cf92cb9b6f3554ed7a5993ab6962d5b182b79c1d7bcf7a1256a433e82c448cb7846824a59a6e0ab5b7b99ed01424c5e5267083233afb8d19e9c8b0df0),
  (0x9891d3bfbcebe74d6b5bf, 0x5cf93e1315a7425a24ec4b46961213483749e1278d3439d8bc61109d21166b4bb824c5e52670831d6a6e16b5c0ef16d255ab6b11ad01e9669b82cf680a1390bc809b6b44d4cea73a29359d6c8b3e0d3119d7dc68cf4e),
  (0x4c48edf05e75f3a6b5, 0xb9a68b6ae234065e2f07a315ab07bcf68956f3df5a29b2e4d0d031390bcbc5b49404db5ab56d6213533a9ce8a4cd680f4b34dc167b405093179499c20d3bcdb559d6c8b3e0d3119d7dc68cf4e),
  (0x48e347de84d6cbe0, 0x3191ac956d780a75ab68dab5b7b99ed0148cebee),
  (0x9891dbe07ce9ad22f4f18, 0x319af0e948d6bd06de4731cd13f8d78e1ebdef7f46d25e13e131449d8922b22499ad1ceb4d25c4d694d846ac1a46961256f34489e127979e3d11232de11a0929669b82cf680a5ad703b3e0d3119d7dc68cf4e),
  (0x13123b37dbe0, 0x64711ab2744a163ebbe98d28c11556fb4689e184935ad574694b889ab27eb7960e4d261e15907a9ad3588169c3315ac6c15a648ad5b495a69864f14d8478b7c045e3571a2d73468ed494686969acbdf896499c6f042f4784fb2d6b81d675b2379c8a06ab6edbde3169e318aaf9ab0fcef34c26698aef3466f19a1ec9de6da892b5219f069848e91e1232de11a0928498bca46e8ec26708311b2ce95a9bb8b34dc167b405233afb8d19e9d39ad17),
  (0x9891d9be, 0x6ff45e3dad62c24379a1ee8cd1ac45e8fb9161ef4f78c5978c622a5693a6f79934b58f76ade67b3c5bb2cd680f535e8aa34a369cd6820516849a6b293a4597be6f7be06735a2e68acfd67c1a633e82c5669b82cf680a1262f2933841919d7dc68cf4e),
  (0x9891d79d, 0xadab5ac979ae400acea671165ecb3bcdb5def6989a2b3f59f0698b34dc167b405233afb8d19e9d9bcf82),
  (0x13123a2f7be0, 0xf515ac4644d7200516849b59ac274597b2cd63d74d159fa2465bc2341252cd37059ed01424c5e5267083233afb8d19e9d9bcf82),
  (0x48e347892449f9bf8bde784d6e8b5, 0x1ea2b589a6acd613d6734666b07d535c80134567eacd37059ed0148cebee),
  (0x9891cf18, 0x5514d73d46bbd72b59ac27ace68ccd61ea56b1ed48b2f854685cd345bd9e2f47dc6b407abde7b49acbda33bcec5bdef848bc16a8921a7048cb7846824a59a6e0b3da028498bca4ce1064675f71a33d3b379f0579af83),
  (0x4c48e, 0x126a2cbd95169a11bdef665ab692bc5be1b379f04b34dc167b405233afb8d159fa68cf4e),
  (0x69b8ad173e6b479b4d6f3c28f234a9b5c8dc251, 0x23202aae60241c90ae144492585648e0911364e0a4d1f60da4f406b8981135193a3cb4809e5824d58a8f),
  (0x2669b8ad8568b9f35a3cd849335bcf0a3c8d2a6d7, 0x99b35c3d011ab068da58204f09af1277c411b0b5897051424ad48),
  (0x4cf19df066fcd1e248, 0x119c69283449b2db0949cb1ab09745362c915c2c21c696dc055c38b9adca8de6a781a0bb5e356e868e1fb4790edcdeb8211e0d8ed368c626a100a350a488e06ec4685bc25921d134987856992224c5e526769f12d389c495a90f14d8469a619355b812f7882f17ade256a6ee2cd3720e2d737178da379b685cde36bef35c4ab56d25),
  (0x56cd5805b4dec4928f2348a3d457537c24a9b504de8f9, 0xa1c272a960241c91cdaaac91c122472a970135ad11b0b58e6981a6d49c9),
  (0xad9ef8d5805b1ad337f37b124a3c8d22d5a5cea3d4574d399be1254df2251, 0x2d636a06811b0245ef08b048e5d847b7c589b2704da541c6b8868135193de738989e4c40f36d0b)
]
private def learned30 : Array (Nat × Nat) := #[
  (0x133c677c179c124a3c91ea4f3, 0x322c9201a26b849423664189215fc8d58346f0a9e24700892c90e89a4c3c24c5e526769f12d389c495a90f14d8469a619355b8115a9bb8b9cd5d35903d1ad35aaf7882f17ade25ab692cde36bd22d3e3178da32387060ac83d4569922b34dc8),
  (0x2615b0ad09a8d585cf9ad26f691912491a91ea491, 0x16b1b5121c8d99166905a135c24a12403448d45ec24857f),
  (0xadaf7ef7c6ac02d8d699bf9bd89251e46916ad24e173a8f51289be4574d39, 0x3e3092524f37ae08),
  (0xd3746a0adaf7e0b63681a457c225147c89b49f2d38, 0x4b539b4329af14184e4afc0262e31364391b49ebe6f4688734c0d),
  (0x2678cef8337e68f4792359ab48f5, 0x58415c7c780ab75da6df204f632037b139bde08c04d5a6c8f65d80241c90922af491df1c24e9af2787c6a34a140919f0e2b20f526930f0ad3244498bca4ced3e25a713892b521ef5bf0cf6c3e6ab7022b53771739aba0b4e1635903d2cd3720d9d7d66b4d6abde20bc5eb789e29b089169f134711a91a37a048df149365b69bc6d7af7a81737cbcd79ae258bc6d1ad638fd73479959ac279ac547b4d30c96b5b34b56d25),
  (0x133c677c19bf347a3c91acd5a, 0x1c0405841c2d276a23745c12583f8dec1a09787ad36a16b011a0a48d94606909f536943909b22284901a249010b34b43a34db821ef015097a3fa2472ec4de876d1ed1ac8f2f9126930f093179499da7c4b4e271256a434d30c859da742b4c917bd6fc33db0f8169c2c6cebeb35a6b55ef105e2f5bc4f14d8448b4f8c5e368de6da17378dafbcd712ad5b4948d1bd0246f8a),
  (0x133c677c179c12491a91e535b, 0x27251ecbb06d4f89349423123be3b3bcce26f2bd3479690567373de69b75158dcc15907a934987856992224c5e526769f12d389c495a90f14d8469a6193deb7e19ed87cd56e0456a6ee2e73574d640f46b4d6abde20bc5eb7896ada4ab34dc89bc6d7a45a7c62f1b4668e235),
  (0x4c2b626a1ad973f37b48c9a3c4928d7, 0x64591b0b58d709284900d136a10d91a8af8490dec48cf87),
  (0x2678cef8337e68f, 0x613d669e8a6b1f26d58f92478363a353e508d1bd0246f8a26930f0ad3244498bca4ced3e25a713892b521e29b08d34c326ab7022b53771669b906b4d6a5ce6aedef105e2f5bc5378daf48b4f8de6b8956ada4b178da3),
  (0x133c677c19bf, 0x28412e0a289246f39de69549b4670921bdaf39c4d37ae0846a0439a4a691a6cca468cf959bc6d7de6b8962f1b468d285025a713892b520919f0ed34c3215a648b55b8115a9bb8b34dc85ce6aedef105e2f5bc4b56d25),
  (0x133c677c068e, 0xa952471140921bd91e06248d408734712d233afa4919f0ef14d8425a713ad5b494495a902b4c916ab7025ef105e2f5bc4ad4ddc59a6e43c631563343d99bcf96),
  (0x133c677c08d7, 0x42f37861b11ba3b04dd91a46c2d647861409196f091d52a46829236a10d91a8af8490dec48cf878bc6d192c90ea779b6a2b20f559a6e4134987856992224c5e526769f12d389c495a90d34c3205a70b1b3afacd69ad57bc4178bd6f12d5b495e29b0899a62b78c62ac6687b3379f2c68cf97),
  (0x2678cef80494249, 0x2179bc320c8dc78e46cdae3792be9b49e14d312586bc70f2346f412c90e9e75bcf3bcdb515907a9a33e5d7bda3779ea7f8cf0aca3c1b1d1a9f30d56e0456a6ee3c631563343d9178da323571b1240344d640f46b4d6abde20bc5eb789669b90d3a00b24c147134987856992224c5e526769f12d389d6ada4a24ad4878a6c234d30c9334c579bcf96),
  (0x1312d056cf3c3ce9a45234248, 0x3161270163cd34800d0e884f21bd4790fd9a437bc8f06c24685bc),
  (0x99e33be0, 0x42f37861b11ba3b04dd91846c2d636a243a4592bc921bc869032f1247cc91a37a048df3448e9f648c37a9a38c491e0d8e8d4f983467cbbc63154f34e2519a1eccde7cb1b3afac169c2c6b4d6a6ab7020ac83d5e75bcf7bc41715a648cef36d62f1b4717ade256a6ee12c90e9669b904ced3e25a713ad5b494495a90f14d84),
  (0x45f1a6e91979c0ad856824b3683c688d48f2, 0x27d5a6d9f46d28729bc02d09b22291e4afe69032fbcd5e4123a7d9230deb19a47e),
  (0xf1946a6f8456c24b46b1b41e3446a, 0x1f60d2586f358c2727851e9ae25d6b3541b19abc8cde1e556f1b86f35bb6d5ac505cd6983559b1da6cc80934bcd4787ce45e368da69864ad4ddc48b0c6c5eb789e6dadd37ad34bde6302d5b4945641eab34dc8),
  (0x22f8ad746a2359e3468e, 0xbc8bcd6edc6698f5aac10e6f0bf8),
  (0x2678c8ad8496f1a, 0x7ecd1c6248f205a478363cde33e9aadbb779abc88cd31eb4da318de131047037623759b091b7a0d19f3c468f9d56a6ee12c90e91a50a07167918bd6f13cdb5ba6f5a697bcc60def7cd9349878498bca4ced3e25a713ad5b494495a90f14d8469a6192351bd8d9d84c6b25ef13569b1233e1c5641eab34dc8),
  (0x99e322b612591adab179d, 0xafb1293118ae9b0849d35e02ae1c27800881a0bb491cafe68e1fb29b1b82ef36c89e55d08f205a38c41ade739fa6f19f4f78c5acde698b3db0f9e6dadd37ad3415907ac66b155e31f3e8f06c72373021bc320c964874b34dc8236131011b4a9a6d18c4703761236f41a3021d1a8dec48cf8738b3c8def31837bdf3717ade226930f093179499da7c4b4e275ab692892b521e29b08d34c32),
  (0x4cf1915b092c8d6d58, 0x25d3562fd0570a5f59a6eacde1e55e6be809a8402b9adca2381bb3c680a848dbd08f06c7346043c5e368d6b1c7e24c5e526769f12d389c495a90f14d848de40b1c59e46f798c1bdef9b5ab692c5eb7891a8dec48cf87),
  (0x2678c8ad849646b, 0x4d793c004449cc468f013512943abc69f38a698006f09882381bb11bacd848dbd048e57f34612e13cb0491e5a408d8a729ac613bcd3618570a5ed9a8dcacd506cd6b3db3787955bc6e15cd61ede6b76dab58a0d56fa12467c3bc536122f1b464b4e271256a42b601896b1c7ead4ddc8de40b1c59e46f798c1bdef9b5ab692c5eb7885641eab34dc8),
  (0x91ef19df0bef85684d412591a8492d59, 0x2f78e6826c27250e2391120ae9b0804c5e246c3ec0156eb9b60d7c09072468e23513624323c2f3492585693475247d17f1a4971091cafe936a344796901ae8614da4f408d8a729ac613bcd36197780e26b897515c29782e08e9b351b959aa0d9ad67b66f0f2ab78dc2b9ac3dbcd6edb56b1422f1b46d34c3256c0312d638fd5a9bb8b34dc89bd69a5ef31816ada4a26ad36),
  (0x2678c8ad849779c, 0xfb0db06be46c3fc47d17f1b53e2491df1c6925c447969024da8d1e69b748d8a729ac613ae71cdc570a5f59a6eacef3b1366a373378795378daf8bc6d1ab601896b1c7ead4ddc9bd69a2458634d64bde26ad3634711aae6b729e340548f06c76ab7d189196f08d1f444d261e1262f2933b4f9e29b08d34c3215907abef315d9f5830d1a7fe46868392c90e8969c4e24ad4859a6e42351bd8919f0f1bc816bde6306f7be6d6ada4b17ade2),
  (0x69bab5f7c37be46b5e751f22519bd9b544e86bc, 0x759ef52f2d5a6e127b432d6f33d8e6c6a935a005),
  (0x22f4d375acab5f7c22b6136a358da0691bcea3e44a337b, 0xd2b9de295bce6d92efa77d77830a6bafa51392bf0098b8c4d90e46d27af69b67d2d638fef798c00b4e19ace68ccd638e2b358a2734c0d),
  (0x2678c8ad8496490, 0xb5a01328709b27049e55d0492b5449b12b89c9dc4da52442ba6c235d0c2aef36c8e6d102d36bf7bce6e24de3e98d2508c6f2a4023747611caa5c8d85ac734c0d36a4e4893a6bc055bae8f63be2780088120e4a2f1b46ad4ddc79b6b74deb4d0d9d84c6b25ef13569b3c63e7cd1c46a8f06c76ab7d189196f09a4c3c24c5e526769f3c53611a698642b20f57de62bb3eb061a34ffd1bc816bde63045eb7891a1a0e4b243a25a713892b521669b91bdef9b46a37b1233e1c8d1f44f78c5a67b61f02d3866f35f48b56d25),
  (0x133c6456c24b, 0x38080b08385a4ed446e42b24b4781bd8e412f4ae06d42d6023414b569b848d94606909f534b1bf56f33d9a6d9f49783b67bd3e5cd6b618da50e537805a47b46b3cd34804d91148f257f2477d382d3865ef18b579afa41232de11a3e88d9d84c6b25ef13569b1233e1da69864cf6c3e56a6ee24586362f5bc4f36d6e9bd69a5ef31837bdf36b56d2515907aacd372059da74f14d84),
  (0x992322b6249b5608de46a, 0x2439b50b58d20b422465bc),
  (0x133c6456d79d, 0x37029b57d8ae9b08e3106a25283401570e466b1540d05daf183122381bb1a387ec48d0b8468fa93464a511b36b8d244b06d292249b4c81ae861497410a26a3175de6d911ab8d91e40b579cdc435903d4de33e8d69ac4d56ddbcde698ab53771e6dadd37ad342491bcb4d842c9201a291618dbde6306f7be6e2f5bc44d261e1262f2933b4f9e29b08d34c32478614123aa54491f504b243a25a713ad5b494495a90b34dc8),
  (0x99e322b6, 0x3f1bc2a78db07d8470e0c1232de11a07ecd1c5da4f09af03441a093988cd2589a4f2c1247969024d032de69b7446cc8b12943acd6309cd712ea2b852f25c56dd669ba9b351b99bc3ca9bc6d7de6bea9e34054b9ad3047861414d3045a6c21648ea952491bc9240344491f504d261e15907ac5e368da69864ad80625ac71fab53770964874b34dc81262f2933b4f8969c4e24ad4878a6c24deb4d237902c91618dbde6306f7be6d6ada4b17ade2),
  (0x99e3224a, 0x7e37854f1b60fb08e1c182465bc2340fd9a38bb49e135e068834127311bc680a8d2589a25287547861424d032c8d9916534c1124754a9248de49201a24b243a8de40b2458636f798c117ade29bc6d7b66a3715b00c4b58e3f56a6ee134a9f8498bca4ced3e25a713bc536111e5a404f2c1279a6c312e2b6c495a906b89751592e88ae14bd735a1535acf669a6194d6309eb3541b5bca905ad6cd6f7be6f37879579ad4015a7d5ad5b4962f1b46b34dc8)
]
private def learned31 : Array (Nat × Nat) := #[
  (0x48f78cef85f7cd9c26a4d6c5746ba46b092d1fa249, 0xff08d87d86d451136c1af89b1218d1c46a492c2b478363a4d1f61aadf466925c42346f43562a3c564ba2b34dc83693d034d30c8d184b8936a3446c5394deb4d2f798c0b56d25),
  (0x4cf19, 0x135e4f0011127311a3c04d44a50eaf1a7ce29a6001bc26208e06ec46eb361237d6a3e8bf91b14e448e57f1247d623524a0564ba2d58a8f35c4ba8ae14bc9715b64f2c124796904d6309c9a54fcb9ad0a79a6c3366a372b3541b35acf6cde1e556f2a42f35a802b4fab7de62bb3eb061a34ffc7167918de40b5ef31837bdf3624c5e5468683933b4f8964874ad806256a6ee12d389d6b1c7eb5ad9a59a6e42d5b495a6986517ade28bc6d1bc53610495a9048cf87),
  (0x11e51e4f370168946f7d9bf, 0xc379d6f39de8ae2779b6a4f2316def3750ad054d6b188af1847e8cd61fcd73162b3584f358dba),
  (0x2612589211e42b4, 0x54c56862cb58c45279236bc60c8de718907787ba9cd68be6f3ebc9e189379ac22bde688566b09c49c05935ad869ae62c4d636e8055bae06870579a6900122e00d21bde8f257f2486f212c93e4495a9048cf872342de11da2622f07b868e69d48b44ec5ea6b091c670f16fae),
  (0x8f28bd8adf37cf37, 0xc6478d0152d6aa42379a29bde337bcd61156f33da6bdb1935ad86),
  (0x9348d68f28bd9a4456f9be, 0xaa379a28f1ac64def19bad6833ef358455bccf625a21d4d78baa6b46064b21fb4796903cd3ec5669adef14d22),
  (0x126a3cb37e4b5, 0xc455ac5853c611fab3584eb5a0cf8cd61fd6f33da6b16664b443a9ae48ccd68c0d669adef14d22),
  (0x13092c4908f2, 0x1a217bcfaf9ae62c09380b0055c38f34d20034382a3c87ecd21bde4b2fb3cde7d90ad03d4565f6068c25a59a6b7c5ea6b122d13a68e69d8bc1ee3c53488495a908cebe92467c3bc5beb88d0b78476898),
  (0x24d23891e449f9bf9b05676bc319c59bd6fc05a8b4026b46ef7c2b7, 0xd8b68d514c6f0b44ef4571bde9ea9cd2762ce11789a1088358aa601a44c92caf9cde0c7af1ac6478c622ad687996b9502b587f4),
  (0x47926a5efa6b79e112a80b66b9be0, 0x465739b442b887569d0fb14d1004ef45713bcdb5),
  (0x479479a3595ae6f226a5efa6b75a0cf0895405b35c, 0x3e746f26e5e34130d5a6e1def7db56f33da2b1b98f14e17),
  (0x26125892337e8d656b8ad09a935e, 0x13546c5393c69f39b351b82b852f8de5776f7ac1d735a155bcd579ad7db80aaa384a486f9de6713795e9d67373eb3dc66f34dba9ac613d669e895b00c4d589605ac622bc618f6f79a2119ac3f23b44c23c3ed1a697ac8d27fc2467c3c5e8ad40dc45af16fae8ae6cdc5637322b58d8f14e173785f392c93e4495a9046eb36),
  (0x48f125a3cf37ead737934debc1be1, 0x4d51b14e4d9a8dc15c297ab60189e34f9cb9ad0a5ac622c6f2bba6b59ecf1863dade01ac66b6962b9b36f14e17),
  (0x8f28f3cdf93491acad737934dc9a979c12a80b77c17be, 0x338e77bedab39b9f358c27acd3d13562581e30c7b19adac68c18c1de0de0ef4571158dcc9ad6abd6f2c1e2b58d8f14e17),
  (0x4c24b12466fc56cb37, 0x27ae6f94f8ef064719a63d78c4b03561e889e189359ac27127348cd6373c9ec33b59c02d67b6fc5ef3eeb7bdf72f7a46101554709490def7d0826f2bd3aef6a53cd31626b9f7179ae3c8ac6e6457366c9a4c3d1787f20371169bdaeb22f456af14e1769a5eb1bc2f9d1a4ff84b24f915907aab53770495a90f16fae23759b11da2609a116e24c5e52671b9123b4cd1e1f688cebe968a6bfa34374d1a8dec48cf87),
  (0x26125892337e2b6, 0x6fcb46a8a63785a277a2b8def08f4d636299f051159ab60bde1353e69cea2b1c40f1ad718ae718ace2be96748c6b3c63a7bd0c822cb1b59edb82f14d6f59a7dd93422dc915b42d14d7f4686e991da260498bca4ce372247699a3c3ed119d7d248cf87),
  (0x4c24b12466ff7c0b36, 0x208334719268514cd63628ef4570cf828868d6fcd66ad82f784d4f9a73a8de168c5638822b9c62f1ad7159c57d2cf18e967499cf7a19045963692cb0b99edb82f14d6f1256a4122b685a29afe8d0dd323b44c093179499c6e448ed334787da233afa4919f0f3bcdb5),
  (0x4c8d223891e4d204d0cdf8add66e8b4bdf3decef759d, 0x3ed5a3011f19ac3faef6374d72e2a6bcaae2b2c4901570e012b71449cd2206873527b0cea3d90c4d18f4e4f032367b62cbc631156b0fe95bca0d1256a4233afa4919f0e24c5e5),
  (0x247892c8d6479479893f37fbe059bdefa6b64b437901ac4aa68f, 0xd991a9f744d0dd16ac547934a3285647c6d34bd601570e2348cf15a9bb979a91b),
  (0x4c24b12466ff7c17be, 0x32d2691664927f947b5e4cd68924091bae2b2a8e25c56d80a8799735874b5ac5467b3d39a33efeb7960e2524370341fec56b1b00dc45af14e173785f39bcaf4c965666f34dba9ac613d66bef8ef06f0f784ed3bd15c3de909ef3523624ad4878b7d7234374c8dd66c47689834768111a16f0498bca4ce372247699a3c3ed119d7d22b4fbc4592c6acd3ef4915b4248cf87),
  (0x4c24b238acdef7f35b, 0x7fc4695eb0aca9c1a69b9f59c02d8ac6e645e8ad5e29c2e6f0be7259599892b520919f0ef16fae),
  (0x4c24b12466ff7c02b4, 0x9eb9be53e3bc18c577b529a31b5979ae3c9ae688457366e334c7b1787f28bd15abc5385da697ac6f0be72686e8a349ff09649f224ad4878b7d711da260498bca4ce372247699a3c3ed119d7d248cf8778c622ad61fd2b3584f358fc1bde7e02cd3ef48dd66c2b4fbc),
  (0x3c611a469059bdefc56a6f2, 0x70e00aae28d18a580683fd9ae688345b6fc0dc45b17a2b5),
  (0x26125892337fbe0, 0xd6759b2efcde0b746ada3f79a2d58bc6b633e3545a2ce52d1808f8bd688466b0fe6b92324b2be73787e18acbf096b0fe959ac279ac7e0def3f01669f7a24ad4878b7d7234374c919f0e46eb3634768123c3ed08d0b782b4fbc),
  (0x2612591c77c37bf, 0x32726bc5d44b2be74592c69bc0ad5669d1f17ad9f1256a4122b684919f0ef16fae),
  (0x4c24bcdfef8496ab37, 0x11786b05beb384ecacd613ce6a7aa6b166735e2ea4592c6892b520915b4248cf87),
  (0x1234496d17cdfef859f6b36, 0x2d822b1c4159a11e59c57d4d636291658daf14d6f),
  (0x123c4968f3cdfef85b38f1d, 0x5390ae14bd1b026ab9adca),
  (0x13092c4919bf, 0x5eb2348cf1a69c6668c8d1acf4dcb46b4a2378f9cf1afc89ac613b66a372b34fe8ad80625ac622c563731e30c7af14e173785f392cbf195a9bb8b34fc767c6a8b46023e335b4bbdefc415a7de122b685a29afe8d0dd32467c391a16f08dd66c8f0fb4),
  (0x9351a446b23c893f37dbe137945ec0d71bf, 0x26e89702e64ba08546c362aef35b5b347ecb9a7da68c18c2ce0ee49a1ba27787ba1592abde6b08a33843c02ae1c9ad5273c63154d191a24b22eaade577466a2e5a35a5135ed149cd68bc57366d669adef14e17),
  (0x247892c92139ddf081c566f59d5aeacedef62b5, 0x3fc924a22cde57a6934b7c79a6c323daf266b59ec048dd7ade5484d627400544c02b40f5),
  (0x123c4968f3df0ab5de3b5bf, 0x6f646a04c0ad2a41ab4dc2b5ac64)
]
private def learned32 : Array (Nat × Nat) := #[
  (0x123c496479479893cde559d9aede7977cd37, 0x1298778318cef455b4635b633843cf189602686f4a351041ab0ed959cd1926953f56fb8a5ab5447358e388ad6362b53771669adef14e17),
  (0x48f12591ac8f28f31279bca2ff59d9aede78968bbe, 0x17ac8d233c69a7e69a314b1a2dc728d0dd3),
  (0x247892c8d7be18bfacf49688d5, 0x2c11a2ca593bc9d469d4e69a30cf0564ff88d0dd3),
  (0x48f12591e49219bedf081c62f6b37acead766ba2557bdaefe6b4d19, 0x234c574d84534a320155471de1ee8565f9779ad5c59c6efce6b45cde57a6f34d86),
  (0x2612589237c26f2, 0x10f3c6315633915719a44acef4a65e69ee8ef14645348d315d36100ab870d18a58d16fd0adf714cd638e1a697ac8d2fcf5de7e712c8c0def0b4179c1bb12921b9bcaf4de69b0d35acf6ade7e62ceb5c56b58c8f1a7ce8de7e52b53772b34a800683fd59a6b7c56b1b22b1b991787f28be37d81b88b4ded758f14e171256a4234374c8ed13068ed022342de093179499c6e448ed334787da233afa4919f0f9bcfc98bd1f75ef3f148dd66cf16fae),
  (0x2612589237c335d, 0x3182680821de1ee86694f979a544ade246b4636022b5aa6b3a4637bc29ca2cb1b59edb82f14d6f59a181922b685a29afe8d0dd323b44c093179499c6e448ed334787da233afa4919f0f19a35878c6d4ace02089657ce6f0fd123759b4e6b45c495a919bcfc9),
  (0x48f125ef866b8b36, 0x17222bdba4fbca5b59f202b3eb3ed1658daf14d6f2456d0a33afa5a29afe8d0dd3),
  (0x13092c491be1, 0x10e6034b170196c40d688400996384d031867b6dc9de1ee9ef03dd79ac228bc1c334638d1a2da96d1a7fe5ad067c6f34506684784b443a9af1752cd3f4eb799ed35afd28cd1ac3c636a56701044b2be73787e8c5e8fbaf79f8a24ad4878b7d7234374c8dd66c4768981262f29338dc891da668f0fb44675f49233e1e735a2f9bcfc9),
  (0x13092c49117a, 0x37606ac0ce03485326826380ab75da35b16048ada8de168ad704a6bbd8dc8f8b3b78d6b892d10ea6b92328b258d59d2670ac93e5669ac04b2be768b1c31bc1fc8495a9048ada178b7d7234374c8dd66c4783611262f29338dc891da668f0fb44675f49233e1e779b6b79a3373cd3893e6ac3f7bdfa99bcfc9),
  (0x8d6471df04d74d1e4b4, 0x2c1eb79aaf15ac6c69a5eb3c5385d1a46786f0be7),
  (0x98496248, 0x14e5ef0a88cf6dc178a6b7c56b54d668606b3a4ce2597eb1a314b1a2dab935ac228bc7eade68cde779b6bbdefd4cde7e491bacd88d0b7824ad484675f4b4535fd1a1ba648cf87),
  (0x13092f7c0b36, 0xd521360bc1b39cd804c0da46c68109a1b28cd1c64d683786d474b9ac6c523e0b4d9f0510f9a73a5ac2b13561e8b37866f59ab60bcd2a245638822b9c6315ad530245e49a38fc491da66468de856a71f2ce2be9678c74b3a4ce47b218bde14e51e1a4468c52c6ab5ffa2cb1b496585ccf6dc178a6b7b45b581a69a8a24ad482456d0a33afa44d5a6cd14d7f4686e99233e1c48dfaf3bcdb5),
  (0x48f125acde6bb5bf, 0x3fe234af58564492d34d57),
  (0x26125acdcd68bbf8aecd6da30f16, 0x1f18acb790055a7a490da623657ca4526a8da16726ba5eb02364d91ab0691e1a444f0d2168a6bf9a404748d1bd068c52c1237eba458abd1a1ba648cf87),
  (0x98496b379aebdf49e68f3379e6fd9f22b5, 0x1a7a046c9b23660811a37a0da472268cbf869a5eb2349e0c4d85c6d381f70130814e6ac54054a9c246fd73676131ac80304d5a6cb3841a9ac613d66a836b79fb248cf87),
  (0x26125acde6babbf8aebdf62fb9bf, 0x4aa924b0ad270d889347d847b1f89a4b0de735bbc468de869c4cd0ae1610d197f0d34bd60156b2a349ff0565fb66b88685cd69233db0d1a2dfb5358c27acd506891bf5eb79fb24f0d210786db9bc385cd1da928f0d2278a6361ac80304d5a6c48cf87),
  (0x13092f7c135d, 0x1bc8490da61592a724526a8055a7a69011d02364d91a37a0d18a589162af23657cb45b572f3466e6d0b398bc1e8e6f3f70d74bd646ac1a47869113c34862f482ef14c6c7bd213de7b44a2b560f7bce0eade7ecaef0c50d64018b3a83778b7d709ab4d9a29afe8d0dd32467c3891bf5e779b6ab34fd8),
  (0x48f125ab5eb7ef16016a45d9f28f9349de7337ef7d, 0x1e8ab356c0d582308ac1b9a351bd8d710d02b41e67bc276ae6b0e96b58a826ad36),
  (0x2b5c9248f9349de7337e6b646b2f826c159d, 0x12ed230e34b58a058cd6cf66fa405ef0460d587a2),
  (0x123c496249df02cde6b8f1624900b5a6e46d23533e51f2d18, 0x928b9c02335c1b9ace106a2b16c1358c27acd7efcd7b7097bce1e6bcb4246a320c5720ccd6918ed5c7e6aef6a52d726f2739a5335cd10bde213bdebf7b37866f79ac2234808ec5e0e1a2f4e529162af4686e9ab53772b799ec914da6),
  (0x247892c493be056bd6fde2c49201691b59f28f968cde722f6693, 0xb60acd3d14560dcdab0f0c6b849446a37b2e735745699feb569fc48b0f2c5eb6fef7884ef7afde48a6d366f0cdcd68d42b58d6c),
  (0xf1812589277c002d2369a5523ad1d9add679a7717c, 0x615924a555268fb09387b535c24a4e73648570232b9ce41cef6e3c6f0b46f7d580f1a09a),
  (0x78c092c4da249df04d7005ad372369a55a339bf48ca475a3b35b, 0x1f60d710d09349745cd69245ebf89a7133559cdcf),
  (0x4c24bdf03c5856979c, 0x37b2351e18568fe8d587a2acd613cd63f8da3466891a29f48b08e9a43f856b1ad99bc3378bc16abc5beb91a1ba6ad4ddcade67b1a4b0dda2dfc08f63f13476a4b3d86749ecd2224ec492671b9123b4cd1e1a448cebe92346f41a32fe0de1c2e46ac1a3592f789ab4d89e1a42d34bd64693fe00ab5941e1b6e490de49ad7eeacd3f6048dfae48cf87),
  (0x24b136ef8005ad3767d9a56f3af1a48eb475a379bf, 0x5aa124ab5926d2553782dd49a1990ad2a04d68ccb35cd4a5ae6c5d77b4163785a39beb1878d563c66b6b16adc4af9ac66),
  (0x48f12589277c0ad79ae00b5a6e46d27d91a99f669547dde75e34692, 0xe1ebde10d35e00fb56a2392756808d46f624956b0ad07992696beb5ae347cd587c6687b3379fcad1814268d19a2460cbd23453e26ad364686e9cef36d6b799ed5bed1a),
  (0x4962499dfcd7005a46d27db3ecd2a8fbbd0a464d26f9d, 0x1c3cd7803ebded1b49d5a02d5a7f09255ac6b4a6c15a0f324d2d7d6b5c0f5bccf6),
  (0x26125ef81e2c2b4, 0x34223615d1b59170da0dc491871a68c047c66b0fda35b16b785fc9ae4de2d7231cd6cc386b49fc8de168b5e02546ada3eb56e2578d563e6f2c3df35fce690fe648b257de78f45e30d2d178c227bc2a25e6bf915adbdc8f858134961bb3e03899ec33a468de827c26293d9a44d1da9246ac1a3465fc34d2f58055aca24ec493592f792437911a4ff8f16fae13569b234374c48dfaf3bcdb556a6ee2cd3f622b5bfb35afdd27869083c36dcde1c2e4ce372247699a3c348919d7d248cf87),
  (0x11682b5016cd7af3b9bf, 0xe32cdaeee6f05ba156e47),
  (0x123c4da24959ba2d11e649023534dd678f9d, 0x3548d9d05026c17823655b8099954da58726b2d4902456d1a396051f1676cf8d91),
  (0x48f136892566e8f324811a9a6ecf8, 0x3548d9ce6c26c17823655b8099954da58726b2d490245e49a38fc51ec8628cebe9),
  (0x98497be078b11a9a6e6b5, 0xc960157f4de68b562f1ad8d167298bd6885ef109f37961eb585ba7bd6213e6bfaab3584eb3a6759ae17a4d603c8d680f4f16fae4686e9cef36d5164b1a48ada11597f433dbfac91da668f0d2259a7ec091bf5c4d5a6c48cf87)
]
private def learned33 : Array (Nat × Nat) := #[
  (0x8d2124acde6b82b5347b4dc8db1bf5ac11b84de6d578d66fd67979d, 0x16ecd72ce26f05f75ded0569b0aba34a5c737d6306b48c78cd6c02d7362da30744d1a2ba3681adb458e186ada3f178c22),
  (0x2349e2cd37bdf91b84ded18, 0x20cebbda9515c6289ae6881b42be62f4e52d14d7f),
  (0x98497be015a9a3da6e46d7be01288dc26f36abc69a339bf, 0x59c4d73242bbda0a8d2971cdf58c1ad231e335b58b5cd8b68c1d13468ae896499c6d035b59d7f68d5b47ef345ab178d6c5ac3fa092b5211a1ba648cf871237ebcef36d66b5fbb1bc2d178d3533c5beb96ad9ff7bc42715a07aacd3f62b3584f3586bd),
  (0x13092f7c0f1623534ddef802c, 0x85025a067a3493a16b5c0ef9ab0fcde7f7b45bfb9e312f7158d559ac35eb4ea430da582026c2e323669e8098408091bae24ad4813569b234374e779b6b5bccf69ad7ee8acbfa0d194a0046c9b59a7ec1b3b0988d58344f0d2167c56423e1604d1da926b2fec478691233afa4919f0f7bc427),
  (0x98497be078b11a9a6ef7c, 0x5ab79afe98bc6b666f2c3da2ce52b58b0a7cd7f545eb442b3584eb5a1e659d0e4cd72e2a6b07c602aff0bde213bc5beb84d5a6c8d0dd31237ebcef36d5164b1a48ada12467c3d6f33da6b5fba48ed334786910ad03d4565fd0b34fd8),
  (0x4c24bdf03c588d4d37, 0x12186d2c10136171b4ea7b08d9a7a02610246942800a879896819eb5ac547bd7f8a3d8fc4d1da926cec263597f633dbfac495a9026ad362467c3891bf5e779b6b5bccf69ad7ee93c348491da662b40f51597f4011b26d1e1a44b34fd8),
  (0x1e30d3668cc672bc135a, 0xd05bcd16ae6fac622f164ef18c1b),
  (0x3c6166f35c15ab4d9a751bf2375efcd6cd19, 0x6e3e779b7eb394e0b3841a9ac7f9d77ace2334f0335c4089ce1d73460e89a345757beac03684fbc5eb6fd6ad9fe2b40f5),
  (0x26d4692cdde2c2b501411baf7ed18, 0xc5026c2e38ae4199b3b09abbd6706b22f49ae6881b42be62f4e52d14d7f),
  (0x4da24959b93ccd6f35f, 0x60d11aa31cd645e8b5c9bc),
  (0xf1812493cc0519bf68c9adcda66b4, 0x16ade6b47e2f1ad835635b5ac35089b0b8c8d58346cec26),
  (0x4c24bdf03c588d402c, 0x2d58bc593de6b25a6b01e46b2ff736815d34690226b9fec6b4ff468b7fadef109f37961ef7a9577cd1ceb3d90c59f15908f6bc947c56d11b34f404c204048dd74675f4bc5beb84d5a6c8d0dd31237eba2c9634915b424f0d212476998acbfa008d9368f0d2259a7ec34e1e0d1a57ac48cf878de168bc6b0a5a69fe535afdd),
  (0x91e26d124acdd1688f324811a9678f9d, 0x3548d9d05026c17823670f80999548d4e066b2d4902456d1a396051f1676cf8d91),
  (0x26125ef81e2c46a, 0x1aa46ce7361360bc11b387c04ccaa46a7033596a48122f24d1c7e28f643167b62a3de909ef79a2117a72968b6b645e0b56f35fd39bcb0f7cd7fcad6054eb3584eb5a1e659d0e4cd72e2a6b07c602aff84675f4bc5beb84d5a6c8d0dd31237ebcef36d5164b1a48ada12467c3d6f33da6b5fba48ed334786910ad03d4565fd0b34fd8),
  (0x1be059b8ad5a3a02d, 0xd8b8de168ad72a05e35ae35dec6e59d0e4cd72e2a779b6a2b40f5),
  (0x26125ef81e2d35f, 0x46b6ac1b356729c23785a28d40879ac7f9c669e05e35852d56bff69a14cd77ace1e2df5cb34fd89ad7ee8acbfa11a57f06f0e1768d468b461cc9a2ca5868cde82347fd091bf5d1a1ba648cf87),
  (0x2646ab4766bd1bf, 0x2140968252d344085ae6c5892b520919f0f5dec6e),
  (0x13092f7c0f16, 0x156e6d28e969a614bde9a99e345a31bcffd9ae7fe1bd946408da7a02affb69d43b346a3451a57f08bc35c3466f411b09888d1ff42b2fe834569b91bafc8de1c2ef16fae4686e9891bf5e779b6a8b258d59a7ec122b684919f0f35afdd),
  (0x4c24bdf034759f26f249be6fd6b62b5, 0x7f82493fccd6309cde57a6048dd7acd3fa3cd323c055ff62b40f52467c3acd3f600dc45af16fae),
  (0x98497be068edef91a868e, 0x1e8ab3584ed5863e9ac6dd2353285e697a64f0a9e3791e391c3830565ffeb58d6ccde72fa4d31362f0fe446e61b47834e9a4a691a2ca586f0bf834712d33d9e9c8d0b0624ad484675f4bc5beb91a1ba648cf871237ebab53771669fb135afdd),
  (0x48f12589255af5bf5ae91bf37e918248c670d262b4, 0x3d5b561e88da85ad59ac2715a0f34d636e8055baef34d200245c02461c691e4afe490de4),
  (0x4c24bdf04d7a37c6f2, 0x58591c932d1e5a4073446679a6dd1a5a5226b184e046d3dacd3fa00abfec5681ea2b30015ac622bc611f8d2023b19ac3f0471bf9238ce122d13b9bc3374786a4de6b0888d91d868e51a8bc3f911b986d5a9bb8b34fd835933aaceb5c6779b6a26ad3626769f3c53ff92f53fe468de8346800234a14096819eb5ac641256a456f33d9a6985335afddbde68845e8269e345a2f16fae68d3ff234374c919f0e246fd7),
  (0xf18124cd712fa46a0164d6cda88f2, 0x9967344662395859a5a52008da7a46c0910471bf9238ce11e5a40f34dba),
  (0x26125ef81a6e97d23500b04df35b, 0x18204f059e23669e813957c08d93648ed334788019b49af5e2df5c246fd759a7ec4d6bf74091bae48cf87),
  (0x26125ef81efa8d423500b04de8f3, 0x12186d2c1069d4f613c16788d9a7a8f6bc90272af811b26c91da66f16fae9de6daacd3f60091bae48cf87),
  (0x4c24bdf04d7a37c2b5, 0x3115e3095cb587f48cd61fe6f0cdef358451783dc478802d66b09e6b200826c2e301308100abfec5681eab34fd87bd3531b3b098d64ceab3ad719de6da89ab4d92f53fe468de8346800234a14096819eb5ac641256a456f33d9a6985335afddbde68845e8269e345a2f16fae68d3ff234374c919f0e246fd7),
  (0x3c60497be056bcd726bcf1d3681bcc5688f2, 0x2d68da8f560b41566ac3d12d63116b3584e91871a78c2574d636ea33587ef34d2001347ee6f0cdd1e4afe26c88a0245c05e6b088d2134248e33848b44ec5e0f70921bc826ec36),
  (0x2b5e6bcf1d479a35ab3b9bf, 0x4b03c612b9ab0f4519ac3f),
  (0x4c24bdf034dc8d42b447d80b4dad9be, 0x3f989f098a69048734961b893b1248d5c3e9164af27849e11b0ff1e318ab178c226ab6edc6687b2f3466ef16fae1237ebab53771669fb135afdd2486f233e2b2119d7d248cf87),
  (0x98497be09af46f805a029, 0x26bc49c0524f0c372796091a49f61e69b75358c27acd80466f4024da97466bc50635c58d89a3539735b948f858149a459a3d8fc4d1da92468de8346800234a14096819e24ad4869a614def34422f4134d1a7fe4686e9891bf5def4d4cbde10d6ad04c2351bd85683ccb5ac64ade67b23c401c56600c6f10023676131ac99d5675ae33bcdb513569b1233e1de345a2f16fae56a6ee2cd3f62b7da3535afdd),
  (0xf18136ab5e6bcf1d23523cd26e02d46b1cdc0519bf, 0x2cf13c30dc09d6b84f2c123493ec09c8be5e69b75358c27acd8040ae1610d710d0b9adca),
  (0x4c24bdf04d7a37c26f, 0xc1027849e11b13ae2f18446d5009bcd19be6f402c04e014734bde23919835682609255ac8d46f615a0f31b4a43005600a8f858149a459b4ea7b11ec7e268ed494788038acc018de20046cec2656a6ee2cd3f60d64ceab3ad719de6da89ab4d88d1bd068d000bde68845e8269a34ffc8d0dd31237ebbde9a99e2df5c8d285025a067ad6b190495a915bccf62467c3b4d30a5e345a335afdd)
]
private def learned34 : Array (Nat × Nat) := #[
  (0x26125ef826bd1be, 0x40280542040262e31368061b3b098d64ceab3ad7178d16889ab4d8919f0f3bcdb5),
  (0x4c24bdf000b4d68cfb15a11a91f79be, 0x7f31a43f9c9f098a692c3712762491ab06922c95e4f093cbcf1e8bc631562f1844f9ab0f8cd0f65e68cdde2df5c246fd79de6daab53771669fb135afdd2486f234d2f591a4ff848cf87),
  (0x26125ef8237e26e016b3ec924d3723523ef37ed1b2369a549f779d, 0x1b88da02ecb785fc68d6c5ad7231cd693f8690fe635b30e24592bde312b4b56e251ab68fc5e3088919f0ef16fae1237ebab53771669fb135afdd),
  (0x98497be0016b4df37e46d8bd9b54d26919, 0x1f75ef35762f5a48b9c4945cd1d99ae1e826b184f59a7a26ac3c32351bd85683ccb5ad9a5ab4fe1ad1a856b1ad8d162af78b7d7234374c919f0e246fd756a6ee2cd3f62b799ed35afdd),
  (0x247892d5af35c01680a59f28f9cdfbe70d2af7d, 0x7a26ac118566b09d1a8ded3587d835c58d8ad0799ef0ea09348b35cd61d2d6b1504d5a6d5bccf6),
  (0x26125ef826bc02d69be6fc8da6958bdb46523291d, 0xf0cd587a246a37b566b09c569503358fe35ae6c5b468cd1e2df5c26ad364686e99233e1c48dfaead4ddc59a7ec4d6bf76bbd8dd1bd00d),
  (0x26125ef826bc26e01680a45684f3, 0x10103696899a40a7c5e10a491b01248b0f2b459ca62f5a217bc4277bd808c5e0b56f3601e4f84c534961b893b1248d5834ad4ddc9ad7eec6f40359ed1e4490de469a5eb23d8fc5f358ccd1808f8cd61fe6f40391f0b0268ed4947819c123a2288d1bd068cbf84693fe1bc11804dd234f16fae1237ebb3e1ac0d9d84c6b265513569b2cd3f611a1ba648cf87),
  (0x13092f7c135e13700b40522b4, 0x10d6ad4c1a4584757bca0c8d46f63486eb1af1e145683cc69301169d4f62d6b150da5b86f7a97912831c5ef34409ec67a5168f68bd50893c404df358cd9bd00e47b1f8a3e16048d1bd068cbf84693fe091bf5e779b6aad4ddcade67b56fb46a6b5fbacf68f267c3581bc11804dd23468ed4947819c123a228d9d84cf16fae35932a89ab4d8919f0eb34fd8),
  (0x98497be09af09b805a029, 0xd6c8bc16ab459ca6f35fd317ad105ac18566f2c3ef7884f59cd197cd6c8bdeb1096b95033583e359d0e48ad03d4566028cf86b067b4791b3b098d64caaf16fae13569b234374e779b6a8b258d59a7ec122b684919f0f5dec6e),
  (0x4c24bdf04d7805a04a15aacf16b59bf, 0x6213de909d9ec8637bcd1047b5e4c5e9ca491da66d16d6c47823f45e0b5633587f79afe94675f4bc5beb91a1ba68b258d59a7ec122b684919f0ef18c45),
  (0x4c24bdf04d784dc02d, 0xd3324756d23c0f711f1677178c227cd587de68cdf37a02cb5830aace68cad71995674ceb3580f21592f79ad2facd6584c6ce2e30240bc009c055e2df5c26ad369de6daa2c9635669fb048ada12467c3cd6bf75e29ffd5dec6e),
  (0x4c24bdf04d784dd79d, 0x34cd1e07b848ec968bc6113c5beb9164b1ab34fd82456d0cd6bf74d6584c6ce2e301308100ac05c4d5a6c48cf87),
  (0x26125ef826bc26e, 0x10c59ed8a88f6bc97bd213923b4cef79a208f047e8bd394c66b0fda2dad99bc3378bc16ade6c061e3188ab5830a5ad2b6d6734656b8ccab3a6759ac0791ad2facd6584c6ce2e3013081012375c05602e8cebe978b7d709ab4d91a1ba648cf879de6daacd3f61e29ffd5dec6e),
  (0x4c24bdf04d780586b5, 0xb56f3592d178d6c247699b459ca51e08fd17ad108cd61fdef109f37961ef18c457bd6213e6b6456b0614cf673667c41456734648d9c3eb5c66559d33acd603c88d4e066b407a78b7d709ab4d91a1ba6246fd79de6daa2c9635669fb048ada12467c3d77b1b8d9daa426d019),
  (0x98496b3701623ccda4d1c, 0x64d811b4f48d1bd046c2ba346468a34374c919f0e246fd7),
  (0x98497be09af00b11e646f, 0xd108bd15adef4000de17f068cde84697fe91a321da36036046d3d36870d091bf5d669fb11bd00d23560d13c167809cabe48ed330246eb9233e1de2df5c6b301a),
  (0x26fcdf9b556b6d37, 0x3fa566b09c5690e53586bd),
  (0x98497be09af66fe2f6cf92371b54d6cd19, 0x1fe97bc42769c3c18ac9ff1ef52ae8d2bd669a80ead635b0919f0ef16fae59a7ec4d6bf7637a01a26d019),
  (0x4c24bdf04d7b37f17b67c91b8daa6b6, 0x12aed3501d7bd213ad6043af79a206d0af98bd394b45c07a6b5fba26d01968c047c66b0fd1a1ba648cf87),
  (0x13092f7c135e01666fe2f68f3, 0xd108bd394def109da2dad8f7ac545ac350ad6aa30d6a03e6d2c1023680e11ab0699ec8624f059e47b5e4813957c91da668cebe978b7d7234374c48dfaf5bccf69ad7ee812375c919f0e6b301a),
  (0x98497be09af00b337e8f2, 0x2520d2cb0c046d3d36870d11b1cd9a34810cf695769a35e9b4c00e6b184f59a7f415a07aa5ea7fdef484e2b2de42346f42d63116f79a20490b8034612d3c611fa2f535891689d34734ea33afa5e2df5c246fd759a7ec4d6bf7637a01a6ced5213680c812375c919f0f19ac3f),
  (0x4c24bdf04d780599bf, 0x1021a36036d34fef3681ad8acb594da582046ac1a1ab68fbdea438d194a0d1638607809813c24f1e312b579a2d523413145e40808da0388f10217cd1ecc66b0fd19d7d2f16fae4686e9acd3f61e35a9f1bd00d13680c812375c919f0e6b301a),
  (0x26125ef826bc02c, 0x12e26b4a6c46927434d0e756b5c0e68ca5069d48633e20a08d04c48f8ada36960811ab0688da03848ed3327849e23c0f722f1844f9ab0fbcd19be6f4088d66034048dd74675f49233e1de2df5c246fd79de6dacd6bf74d9daa426d019),
  (0x26b826f016b3ecdaaf9d, 0x87215a0f334d0e756b5c0f5bccf6),
  (0x78c09b77c08b49ae4d7a37e26f01691b849f17a, 0x6c5ad72a05a345742b4ca83686becde0b756adc4a2b2fe9cde587be6c090da58204f093cbcd16ad77b1b99f10506ced52),
  (0x166e26f016e6fda366d3, 0x154d59ac2701a429cd60f8c6b153a2b2d7d),
  (0x8d0125ab5cd1e6f38bde6fd6b68d415b1248d6827078d894cd7559d, 0x32241682acd587a2),
  (0x26125ef826bc46e, 0x1f8a3dc044d1d87269202947819c09a353891cafe026b5c27960923cb4804e45f2f34dba9ac613d66c09c570b086b886812831c1cd2f79735a60f18a3d28b47b013967849d35ef7a4279bd69a11c8891a6d4604f0c10bde66793498784dd86c6b25ef2486f21b4c0745695022b2ffb69a2042d7362d1a5ffab58d6c68d15d345abe4da204cd1808f7cd633466b0ff37866f79ac228bc8129bc186cd194a024c5e567b39b33e20a08dc3804682622673e8a33afa5e2df5c26ad364686e9ab53771164b1ab34fd82456d09233e1e6b5fbb5dec6e8de8069b3b5484da03202b023),
  (0x4c24b9ae1aea6b759e15d1a3d1f24f2, 0xbe44e56b8734bde0136a711c8cc04d00524927f83493ec24d22cdef52f37bccd027b19e813967849d35ef16fae2796093cd36e88d1bd0246fd7),
  (0x98497be09af0ad1a3b35b, 0x79522c90f17ad106ab7021a40a7ef7884e91a3327bd459a4d1f60d2586e4f102947b1f891a37a0d197f068ec3937830da3c0ce057023246e3c72472bfe7799c4de57a68f2d20ace6e7bcd36e9e2df5cad4ddc59a7ec4d6bf762b1b98f14ffe2486f21b499b9a697ac8d27fc2467c39ae1251739c8246ae1f36a16b0ad2a056b9b171bd00daef63700ac08c8da050246fd7),
  (0x13092f7c135ecdfc5ec568d1d, 0x4748d1bd06907ab48b3c31a318f9ab0f4559ac279ac8151b50b591a8dec2b4a815ae6c59233e1c48dfaead4ddc59a7ec577b1ba37a01a02b0232368142461c68921bc919ac3f),
  (0x247892c493be059bd6fe6bc02d237e6fe2f6d3748d91a8d2759d, 0x18a8f7a42767b7f5def344091da6717a72947823f345b5b1e3188ab587f45ad0f30ad0b58da8f56d587a213569b234374d5a9bb919ac3f)
]
private def learned35 : Array (Nat × Nat) := #[
  (0x98497be09af66fe2f62b4, 0x759ef484e8f63f1bde6881a3b0e62f43ca8f033848b24392395fcda81ec8d43664796903562a3de69b75358c27acd8161a40a7daad8a0468de848d19a3569480d191a2d1b02b48c38d34d2f58da4cdc490de44693fe3c5beb9a29afe8d0dd32467c3891bf5d669fb15bccf69ad7ee80ac08c8da05119ac3f),
  (0x4c24bdf04d7b37f17b, 0x31519ec862f7a42747b1f8def3440d1da9317a72947823f345b5b1e3188a468de85ac585566b09cd191a2b5a1e69ac1f1b46bfec5681ea2b302d4675f4a34374c919f0f5bccf69ad7ee80ac08cd64e0646ae1f236814091bf5d669fb119ac3f),
  (0x26125ef826bd9bf, 0x1fcc692c3734822e11a37a1af012a91871a3465fc34d2f589f098aad6c6b36b1a112437911a4ff88f82d3127624abd96fc6ada3e2b2fe924769993c24f1e312b4f78566bcd16a9bc1fc91e07b917902e67c6a8be68f65a3011f19ac3f257722092b521e2df5c8d0dd31237ebab53771164b1ab34fd82456d09233e1e6b5fbaf1ad4f8de80680ac08c8d5c3e46d028),
  (0x26125ef826bc46a, 0x201ccf8ac81590e4a3e1605675ff28cebe913569b4ef36d5164b1a48ada12467c380ac08df3561e48ed333476a4a3c0f722f184579a337cde817cd6bf75e2df5c6b270323570f91b40a048dfaeb34fd8),
  (0x13092f7c135e, 0x3ff5a351a28d2bf83466f411a40c0de0fe5178c22bcd19be6f40be37a01af16fae4686e99233e1c48dfaf35afdd),
  (0x247892f7c0ad79ae4d7cd1d9be, 0x6416ae3f3235021da68f02d56ddb8cd0f65e68cdda30e648d0dd3),
  (0x1e3024959bcd726be8b6235e6fe33979d, 0x65fd77b41517c4099beb183451483c625696adc4b178c22),
  (0x247892f7c0b379ae1a3a2f6d36, 0x46b6ac1b356729c23785a28d40871593fe4d62c9de35852d56bff4695eb346a345a2ca588d0dd3),
  (0x13092f7c046b, 0xdbf8bd15adef4000de17f08d229969a81a45e0b56f3606719adaccde81934594b1a30e64d1a8d13466f43c5beb91a1ba6246fd756a6ee4d6bf751696f0b5c9bc9ae818acd3f60915b4248cf87),
  (0x26125ef8337ed3768ead6d2fa2b5, 0x200826c2e39ac613809840ab34fe802affb15a07a9b3b098d645e935d03159a7ec09ab4d8919f0e469035),
  (0x4c24bdf066fda6ed1d68cad6df397be, 0xb0802a4ea15c81481396789e186e6927d8ace6e7cd6309eb34f449348b36ac11823d8fc4d1da928f03382472bf8acc0d8d710d0f787505cd69225ea7fdef484f17a41778b7d72b537726b5fba6b22f459a7ec09ab4d91e5a404f2c1279a62c1a329408d206a8cebe946a320b571f9a6ba06248cf87),
  (0xf1812589b4493be056bcd708d579c69ba359a3ad19bdf91b4092919, 0x53e69048748d7f19b503d8055a7a46cccf3693d04d6309eb34f44d587868bc16ae6f0cddaadc08692c37278508c5eb6fcd70928b9ce418de168bc69a99ef5bf0cf6c34),
  (0x98497be0bce34dda3ad19, 0x3d01b4b0426b184e46cd3dacd3fa00abfec5681ea2b2de42480f2a45c0e0d70928b9ce4102364d91ab06a3785a28f09ac278508bc69a9a2f5b7ef7adf8bde81bbe6b1999f1aa2b58d6c68c5c2b3db0d048dfaead4ddc9ad7ee9ac8bd1669fb026ad3623481ac5e0b55e2df5d9bc33746a320b571f9a6ba06248cf87),
  (0x26125ef82f38d3768c00b16b48f3, 0x23e334a7cd1810ecdf4809b42be5ef18b246cd3d67b7f5811b26c91da6715cd9b78a7ff11a40d6bbda946b48c723571b1242e00091bae9162af4686e99ac8bd04d5a6c48cf871237ebad726f26ba062b34fd8),
  (0x13092f7c179c69bb462b3a02c, 0x94802369e9a5aa7c8d8e6c97857959c58ab3db16737ca7d39adf27bc05446691f91ec11a8f103a78c622ad61fd05681ea2b2de42485c0012375de2df5d15cd9b78a7ff1b3b098d645e8b34fd813569b11a40d737866f5ded4a9ae818a458abd1a1ba648cf87),
  (0x98497be0bce34dda3159d, 0x3953696081af1c3c8d896ebdea0505a0ab1b51ead6b097646ac1a35a7fb2461c689e067b19a53e27b19066fa405ef04608f63f102364d9a3b5251e067048e57f2486f20acae28056076d587a278b7d7091bf5d5a9bb915cd9b78a7ff1ac8bd1669fb026ad364796903cd316337866f5ded4a46a320b571f9a6ba06269011d48b157a34374c919f0e469035),
  (0x4c24bdf05e71a6ed1d, 0x10110132fea3d8fc4d1da9202add767b7f5a3c0ce0091700268d1c2472bf924379056606cf9ac664bd4ffbde909d9f1aa37bc02d68c047d67373d6b0f5319a5689ac613d66c0f0d25bac69011d8bd394a458abda2e072f16fae4686e9891bf5d5a9bb915adfd9ad7eec563731e29ffc6b22f459a7ec09ab4d8919f0e8f2d2079a62c4d740c48d206b9bc337),
  (0x4c24bdf05e71a6ed18, 0x3e30158020ac95fc4d911448e3384786a49a38fc51ec3ac97a9ff7bd213def00b6b39b9f358c27acd81e45e9ca5e2df5d158dcc78a7ff23cb481e698b06cec2635917a2cd3f604d5a6c46903546a320b571f9a6ba062d5a52068d81eb4535fd1a1ba648cf87),
  (0x4c24bdf05e71a6e02d, 0x7b11b333cda890e6d30106ac3c32458794921bc82b2b8a1237ebc5e0b5737866e8d46416ae3f3355b141ab4a40d14d7f34814fa468cd11a1ba6469035bde1f711ab0689e142317a72368b81f346c0f5e2df5c6b22f49ae818acd3f604d5a6c48cf87),
  (0x26125ef82f38d37, 0x80e9b4b4604d85c66d101b01308100ac0fd1e135917a7235ac6b6345c0f9a3607a6cec2635917a4d740c5669fb026ad362467c3c5e0b55e2df5d9bc337),
  (0x13234966f35c23534d856ad3a8df80b0d6d17c, 0x34f408d93646cff468b394a3c26b2f787dcf16fae),
  (0x26125ef82f388f3, 0x11f19a53e68c08766fa4056b0fe8f788d9acd613cd629c2b3805b7bc4277bd4ab9b42be59ec86246cd3d47b5e4811b26c91da668cebe98ae6cdc563731e29ffd9bc33715a07ad77ace0091baed162a48bd8209ad231c8d4c046b22f413569b091bf5d6b937802ab8a9ae818c6f0b45e35852d387831593fe234af588d206ab34fd84686e99233e1da6a08135afdd),
  (0x13092f7c179c, 0x14fb37caf319a63d4bc1933c6306e6b1f837bc9ff4bd2331bc2fc8e6825c46e51934b4a411c8ccc08da7a6f61d523639b33da55def4f928f608d4788215efa1062f60826b48c70155c5577ace23785a246a60269c3c18ac9ff1e358524d2c474695eb34d4101e2df5c8d0dd31237ebcd6bf762b9b36f14ffe5ae4de1b3b098d645e935d03159a7ec09ab4d8919f0e469035),
  (0x13092f7c0d36, 0x171402b0418de168b4e1e0c564ff917a2a478d614a34af588d206ad163864686e99ad3fd89e1279178c22bcd821cd6bf75e2df5d35d03159a7ec091bf5c4d5a6c48cf87),
  (0x13092f7c002d, 0x7f31a427f09f098ab56e2548b257893b12737a01c490de41595c52b53771e312b46b4ff61237eb91ab068d2586e4f093c67c56423e1604d1da928f03dc8bc6115e6c10e6b5fbaf16fae35917a4d740c5669fb026ad3623481aa33afa4919f0ed35044),
  (0x98497be0, 0x161ef9a4e8cde7f7b4ea431ef600a6d2c1013617191b34f4565aca0261020246eb80ac1151a4468d3504447c2c091ab06808d93668ed4968b1c303c04c09e1278f1895a4781ee45e308af3608668ca5023481a9b3b098d645e935d0319ad7eeacd3f62779b6a8cebe978b7d709ab4d91a1ba648cf87),
  (0x13092d66e02c2354d716b979d, 0x2e336761309b0d6cd65ef6356dd93681d15ef0fb9a31c6846cd3d8bd6a5c668d6008d936d1638678c4ad23c0f722f18459bcd3178b7d7234374f7be08c8b258d2456d080984084d5a6c48cf87),
  (0x24901611aab7eb5cbce1b41e359be, 0x4a41a586c808da7a6d0e1a23639b33db165a31c68b58b0a8cd1ac25e2ef6b343b2f781ee),
  (0x98496d3701611aab7eb5c9af5e70da0f1a, 0xa9d36857c8d60b7da2dad959ac275ac80ecd61af4da582046cd3d02364d93c28f51e08fcd1808f8cd61fe6f41211a1ba6246fd7def8232cd35162f05aaf16fae13617180984084d5a6c48cf87),
  (0x4c24b69b80b08d55bf5ae4d7af386b4, 0x26e62b1b991bc02a78a69123c321c08da7a46ae362365181242e01a6da609169838bd1f74deb4d11a86cd7bcd8936935eb562a3eb3dc67358c275cd4a5d66ac296b188af190491361719b3b099e2df5c048dd701308109ab4d8919f0ed5a6e156a6ee2cd35177be08cf1ac64),
  (0x98496d370160ad48d535c, 0x2ff2ce13b06b05bf39a9eacde0f73de31659edfd648ed334780152d60c2a379a2959ac27ace68cad719966bc3b53580f235a03d1acc12af3608ef1ac649ae59c2d6aa42bbc06b5bccf613569b091bf5f7be08c8b258d2456d09233e1c5681eab34d45),
  (0x26124acdc05846a9aecd692f646f, 0x248c8e56167343260471bf9a5a5211e190e046d3d23570fbc5beb91e5a40f34d86)
]
private def learned36 : Array (Nat × Nat) := #[
  (0xf1802523d4da846e, 0x2af813967891c1224f0c10),
  (0x4c24959b80b08d535dadf11bef3935a, 0x5dee6f28352f209959ac27),
  (0x37c2b3715aae762b535b, 0x297e6f1500570ba359a9d0),
  (0x4c24b69b80b056a46a, 0x86478c62ac6722ae3348959de8cbbcd82725e4132f383771783dc9ac827c56b1b22b1b98f14d22478643811b4f48d5c3e46d04d3691c889b0b8e2f47dc6cec26bde70723cb480d64018b9ad0aadf714d6f3f65e69b0d35b04b78b7d7091bf5f7be08cb34d450246eb80984084d5a6c48cf87),
  (0x4c24b69b81288d735d, 0x8b40dcff26f0bf83795e9924a22d1a42b0f34d8678b7d724d3134d252946d2ab72361311233e1cd19bd0246fd7),
  (0x26125b4dc0582b5, 0x2209bd0d2b4d9c3a6bc7908b456445f102234afe0d15a6f7bc3ee3783e745eb52d6adb34f1afcc5ad54856f33da6b60a31bcd2847834eb4594b1a351a268e25a36955b9a337a08d84c446905015a07aa33afa5e2df5c8d0dd31237ebef7c1195a9bb88b258d59a6a2922b684091bae48cf87),
  (0x13092da6e02c, 0x1614b5aa90acd613d6f33d85690e53586bd9ad1c89b4b0408d9a7a046c9b2346f41a32fe0de153c4f059e0272af923b4cd6b1ad826c2e368b157a3c22762f02606cec2648b5c003c35948e1c186b25ef2486f22349ff05660a40261020246ebbc5beb84d5a6c8d0dd32467c3891bf5f7be08cb34d45),
  (0x1e31be169bb465a36b5c, 0x698de68b573786b1178d6c78c622ad62c2ab3584f358e33acf6c4def0fba2f5a9719ae34),
  (0x78c34ddab935e46a2464d6c8d635d2d623386d5, 0xb76f345ab9bc3589bc17dc5e1e19e312c0d361576ac03c566b09e6b0f408f089d),
  (0x98496d3723556fc56804a, 0x698de68b573786b117878678c57535601e0da85ad59ac27236667cd638ccda60ab19a2c146b255b5e9666b3db12b56c60bde1f745ea60cd700cc8d46f65cf3a00ad0798d68cf0b5b05423560d1bc186c9e0b3cad6dee23728d013957d9ec86268ed49247699b460509a2c55e8f648847844ea4624ed22d700f16fae4686e9891bf5c0560a668ca504675f4b569b855a9bb8b34d459ae6a557780d77be08c8d27fc2486f21ac97bc4d5a6c48cf87),
  (0x4dbe123535705688d42491ad856d17a, 0xb0523065e8d64ab3484fe35e96656ad8c0ad6c6b8cd1ac5ef0fb95ecb7f9bcd318bd64324592bde312b4f78566bcd16a92bb911e2df5c68ca504675f49233e1c9649f224ad48),
  (0xf1812589277c2d5c15a1340da02b605b1a4de348f2, 0xc366f0c3623747609bb2308d85ac6d438e48d0d5c6f34526bdb18f34d204792bfa461bd491c670490de4),
  (0x6f866bc49235b5674d279bf, 0x25da461c696b0dd519ac3f),
  (0x1e3024b124ef848d4d5c9af0ad0d684d00259ad856c0b646b45eef3959d, 0x186c6f061b13747e91ba3b004d6b446c2d636a3d5a46083e339b3826c88a78c82c1238ce11e1a9268e3f147b1183de07bb37a0b269011d48b3c335601e0921bc86cec26),
  (0x98496d372354d70568b5d, 0x1c724686acda85ad1bc9b92366084560dccda4f406b806623560d13c0cf49ed2f2f7a1d647b1f89a40474d1da9291698347819c45e8fb891caff7bcd89479690567b8cde69b75358c27acd82d5e6b08a2f20ae8d46f65cf3a002d12945683cc6b467878b7d7091bf5c0560a6d5a6e156a6ee2cd35166b9a955de035def8232349ff0d64bde26ad362467c3933b0309649f224ad4848a6d312437900920ad5bccf6),
  (0x124ef8522e693236aceeb411bf, 0x6635c1b9ae7a15a2b137339ed5e),
  (0x2348493be169bb570924b5c349b460d6d35b, 0x1ec46caf936a1c71b401ad234356d1a7fe8de82e3562a3eb3dc66b3841a59a6a2a4536988d5588b56d9a),
  (0x1e3024bdf08ad1e388f2, 0x1b18f34d209af68a23c95fe37805448e338),
  (0x46909277c2d37adf92496b8cf9349de71a306b6, 0x7b9ef18b39bd0595ac585566b09e6b20bad5a6e156a6ee2cd35166b9a955de035),
  (0x3c604da8d2124ef85a6e46a9ae0ad09244d25ae1a419f2918, 0x2c4cd70c9691a1ab5cd22d0d60b7e379a299bc1ee9af0e13de3166b34406b5e0155ac3aa9ad417c8d58344f033d27b4bc80997f5af46d04d6ac268b6a5def367c4d1a3979ac228bd0f29a404762f095eb34d45ade67b1ac97bd5adbdcf7ac54),
  (0x4c24b69b91aa6b82b4, 0x6ad23549f1bcd145bd1a04d787096bc02a6b49fc35b30e1a40cbc8d5834356dd948c0a113c2846f787dcd190548bd6a5b458abd22e0c0cf6feb3476a4923b4cd1e20bcf1ac645ab6cd2d6c16c9a13a26b25ef2486f23c5beb84d5a6c8d0dd32467c3891bf5f7be08cb34d45),
  (0x37c202d15acd819fb7bf, 0x6d82cdaeee6f434a156d0e),
  (0x26125b4dc8d535c, 0x13b1670d5f39a9ea0ac23be6f07baf3584517838668b6a5c5e8fbaf7a0c4f78c5967b7f5923b4cd9f58308f002a68d3ff2d60c29e358c91bcd14acd613d6734656b9502b5a1e69af2abcd60f8c5681ea2b3061aef01ad6f33d9e2df5c26ad364686e9891bf5f7be08c8b258d59a6a2922b684919f0e02b053),
  (0x4dbbe169bcd76b7c8d647c9a56f3959d, 0x614d74ea4bbc76c49a5be35608c2b39a32f781ee9ac71c66f28355a9bb8b34d45),
  (0xdf0b4dd73a91d6be81255b269335d45689e759c, 0x16bb66a370db014246cc1056c03102e08e8da4f40b58203cde2a04d6309d5a9bb8b34d45),
  (0x9b4493be169bcd76b7c8d624924759f2d7d024a3e66c0693bcf1ae8d6c4f3, 0xa6d2c1035d35b11b13ad77c52a6d47ab5ac25da46083e339bd8d58721cef4503de316ab39a3379b0649ac71c566c1948d5834ad4ddc6ad511ae6b428d64018b34d4556b6f71a4b75a2b06e6914da6),
  (0x4c24b69b91aa6c0d18, 0x7e4366a373378a80ad8062acd8322d63166f358b4f1a67e7bc67613c419a2b06e66b479a35c58d80997f44d1a38692dd6bce6d41a404762f070c9162af56a6ee2e6b4296b49c48d44109de71ab4eada5229b4c91a1ab2486f246f34a37be08ccf6feb1237ebb5e92c22f47dd7bce0eade7ecb469481ab5446d14d7f4686e9811b26d1ec7e268ed4947819c12395fd1e5a40f34d861592a700ac14de2df5c6b200c9ad83189ab4d8919f0eb34d45),
  (0x48f12589277c2d379ae8ad11e6cf96be81251f3360bcf2b6eb38693, 0x11b8d9afc878d33f66f15009e20cd15837335a3cd1ae2c6c04cbfa268d1cade7ecae6b4296b49c48d441048a6d324686ac921bc91bcd2868d290356a88da29afe8d0dd33476a49ac80304d5a6cb34d45),
  (0x123c497be1479ab6de3b9bf, 0x11b8d9afc8),
  (0x1e3024b124ef8405a46a5ce9ad277cd19ace34ed2339be, 0xc2b49a3ec124942c574d846b873949d47baef38e48d5834692c378be1a993c3486fbdb28f14dcccdf7084561502735a2f358c27),
  (0x98496d372354d82f3959c, 0x25223629c9b351b82b852fcde8352458474d220d0d3899a9ac613ae6b42a779c6ad3ab69def82333dbfac48dfaed7a4b08bd1f73469481ab5446d14d7f4686e9811b26d1ec7e268ed4947819c12395fd1e5a40f34d861592a700ac14cd6401826ad36bce148def383ab79fb335b0632467c3ab601896b1ad91782d578b7d7345c19d5a9bb8b34d45),
  (0x4c24b69b91aa6c179c, 0x16b82721360136a71cd2f784d005247233015d361013967849d35e492ad65de3b635608c09e186e934b7cace68cbde07b85682a66930649ac71c66f2836b360d6b58d6c8bc16aef7c1195a9bb868ca504675f4d6f3f649e58248d44106ad511a3d8fc4d1da928f03382472bfa3cb481e69b0c2b254e015829bc5beb8d6401935b06313569b1233e1d669a8ad17067)
]
private def learned37 : Array (Nat × Nat) := #[
  (0x23488d579f48cc67cd6cbbe, 0x32f48c0a11a427f1a31adab56db2),
  (0x26125b4dc8d5360, 0x1979a4121d23028c6d4ab449d28591b30409258564d4632369002a4d1d48574d846ba1855de8369ad29b08d5834692c378ce47ce77b41122c95e4f093c78c4ad5e728ce2f1ab8d56ddbbcd836345c19de2df5c8d0dd31237ebab53771ab54475bee295ad2711ac80304d5a6c48cf879de71ab4eada77be08c490de41592a700ac14c498bca4cec0c259181cd6c18d669a8a24ad48),
  (0xf18125ab5c8d535dae04ef89246bc15e1b509ad17a, 0x14648c197a4e942cd2090e492c2b36a55a24d1d488d9820692c378ce47ce77b411aadbb69164af27849e3c6256af3946779a2d5),
  (0x4c46a9ae9af0578494, 0xd4e134014809ad7009cb3c24e9af13909b13c30dce697bc69275223919824d30ade2df5c68ca504675f49233e1c9e5824f34d86),
  (0x78c092c4da8d2124ef85a6e02d2354d76b7c8d68bd9255278919, 0x95549c5dc8ae14be735c219bd06a69c4cd66fb6526b184f7de353acd83245f23def35ab8d162af5cd6854ef38d5a756d317a3eebde70723d8fc4d1da928f03382472bfa3cb481e69b0c2b254e3590062cd3514d2589a93488b),
  (0x123c497be169bae7637c91d479b5f4092ad93499aea2b559c, 0x834bc699f95b00c59bc540278832ad6080d5a9bb8b34d45),
  (0x26125b4dc8d4bbf, 0x20f48c3d59b52ad2339156d5872123657ce77a281a2dab8f78b7cace68cde6c1926b1c7159b0728ac6e61ae2c6de2891a0265fd8ad4d509a3470d2023a917071349626a4e942d269116493070bce6d445e41bcda1a304d46323690028ae9b08d7430aad4ddcadf714ae6b4291a88213bce3569d5b4893179499d8184b23031256a42453699234356490de48de6946f7c119af496117a3eebde70756f3f65a34a40d5aa2368a6bfa34374c08d936ad6dee67b7f5891bf5d1ec7e268ed4947819c12395fd1e5a40f34d861592a700ac14de2df5c6b200c9ad83189ab4d8919f0eb34d45),
  (0x4c24b69b91a8d2a693, 0x8a0cef455de736a233841f1784af48c3d5a45921cda89d646cc102786763561db1aadbb6f78b7cace68cde6c1926b1c7159b0728ad4d524d1d48da400b15837335d4ef9ae2c6c04cbfa268d1c56a6ee56fb8a5735a148d44109de71ab4eada5229b4c91a1ab2486f246f34a37be08cd7a4b08bd1f75ef383ab79fb2d1a5206ad511b4535fd1a1ba6046c9b56b6f733dbfac48dfae8f63f13476a4a3c0ce091cafe8f2d2079a6c30ac95380560a6f16fae3590064d6c18c4d5a6c48cf8759a6a2aefb6da6be0dcbbd073),
  (0x1e315c08beb46633d79d, 0x1a099de8f9bce519bc631562f1ab919a44a),
  (0x26125b4dc8d4695, 0xba34e41a9ef03dd59b064bcd83ac6735b5a30284d162af48c197a458474d220e88d0dd31237eba348562b7dc528d44106ad511cef38d5a756d3bdf0468bd1f75ef383ab79fb28f63f13476a4a3c0ce091cafe8f2d2079a6c30ac95380560a6f16fae35900609ab4d8919f0eb34d45cde038aef41cd735a1535b063),
  (0x13092da6e46a, 0x38e5a2c55f17c82748b08e93c30dcd21bac6930765de839bc5beb91a1ba648cf87),
  (0x4cd3734734656babbe, 0x5fc2348560de0df735acf68be71cd6f1018919f0ef16fae),
  (0x2669b9a396bf17e, 0x85025a094a34afe2bbdbba6f06fbbef1a9892b520919f0ef16fae),
  (0x123c497be168cacf62fe8d5, 0x5824ef2751a7539a2b27fc),
  (0x98496d37, 0x1e39bcaf4c564a9cf34d869ad67b56f3f31e34f9c46e61b3785fc234c1ea2fa0f2b5c54f5de83c2ce95b56b60a91bcd2847834eb4594b1a30e64d1a8d134712d1a337a08d20ee02b05356a6ee2cd351519d7d2f16fae4686e99233e1c48dfafbdf046),
  (0x91e24bdf0b4da2fe68e, 0x6b5bc790aef59c35690426b962cb34dc146a043b4594b19ecf4e8cebe94686e9b55affc564ff88d2bd6),
  (0x91e24bdf0b4da2fed19, 0xcf6ade01acd6a0debbd670b3b07a9ae58b2cd3580564ff88d2bd6),
  (0x37c22b559b91b5a3a0493698e762b559c, 0x12cc6b854101c4312e6c13f378a81358c27),
  (0xf18df0b4d856ab378df5e799f28f2, 0x827cd62365735b94f784588ac6e63c680a91ec11af14d22),
  (0x4c24b8bfacdeb7c8f3, 0x58946722ada315939de8a08cd1ac3de2365e318373589d0cde506d66c1fa2b1b98f1448d1cd352c56a214da15f2cf643123669ea3daf2408d93648ed334675f4b4535fc8d1bd068d07c1237ebd6fa1f48d4c04048dd7bce6d445e0e19a2e0fa26c2e301308100a9538d9d84c6b200c13569b3469ffa379c7b3bc9d459d41bcd6b3db7be08c2b27fc4695eb34d41ed1a1ba648cf87),
  (0x26125c5fd66f5be, 0x455e77a32e3390c897904c78c60dcd6413c8d8e6cb9adca8ad63645637319ee0fef1a02a78a69123c4202f39b511bce3d3676134ef2750054a9d5be87d3590062cea0de6b59ecf16fae13569b0ac9ff11a57ac468de834683e091bf5e2f070cd1707d69a83def7c1191a1ba648cf87),
  (0x4da249df0b4d856a46a59bd6fef388f2, 0xda58cd23f66f4121e318366cec269ac5c200a955cd643b559e9b99af68a4563732378054f14d225ad5480ad03d5e3585335aa4e),
  (0x48f136a34b7c2d3668c2cdd16979c24801266b402c, 0x2764e6a7a9670bfd35e1da3596131b38b8c4d953ad1808f1ac16fc66b6973783dcf788d967b2189b42be51ed79246cd3d013081012375d19d7d359ac27),
  (0x9b77c28b4acecd80d6b9bf, 0x2762ce17fa7353d43582df),
  (0x24789b4493be159ba2d2f38490acead6a6c06b5, 0xbc09b35480917926ce73647b218b3db165ef03dd9bd08423670f80999548d4e068cebe9),
  (0x48f136a348493be169b0ad48d4d1859ba2d16b979c479924009335a, 0x13b1670d5f39a9ea0ac23be6f07b9ef11b2cf643147b1f89a3b524d6610b35e557015841ad62c2ab3584e8cebe9),
  (0x13092e2feb37, 0x331ae14ed73d0ad1589b99cf6af46f1ff9a340d66d0af935a35091b34f48d4c0559eb840151f19ac83c9670834b587a99ac843011b26c91da668f1082bcd6112d6aa426b549d5bd08115a07aa2c9634915b4226ad3668a6bf8ac9ff11a57ac468de834683e091bf5e2f070cd1707d69a83def7c1191a1ba648cf87),
  (0x9849717f, 0x1aa46ce7361360bc11b387c04c0da46a12c35a5b3a3e8bf96b4442334a7c09a2a9bef1722b7891b15edd28ad6a98122f24d1c7e248ed3359f202ace918d1ec8628f0d229ad7e9a2cb1b59edb82f14d6f59a84391a37a0d1a0f848ada14675f489ab4d9a29afe8d0dd32467c3891bf5f7be08cd3507b),
  (0x78c34d856ad3c69d5f8566f5c09df45f48dc6d2, 0x3652b353a19be80f9ac593ace377e2f05ab79b0758ce0e7ce68761a30744d16af9),
  (0xf184696f85a6c2b569e34eafc2cf9adf57000593be23689bcd6c049, 0x3506f389cf178386cef455b45a7de339624b56d4068c564de687ba3346b0f788d978c60dcd6274337941b59b07e8ac6e63c51234734d4b15a88536884491b34f5a29afe2b40f58bd1f75ef3839a34ffd1bcaee8ae6adcd72ce1669b835deddd),
  (0x9849735d, 0x2c9e6b13a11782d5acd3735e6c1d5ab06cd19c1cf46a043b4594b1a30e6468cde8234643811c228d694d826c2e38bd1f700984088d4c046cec26bde7074ef2064054a9d5be87d3590062d6938ab79fb226ad364686e9891bf5f7be08cd56bff69d4e6b4e1e0d1e0da335cb3859a6e0b3d916def83428cebe9aef6eedf78d4e2fa110f16fae1593fe234af59a6a0f648cf87),
  (0x26125cd6805979c, 0x321c8d5a86468de80238419a314b1a2dad91782d513569b234374c48dfae48ed33478368a2c9634915b42b58b0aacd613ad6aa42b799ed35b08b15a07aacd37059ec8b6f7c1a18be8443c5beb919d7d22b27fc4695eb34d41ec919f0fbdf046)
]
private def learned38 : Array (Nat × Nat) := #[
  (0x13092e6b402c, 0x73268c3c09a337a23346b0469047cde698de6c2311a1ba6246fd75ad54856f33da6b61162b40f559a6e0b3d916def834317d08878b7d7233afa4564ff88d2bd62467c3ef7c119e31836d3507b),
  (0x9849735a, 0x843011b26ef35844468de88bc1c31a314b1a2c54917a3eebde83133ea96df7890735e55701584689ab4d91a1ba6246fd779a6a2123b4cd1e0da28b258d2456d0ad6aa42b799ed35b08b15a07aacd37059ec8b6f7c1a18be8443c5beb919d7d22b27fc4695eb34d41ec919f0fbdf046),
  (0x4c24b, 0x198d70a76b9e8568ac4dcce7b57a378ffcd1a06b36857c91b34f408d936468de83462963458a922f47dc6b46a1bde6c491a980ab3d70802a3e33590792ce10696b0f5335908e5ad54856f33da6b61162b40f559a6e0b3d916d1e0da2f7c1a18be8440ac9ff11a57acd3507bdef823091bf5da29afe8d0dd313569b233afa4919f0ef16fae),
  (0xb379ada3c856bbe1, 0xa9e35b951bc9b95cd827c563731e29a4559eb84),
  (0x166ed369ada3ca2fa8f80488924d3202c, 0x1e426adad3596130098618d9ce6c272d232361998b38e808e4996cf695739a2334d689252f53ff5bcb07def8483de9f2ef7805b59ca7015914580b378c9a588e8f2d2079a6a245637322b58d8f14d22),
  (0x59bcd6e2fa8f88ad6f8233cf7c, 0x89cef32a56700b6f7cf937bc427),
  (0x4cb3769b4d6f7c135c, 0x4ffa5e89def799a159c0ae2786249acb09849cd226ce73627b0ceb3da55def612519cd9c78c23f46695a2b356e2f1ac2926760645637322b58d8f14d222363370ac8f8c05612269687a24b58e8238dfd1ec11b17a9ac1232de11a07ecd1cd3a8f0c2824754a892423de2df5c8f2d2079a6a212caccc495a906d2c4c),
  (0x932b3b127c56849202d36bd6fc8dacf97bea5f673b59c, 0x1746d5a19435e38793512e97bcd982b85846ac03de6f8253378a80b9ac3a),
  (0x24cacdd1ab35b127c5ed1f115a347892405a46e36bef82b7eb3f36811b44db7be, 0x506013171af7914cd78b3426cd7d9ef6c746f0f2cda15f379e61a68b6ae3de316af3466f9bc4cfacd84a4e687dda7135c6b873968d489ae6b0e92f53fef7a7cb59c20d13437445647c6cf6736),
  (0x2659bb4da6b7be0, 0x18ad334ab79bc4cf68d2cd56695a0d78e1f19a47e5ef2e63c63672b7d89f1bc2d18ce8495ef9f25e34d4c6d0af97bd6fc345b6fef7a12acf673613522c91a9808d9d84cb3c4923592ee2cea0de6b61275bcb079de6da9260a391a57ac4d2c478bc1ee45637322b58d8f14d2234612d233afa4919f0e4d0dd11262f2933b030da87f846c66e1591f180ac244d2d0f4496b1d0471bfa3d82362f53582465bc2340fd9a39a751e185048ea95124847bc5beb91e5a40f34d44259599892b520da5898d56bff),
  (0x24c893e2fe8f80169b5f7c2cf9adf09b6b3a97bce0346cda6bbf, 0xbb47be223b5698cafbd1ba4d437b8cd409b562200574d846ba185),
  (0x23ca2fe8f867ce701a36bbe, 0x18ab19a8dd78c4325f7911e339adaf7cc53),
  (0x4cb3769b4d6d9f26b4, 0x3193569e409a86f6d16af96ac4401b4425c574d846ba1855de84c34622ff37d498978bbdacd2a066f017e7343eed389ae35c39c89a91648d4c048d2bd6269623ace106a2f8da3158dcc34612d233afa4919f0e4d0dd11262f2933b030da87f846c66e1591f180ac244d2d0f4496b1d0471bf89196f08d03f668e69d4796903cd3510da5898d56bff5cd61d5e6b169ef08b179c1bbade5274d6a55def4f977bcd9f8bd4d66f7c25a2b58d8f14d228bc1ee23d82351e18504b2b331256a4123aa5449211ef16fae),
  (0x2659bb4da6b6cf9, 0x15033792eb59ab8b35c1d81acc265735875158dcc78a6913de9f2ef79b3fbdf0968bd4d623d82351e18504b2b331256a4123aa5449211ef16fae),
  (0x132cdda6d35b, 0x1b94b9a97578d01566f150237937359ab8b35c1d85679330d6584c6ce73667b84d6f7c2588d8cdc2b23e30158489a5a1e848cb784681fb8ac6e60238dfd1ec11b17a9ac34734ebc534891e18504b2b331256a43c5beb891d52a496b1d1248479b4b1311e5a40f34d44),
  (0x2659bb4db7c39bf, 0x31499f54b739a9ea7de241ace117a6bc5d44b2c2847823f0d60b7e335b4a24ad484675f49233e1c91d52a24908f79a6a2566b09de3183735909b),
  (0x9966e68d35ac6f9afeb1c, 0xe062465bc2356e311a37995ad7748b01dc),
  (0x4cb3767c1cdd1e6036, 0x6811a39cd48d1936068e1c02352300aa14cd18f4e8f64314675f49233e1c8e5aec2b24f9259614123aa5449211e24ad48),
  (0x9966ed36df0b3e0d6a8f3, 0x5d689308400d0e6ad1a7fe34768123439148d190e0467182352eb9ac15bd6311a84b03471ad58b80d427963613a4d08bf6be5d125e2ef4eb54837dec208de68a3461e06f358455bccf613a4bc4d78baa6b46064b2c281256a4123aa5492d63a24908f8cd1ac66f4271e3183735909b46b52d23d90c62f0accf7853934567e9a31e9e2f8342f7c45b4675f49233e1de2df5c7342ec),
  (0x24d59ba35737c68f8bda3c8d2246b, 0x7a8ac93e4569f644b233c),
  (0x49ab3769b6f851e44b5, 0x2a8de68a3c6b0a66bc5d535a303),
  (0x932b3769b3c6b7c317b35aa3c84a3360, 0x18964f0a621391aea5e232c04db5b79c1bb13500656f19e26b5852b5ac6478d015677b7b2379a286b407a39a17646721922b58d8f14d22),
  (0x4cb3769b6f859f06b5, 0x8cbcef455de706eeb7d4cd5bca4e9ad6115e6aef52f14c44f0c4b1395c1809b6b44d43b535f0a212734893d867499d8184b30a18ad6364672191e29a448f109f39a176092b52092d63a24908f78c60dcd6426f37a1391785667bc29ca33afa4919f0ef16fae),
  (0x59bef8737d17b8cfc57056a97a, 0x232f3bd15779c1bbadf43ed6f293a6b584579abbd),
  (0x4cb3769b6f859f08f2, 0x1cecd6a48d9f0fa67343264bc8520ac99b8d2d0f42465bc2676063e692a48d214115ac6c259850a3e08de3390c868e69d78a691092b52092d63a24908f4695eb1b4b131e3183735909bcde84e1a31e9e2f0accf785394675f49233e1de2df5c47233323639b1b3b098d661464d2c47),
  (0x2659bb4db7c2cf8, 0x2c5c6b442003489968d3ff13422fd2f177a04adc51265d6c6f3451a30f0379ac22ade67b01a1cd66bc5d535a3033476a492cb0a11e214a8d0d2d359851c5e15991ec86268c7a77bc29c892b52119d7d248cf8778b7d7123aa5492d63a24908f8cd1ac66f4271e3183735909b),
  (0x4cb378bd3df237c75c8bedf011a668f, 0x10359deb766ce3393e709d91b049cb1aa0367c6ff22c1ea162d3ac6b0a6856c6ff91a9c0c48cb78468e453596969a2b3f519d7d248cf87),
  (0x2659bb4db7c24b5, 0x11c35ab1728b0939be1d980690e646e6d47cd1ce80cb4e44a120c68e25a67c44f81a1ae0d1a14e6902074681c32459b62f7d886d162a48bd1f75ef39b59f54b675aa412ad3adbef120e379a28f7a9578bc61156f33d84e92f025495819a11e4d78baa6b460624ad484675f49233e1de2df5c4900d124754a892423de69a8979a1ee7bc46cb3dc29a6b21379bd09c),
  (0x132cdda6dbe1, 0x3775bca4ebce22c4d6b08a2b58d88f608d8bc1ee3c534891e18504b30a8bcd0f73de23659ee14d9bd09c78b7d7123aa5449211f35909b),
  (0x132cdda6d35d, 0x1668d78e1ed1a55b5ef229a6698ae7bdb1d1bc3cbcde71e5e7986af34150f788d967b39b1b42be48d4c046cec262363371343744d64bb82b22491232de56f2c1c8d03f6d16b278ad63623d8234d1cd3b1783dc78a69109317956789248f0c282676062cea0dc96460624ad482467c3bc5beb893051c48ea95124847a34af58da58988f2d2079a6a24d6426e779b6bbdf0a9),
  (0x48fdf045eceb517c2ad234e33c46c, 0x1825b793848da72458c344b3eb6d11608d4b1637d3585342b6b738915b428cebe9),
  (0x9ab3bbe08bde6fc66f17c5af234cd26248, 0x1964a2d67e358aa637d27e00d21cdf79c02032d3912848333e9cf80d0d7068ce4523759b11a16f119d7d248cf87)
]
private def learned39 : Array (Nat × Nat) := #[
  (0x2659bb4da2f6cf9, 0xd2d3465281ac9c0c8d10b82470ac2358559a406ea339bd8916b0e468394e77a2816b825255862d8bd6885e73506bbd8dc7588e012a4ac0cd08f096887535e2ea9ae48c91d01fc8e5aec4b2c2829a61e23c0236f7884e8f60a87bd4abbde2364495a908cebe92467c3bc5beb89201a248ea95124847d66b09da2d64f35909bcde19bde6b08a6b6155bdf0a9),
  (0x4cb3769b45ecd68249, 0xaf39be53e4bc0d9577ace1a30f0335cc3f8ae6cdc6691f9e29a448f0d4934b43d1a38fc4564cdc6d0e1a23442e125ac7449211e6d2c4c78c60dcd6426f37866f79ac229ad8556f7c2a51ec8628cebe92467c391b1cd8d9d84ccf70ad),
  (0x2659bb4da2f66b4, 0x3ed4055c3804adc51265d6b46023c0d0e6b19ac3fbde045d77b1b8d1da922b40f59af1754d724651e1f662b24f925919e11da2608dd66c4685bc12385723434b516527424ad4879a6a2234af5ab3584f35909bade67b66f0cdef3584535b0aadef854bde86411ec86268acfd3463d3b3dc2b519d7d248cf87),
  (0x2659bb4da2f6248, 0x108824cbad2685148d62a980d0e6ad1808f3bd15c00d4278d1da0519ac3f68d7fedef022d1e1f668d0e459ae26812caaa48ed1304685bc2356f5892b521e69a888d2bd6acd613cd6426e3785a2f1ac29cde19bde6b08a6b6155bdf0a93463d3bde86411ec862cf70ad4675f49233e1ce685d86b30af),
  (0x2659bb4da2f735e, 0x5ceac6869896087275c4501ac55311d01fcd60bae03509e2396bb14d04fd6311f88f047e4bd4ffb5e8fee33587f7bc08baef637092b52091d52a496b1d124847bcd3512b3584ef18c1b9ac84dc6f0b45e358539bc337bcd6114d6c2ab7be152f7a19067b856a33afa4919f0e7342ec56b6e311a9c0c48e1606b30af),
  (0x132cdda6d17b, 0x22fd2f0af24d0d03cdf29f3461e062b9b362722ff8cd23f3c53488498bca026dad478614133b032bbd54426a2f425948ccd742c4e685d86b30afbcd611092b52091d52a496b1d124847bc6306e6b213735b0aa),
  (0x9a37e8f3bced7848ef17c6cea674e6e46c, 0x20e92c051d63434c356dd858b28f9d7114006948c6b05d756c6ff891b7ac08da8624ad4824c14711cb5d891d52a24908f),
  (0x2659bb4db37c46b, 0xce356dd81265d680d2264095b8a0689c468b3949a3b4091a1c8b79a2d58bd6885ef109def52aecf65397bc2b3134156d334c56d1affd9ae48c92cb0a11e07b91790b278b7d7123aa54495a908d2bd68de168bc6b0a493051c24908f34644fa3e2b219f073af9ab0fdef854cd6c2a919d7d248cf87),
  (0x132cdda6d9be, 0x10b32353819cd0bb0d65a9268e1391232de11a42d1334c56d9a5db8de168bc6b0a6f345ab5dec6e23a03f94d23488e5aed17ad10bde213bdea55d9eca72f785664675f49233e1e6b6155bdf0a99ae48c92cb0a11e07b91790b278b7d7123aa5449211e24ad48),
  (0x9966ed36, 0x359d9f0510b365df7cd461cde0b746ada3f9bd0b59ae48c92cb0a2f345aa8f03dc8bc8593cd3510495a908cebe92467c3bc5beb891d52a24908f),
  (0x134d7af3b9bf, 0xd6759b2efb3e0a20965850f9a94178c4ad23c0f7233587f3782dd8bc71e0d5b47c495a908cebe92467c3bc5beb891d52a24908f),
  (0x132cdf37d36019b895c4ef5bf8bd2d71670cfb, 0x2386b562e51612701a43991b9b50065a7225090634712d01a1ae0d1a14e6902074681c35efb10d22cdb0d16d4b8bd1f75ef0694eb548255a75b8de68a4de8b10df0ecdbdeb0f9bc6b3be6b81c9201a248ea95124847ce6b45def58a8cf65397bc2b33c5beb919d7d248cf87),
  (0x4cb379af4d804ef5bf8bd2d70d1f17d, 0x214e75aa418de68a6f7909d1a070d7bec43bde688345b52def58a8cf65397bc2b33c5beb919d7d248cf87),
  (0x9966f5e1bcea3ccd1ed9d8be267637e8d3, 0x38191ac2cc48cb787342ec2347229acb4b48e80fe5348d225961411cb5d891d52a24908f),
  (0x2659bd786f3b9be4798d622f9be0, 0x216646a70339a17609196f0d65a92468d023474e201a2eb44980ced1672946885d134156da35b171bc2d14cd3159260a388e80fe5348d22396bb2d704a5e358c868c89f47c5643669b151b049ccf90b859b2efad6833c968875178c22ade67b4d68c0c4e92f025495819a11e4d78ba896585048ea95124847892b52119d7d248cf87),
  (0x4cb379af5e751e6358, 0xb517de52dc6f34519f5cdbbdf0bbbde1f745ec2e4d1913ecf90b859b2efa33afa4919f0ef16faeaef63766f42de6bc5d433423c12a4ac09d25e22f1844f1ac645ad06792d10eab799ed35a303259614123aa5449211e24ad48),
  (0x2659ba3cc06c691, 0x5231cd0bb008d9366b2d4923468111cb5d891d52a24908f),
  (0x132cde6bd9be9b009deb7f17a5ae0d64d2006a, 0x2c3f7bdbb2f9ae07bde1f733e2b222f61728f89c434635c233afa4919f0ef16fae),
  (0x2659bcd7af3a8f3, 0x7dd17a6d8bde6ec9569d6f7bd61ef9ae0748b103b3e227cd21a7268cdc503485f1a3c2f409513203287301a6ec0d5c2f16b419f178c22ade67b09d25e04a92b033423c25a21d4d78baa6b46064b2c281256a4233afa4919f0ef16fae248068923aa5449211f9bd0b7),
  (0x132cde6bd79d, 0xa6ba18536960809ab6b48da09802635d01536109cb12c5751a6bbcd2639a19313c2988a6812cd389bb4bc465ce7349c49cd224d2a7ecef4559a5a1e848cb784f619d1262f289499823390c8cf6c5a2340fd933b0337bd60e8f2d2078c62abde11609646075bcd57adf714bcd361a33489579cd419ad611456b1b011c6fe8f608d8bd4d61a39a762f07b8f14d2247885fcd638e2b358a224ad4878b7d7125ac7449211ed350b6),
  (0x9966f79c4796f866bb19d, 0x2170136d69ef1c184d430a6ba00536960811b4130054d8427aa1d15d469aef349a739a4e4f0a6229a04b34e26ef3bd157358e384bc5dec672192b34ad19bcda578c62a925ac7449211f15ac6c78a69156fb8a44a4cc008e37f1232de11a07ed1e5a40f34d8634734ebc5beb89a54fc24c5e526760612c8c0c495a90d350b6),
  (0x2659bc56b7c2b9d5adacec4fa26c, 0x38e2b34a81358d19cde4bad672090d705726b407a35971b1ef085c8d462e026dad1256a4124034449211ed350b6),
  (0x2b5da6f15a6aeae75efe24978d9bccda0bbe, 0x76cace68cb562baa6b1c706d44ebacd2a011b1cdb3780e2cf6c53),
  (0x132cde2b5be19ae8955efe24978d8124de6537, 0x36b8da400a46cd3d35d0c280a9b0977a1866cec2635900609ac3084f543a2ba8d3248068892423d5a9bb8d5aa235cd68534d42d96b188ab38da9),
  (0x932d37bce56f8a6d59d, 0x5dea5e025b37941b358e38),
  (0x132cdef388f2df0d6f9e3a474, 0x3d01b4b6b8d712ea46c0a136c03f02e08e9b351b99bc5409ac613d66c314a6a1886f061b237325011ac2c9201a2496b1d124847c563731735a144f2c121293300238dfdef888f7de013adf714b4d42da2b58d8f14d228be368a3d823448cb784681fb259181892b5211e5a40f34d8634734ebc5beb95b00c4b58c4578c23f466c3066b59ecad4ddc),
  (0xdf0ae75e3a24956d91bcde79bf, 0x1f61b601f8570a5ed9a8dc),
  (0x1a6f79c8ad1a64e6d9be, 0x1934d638e12f177b59a540),
  (0x4cb379af23cb7c35be, 0xf1c56612046e61b9ac6139bc431eb34dd59bd0c82361121cd248c8e618cad80625ac622bc611fa3361824d2a7e34b43d09196f0498bca4681fb2676061bcaf4d1e5a40f1a02a259181ae6b429e69b0d1bcaee9ad67b092b52092d63a24908f56a6ee34d42da2b9ab779b0c034734ebc5beba2b1b98f14d22),
  (0x166e8f2df089248e335b, 0x1e39bcaf4c566120f34dba),
  (0x2f388f2df09a64de4f1a, 0x5dee6f36952f031519a47e),
  (0xf1859bde711e5be1adf8924d326f2, 0x7ad36a16b25e2ef45695219bc6ea5ad5852d63115e32196d58078acd613cd643288d83806cebea23730d9b4343dab4dc2ad4ddc)
]
private def learned40 : Array (Nat × Nat) := #[
  (0x4cb3778bef86b7e2499ced6752f6b5b, 0x63da713766ba5eb26930f1b4b6b88d5c6c24c5e523616b1ac81e899da7c2b4a905de2031ad3dd8968b92b5ab0a1256a41240345a6a16d35aa4e36a3d69a5a1e88d10b8496b1d124847b5601e1ab4dc2ad4ddc),
  (0x132cdef388f2df0d6fc4939be, 0x17512cb0326bda284ce7d38de01533e381de358c8f9a4a95ad067a3e08dc96810cf18c455ac866a5e2ef6b343b339ad171256a4125ac7449211ef14d22),
  (0x4cb379af23cb7c2249, 0x3d01b4b6b8d712ea46d0c75cd6e53c680aa37937359ee339ac613d669ba95b00c4b58c4578c23f466b0ff37a19c6f10cc34b43d11a2171e2df5c4900d124b58e892423d5a9bb8d350b6bcd8604563731e29a455bd0c9),
  (0x166c0272461a30df08b2, 0x6ac11b1cd848cd586ced4623744933db704de1c2ef14d6f),
  (0x2cd804e24b7bf9be11679bedf0bd6e2ba248, 0x132779df653ab5e58d42aabd95695f04d06b0d998de125d6f9a0d15d440b1473d59d15bc668d604a4b2293e88c49c43324e99cde31b52af4952249612ace0514d5da2a46e6ac2356f5b3db704d658b8f56d8d37870bbc535bc9144628b2c6d9cd68ba46a739229b4c490e3a),
  (0x67c009c8d6249, 0x39b1b3b1848d9ab0692532),
  (0xb36013892c490f7f37c22ceb399be, 0x43462b491af582a3ade0ecef78cdde29adf79ac51),
  (0x2cd804ed9d125ab6c490f7d7bf9be116759c, 0x2f914e0b4a734126b188fc6bd1fdc66ae4f7bd1b99bd0d3bde7a29ac3666b39764b1469248c477c562d815adaac48a23148a6d312438e95e92a46aed152356f5bd5b6344a4b22b38a2d49c4332cf1351279528492c252373561bc385de29ade8b2c6d),
  (0x48c48b9ac15eef7b459a4f1280f1c8ad66fb7c315d, 0x54cbe72731eb5300af88154572ad3e69cf33bcbb579c9e557b51bb3e3509af05411bc24badf341ac51cf523539cad6d56),
  (0x2cd804e24b9ae8921ef68b349e2501e385368ad66f9635be1, 0x15d2cfa2b03676bc93381808d89ee24cc1436b2543ef172011430e6b00bb8af2b92c50a809290b4d784e14ad1ca04d154ef34a895bc48d8ad86ab3db7055adaac48a231459636a453698921c74af495235768a91ab7adeadb1af14d6f),
  (0x59b009c49668c9ae8921ef68b349e250127cf1c29b3c6a2b59be, 0xedade783c569512f3466fbdf0d658c3bd4668d619edb82914da624871d2bd2548d5da2a46adeb7ab6c6bc535bd67456e8b2c6d),
  (0x9c49648c7bda4dab3b15acdfa5695f6b16, 0x36509a42d4d61bf8928fc08ae55a2573f7892b8855ed46e4b0e42),
  (0x78b009c49648c3583df5ef694049f24dab3b15acdfde737c0b16, 0x467d77a4222b84d4f5c3397cd5a35ef0fed15cab59be1df57c86c35e84415ed46ed782a056b6ab2bd2549eadb1a95872b8ad076d6f2835229b4c490e3a),
  (0x59b12391b44f8, 0x1804998284ce2850450c392521682686cacf84499ac4c39b3b5e5af126c46caad6bd1fd9b606d9f34e757bc26a35805dc572e2562a1b2b1aaf08de168a561caf7bd1b979ae3ccde86bc561496b361a8f18da929a05face28b5e358b625259149a591a4f2a5127d11893886649d339924b0948dcd588b10d037b2b5c5e1599ef8ab0f787767bd3673c5b720de1c2e24ed3c278690bc535bd5adaac914da624871d4d688015b186068ab6b24511889221a51658dad9a08335768a91ab7ac48e1a44684e33465f7233a028049f0ecf6dc1),
  (0x33e1b3a91756d91b6f3aaf967d250167cb1829b2bed5fb9bf, 0x69b8ae467bef215ebbda0acfa0a458a05de6f9ae9ef57626b05b17cd1a6def246f7bd1b9178e3c),
  (0xcf86ce9a3122e46d57ba2cef3a93c49f2cf1e3853657d9b6df3bbe0, 0x2ed628b9c6b01b68ad076ac6abc2b79e0f1bc2d1),
  (0x19f08da48bab6c8daaf9bcfa4f128025559e2bee33b9bedf0c6f9efab16, 0xb5e58d33914e8131b390353bcefbcef68256f9a0e2b53166b0d99),
  (0x2cd804e8da125ab6e6ba46d27cabe6f3f19dcdf6f8637cf7d, 0x1d709290b495a39409a2a9d6f12362b4e7ab150dd78a6b7a453698921c748b0d0c49f446094964567456e93a67357c13422bb0b1269646492d3f2670ceb3db7049144628b2c6d),
  (0x2cd891c8da, 0x23fbdec37a3784977bcd9fdef86e3e69cf337a1b719a44a48d4901a421762f4a3e6d8aad57d47fabe09a0a6817eb16c6a59e26a3c6b16d67456e46cd79457616094964526964693ca9449f44624e99cd9f142a6ce474bce2462bd9302f349048b0d0c24969fbde000899c33a4f70da57a4a91abb4548d5bd62470d29ad1002b630c1229b4c68ab6b24871d12288c44910d24684e36cd041a2cb1b5eadb1af14d6f0127c39a32fb919d014cf6dc1),
  (0xcf8236a45f37d19d57cde7d9f425549e2501678afbdf0bdf637cb16, 0xb5e58d0b194e8131f381693bcefbcef68256f9a0e2b53166b0d99),
  (0x13892c9f29409aeef85efb5bf, 0x3ae12521692b4728134553),
  (0x59b009c8da8b3125e6f9ef5be1, 0x87046f092d628e7a91a9ce8ad246d6f4385ef48ff7bcd9f48a6d312438ea3346b0f18da959c0a2ce6b45cd658b979c48c27b3bb093b4f09e1a42f14d6f1295ec8b39e1127d118b3a2b749d339cd681862f4ff6af82684576162bd9300d5da2a48a231459636be69cf19f142ab16c6a49a591924b4fc99ce4ecf6dc1),
  (0x2cd891c68c459892f37cf7a, 0x10dc6cd2edef7c388a6817f35a06157c13422bb0b1e358b6b3a2b736c556a4d2c8d27952893a6731295ecbe69cf08d9af2492d3f1673c233e2854d9c8e84ce72757b2605e6920919d014af495235768a91ab7ac48e1a4468c4e67b6e0bd5b635e29ade48a231459636a453698921c74024f87),
  (0x33e08daaf7459923122f9be8ceef85278b3c12aa4e928115b, 0x2d78a74098b1a8559de4acabd956a378496f7c448457510246a738d61b337deefa7ac151c5685ad628d2559a525),
  (0x59b009cd188b3125e6f9ef7be149e3c704aa495, 0x435ca6941535ab719ac4c3b5e1386f34a8915b0d5acd5b0456439127952893e88c49c4332b5b05d5e92a46aed157ab6c6bc535bc914462914da624871d4668d61e31b52b381459cd68b9acb1708d5bd62470d223462733db70567456e8b2c6d),
  (0x59b11ac490494, 0xea9b3b184decd586923d8237612b3db704de1c2ef14d6f),
  (0x166c48e34622cc4979be, 0xed8ad2a256f3c1ef3466fbdf0e57bc871abd2548d5da2a46adeb7ab6c6bc535bd229b4c490e3a49e54a094964567456e8b2c6d78d62da4e99cc9261cc2470d22346270093e1d19d014cf6dc1),
  (0x59b009c8da48c48ba50126c25559f2c6337ef7a, 0x1a6d62817715c8cf29a503577b4166b836b9be6ba7de42bbe68d359f4148afa8ff57c1343deaec4d60b628aec2cdef698def246e2f1c78cf8a1557b2605e692099edb826aed15),
  (0x1e2c027358092c91893a4a024fb37fbe157d893092caf8, 0xa9a13842324c3ce4e68b355f542cfbc2abacf4f14562d82b34e56f58a204ac3f022b956895cfdeaf49527ab6c6a453698921c7499a843),
  (0x166c027236892d27494049f095737ef7bdf0cd7562d5bf, 0x1b1359e9e2bde23fc5628ddef4396af70e958c1691252168a7019a1345539cf0243c535bd9edb8248a23148a6d312438e95f168cf9a9418cd6d2bc636a567145a8b2c6d35768a9ac3664495c424b0e42),
  (0xb3601391b449693a4a024f84ab9bf7bdef866bab16, 0xbe45382d29cd0b0ac6072d5ee1d24943bf4ad4973de91fe2b491b7bce0eade875092b884961c846b0d9978a6b7b3db704914462914da624871d2be2d19f3528319ada578c6d4ace28b51658da6aed15),
  (0x166c48c49b3ded5f735a, 0x156915cdfcaf6497)
]
private def learned41 : Array (Nat × Nat) := #[
  (0x59b009c8da8b3125a4e928093e49b095737fbe1, 0x2c2af70e97bd23fce696c0495c437bcd899ad87592c39089281a759e9e258a349256267a2b16c159a11e9ac8762be2d19f3528319ada578a6b7b3db704d5da2af18da959c516bde43a162d8d4b3c4d448a6d312438e89144628b2c6d),
  (0x1391b44aab3a57c9ace338f7d, 0x2f914e0b4a7342c2b181cb),
  (0x19f0027236a45d28093e12aaceb37ef7bdf02be55fab16, 0xb4963058a5382098ce269ce713bf3bdb8efbc857bdf4af33e8291ef61dd19ab93ace5d924623be2b146e6b0d99),
  (0x166c02712422cc49693a4a024f926c255cdfac715f6af9, 0x9ee46cd7936b37a1b39125af47f6cf8285bde5d89338181ef4d9c24cc1427b078022861c9290b41343654ac395d66ad80d6017715869258a877abea3fd15d858cf6dc112769e13c3485e29adeb38a2ddef876be68d34a68b373590ec7bc8742c5b1a96789a8914da624871d11ab7ac9144628b2c6d),
  (0xf16013ab64d6024b24624e928093e49b2cfb37ef7bdf03df62b8b16, 0x86cd66ad822b176559cf45bde1fdb5e84415e92a4f56d8d48a6d312438eaf34fa0f3ce3b),
  (0x59b009cd188b3125e6fd638afb, 0x35e4d9c89246c4f767c1429b59bd09290b4d7a3fb09a1b2a561caef784d559ab6035805dc572e262b0d24b150f18ad0769338182b7826e24cc147ad4c0022b6f5ef4c888ae55a57b87814d166e6b21d8f9a34d56b60babd2548d5da2af56d8d78a6b7a4e99cdef21d0b16c6a59e26a2453698921c7448a231459636ef7c3b44a4b22934b2349e54a24fa2312710cc4930e62356f5891c3488d189ccf6dc1),
  (0xb362471a3116624b, 0x86cc5623beb35304f7a64458a5c4a462e4deb5300af6c2c8ae39d4668f6515c9faf9ab4657c8792c6abc23785a3bdf0edbcd3e83de43a337a1cef3ce3b58b6352cf1351e358b625259149a591a4f2a5127d11893886649d339a453698921c7448a231459636a33a0295e92a46aed152356f5bd5b635e29ade4930e61238690093e1d9edb82468c4e),
  (0x59b009cd188b3246e6ff7c2255, 0x10aab1aa397be22416687befbdc231bcd5e12c2654e7a0f0a713ceb390ee58c0e5bde91fef79b3f17c7f08bd55f2df2c416f54628b6c0f29a2cd9acb1708d5bd62470d2234627466b69562d2df1782d578b6e41ac366562834f158b60acd08f4d6125def090579ad3167b6e0abd848d15db06f14d6f),
  (0x2cd804e68c459923737fbe1, 0x516a4e08196702c2692c610132794e68c24d9d1e402c3a07bd49b94e2b2c4d9a022cebd929a5eb894c3d0da1b9ad14dfb58a0d3c562d82b3423d3584977bc2415e6b4c5e29adecf6dc145963689a30cd5ec2468aed83),
  (0x33e004e8b7246abe44aab5c58b45feb38f7d, 0x6847be22456f3702fbdc2339c2099cf06694e032a2b5316b580c9),
  (0x59b009cd188b3246e6fc4aaf7b, 0x33d73bc60f59c83e5ce2d3ad60328a7959e5382099ef6c84e734a5f790af7be95ebde23fb3e8291ef61ec8b8a355cd4e7d66b5322f8fe117aabe8ac51badf2c416f5462b142db45b60794d166d62d2df3584978bc2b333db705e2db90afa43457b091a2bb60d6b491653a59c9de6daef7c3d5168520b56cf4),
  (0x2cd804e68c459923737e255, 0x8577de0dab3e82926b940cf7a9f329a607ade8e1d16cf94b78b4958b1e8155b7b62f1c7979a4827bc87b94e96719edb82afa43457b091a2bb60e779b6bbdf0f5),
  (0x166c02734622cc91b9bf, 0x1b48d14dfb1687142c5069c0a50bf158b60ade09bd66a8d9eb588935ab029ac24bb3d2cb8058740f7a9377bc3c20b3af64a697ae2530f859d3354ef36d77be1ea6b2c5c7ab6c6bc535bc8d5bd62470d223462733db7055ec2468aed83),
  (0x19f068c45b892091ab7fce056f9af653c, 0x2a951706f86d64f75cd0d211b35e6fbc8906ce9117be3422d6922d5ec2468aed83),
  (0x19f002734622dc91b9be12aef85ef6b7f8bfe702b7cb3c, 0x2245f7b4bdef92b33be6199de02614ec3e9af09c379a6e712386911a31395ec2468aed83),
  (0x59b009cd188b324689577c2f7b, 0x1121ef94597ded2face6f9cef82b2778aa4b3b0fbade6bdc56906737dc8117c7f08ac51badf2c416285b68b6c0f29a2cdac5a5be6b092f17856678b6e41acb1711658da46adeb12386911a31399edb82af61234576c1d6681c16b01945385f29cd68ba2d0a416ad9e99bd0f9),
  (0x2cd804e68c45992344abbe1, 0x170cb5a48b7ce05a14e81333bdafd3bcda8ade6bdc5e2d262b4b9cb787ca58b60fac50b6d16d81e5340bf9ad030be69cf19f142b79c48c7bc87e33db705168520b56cf42580e82be13f515db079bd0f9),
  (0xb362471a31166255, 0x56794f09467bdb1c8ba1145de569c5e2d24db155ab787ca2366bca2db03d62c7a179e62a36723a14d02fcaadb2cf786e79ad10014e9671674cd579a3376cd2edcef36d77be1fa6b2c5c56c5fd236437c8d5bd62470d223462733db7055ec2468aed83cde87c922b5a44921e6024f87),
  (0x59b1238d188b3, 0xcdf7bc06179a544ade246c569dd5629bf6d14da41687140149f06b34546f58d5f9ad5814d6125d9e965c02c3a07bd49bbde1e1059d7b2534bd712987f2ce0516735a2f9bd0f957b091a2bb60c915ad22490f335962e3d5b635e29ade46adeb12386911a3138049f0ecf6dc1),
  (0x379923916e26f37c1234964136, 0x26484dcd6a026b8712526e0122244049f0e4b4413),
  (0xb362471a3337e255, 0x40c938a2d0134c92ce05844dcd6b39a5f212536094e03296b019359a36509a8801a4b1352682d24b0c1f29a2cda2cb1b4de1c2ef14d6f134619924c39848e1a4468c4e58b00209b23c9ef4d953584977bc23a2bd848d15d9f04b44132458681bd8754d9da8ccf6dc145887f8093e1d168520b56cf4),
  (0x59b1238d18254, 0x42fd6f12340a422315ad5359d0258122e1da29b9a02699236868089bb0bca697ae6b2c5c37870bbc535bc9261cc2470d20127c391a3138dec3aa26ad4d1364794d6ac09ef4d946ced4667b6e0abd848d15d9f08b10ff),
  (0xb36013a2dd5f2f7f37c09b66ba48d12a92c826fbe1, 0x4b0134c92cea5644dcd6b3bc04c1252bc14e922d6b4d095bc55335962e1bc385de29ade4b4413),
  (0x2cd891c68c, 0xdceb3a66abcd19bcef36d77be20613510025860fe6f4404a68b362531022458684d6ac0a6b092e26ad4d37b0eabdf2445ef4d94f784741364792bd848d62c0086ced4645767c22c43fc8d5bd62470d245a14811a31396ad9e8cf6dc135962e1bc385de29ade024f87),
  (0x25a809e2b624f, 0xe2068a6cbace10109a1c4424ae1b),
  (0x166c027235092522f15b, 0x3211ce0b50d2180c472d7226703009344159edb824b2c2e),
  (0xb36cdfabe6b3bbe1, 0x4977bc2414d6047af35a62cf6dc1),
  (0xb3624766fc91935b, 0x13489301800d12a04cef2b09a1b2a2d1a8d6ad9e88d6a773465f7233a0299edb83bdf107acd5b04564419229b4c490e3a12331789235a48d16d6024f8778a6b7abd956915dc0068b104),
  (0x59b123b37e48c, 0x393933bcb1ef092f359108def883d6f2836b356c115910648a6d309198bc921c74af655a2345b589235a5e29adecf6dc14596368093e1d15dc0068b104),
  (0x19f00273471a348ebbe18ce2be62b68b3, 0x11fef79b12f7a1cbacf2142c60fc8e29bf873e3b739c16a11c380c48c7c2468de6),
  (0x19f002746cef856b66905a023deb4013a259124522d5bf, 0x2ab7de247bd604011f52ec4b81f225a360892afc459c1202d663f6bd2f82d688862b5af77bcd89),
  (0x2cd891c255cdfef855f246b, 0x1f21255f892e0fe459d1c68fa48f7de14babea6156b442915a48dade885a452c94920db648e8d748b24423d8ea99f4b2e4b026c45c4e004e108ca70be539a1617bd23fdef36257356ef59e57a47a2592cf9b756716cc68ed0278b6e423c34895e95d88aee007ab6c6a35ae416b07ccb14db1458885466b6948e5ae44ce06012659f09208c49162128b2c6d3458821a32fb919d014024f8767b6e0c562d82b3620ef14d6f)
]
private def learned42 : Array (Nat × Nat) := #[
  (0x166c48e12ae6ff7c2af9, 0x2909ac2fc0e705a846a71d1231f091a4431629b628b110a8ac5b0566c41de29ade6b2c5c3465f7233a028d16208472d722670300932cf849046248b1090127c3a2cb1b59edb8319ada5),
  (0x166c48ecdfef855f08b3, 0x8461385ad9cd01991e1b415f4de2fbc2abacf2144562d82b3423d3585e757c48bbe6a505eb081879a2e978c5ed9c537f0d5c5e64ae7ef36739b1cd0face7c76e7382d423870191a9c74495c4246c4df1231f092c07408d1bcc6b2c5c3465f7233a0295e95d88aee003458823d5b635e29ade472d722670300932cf849046248b1090127c3a2cb1b59edb8319ada5),
  (0x2cd891c255cdfef86b3a46b, 0x20e04957e24b83f92580c223e923d6343b8fbc4838de68a4e6a7aa6bd04c5346d55cd5bba3e1dfd67cdba68ed0279a6a234d35151e1a4448e8d747b18622bb800d162088b110e57b88694e17042b08eef9a94178c4bdc563531e29adf19ada51670480b5a19daf130f35811e56b60ea35ae4049046248b1090127c3a2cb1b6f35a62cf6dc1),
  (0x166c48e12ae6ff7c359d, 0x179cd5c5e67343eb23538e8918f848d221eaf89177cd4a0bc625ee6b023d158d4c78a6b79acb170d197dc8ce80a4577001a2c4108e5ae44ce06012659f09208c4916212024f87459636b3db706335b4aaf710d),
  (0x1389577c2af858bc56ca6c6b079d56fc5a224c, 0x50b2be8ab5f791e935a0489cf06694e09b095cfde4b0bf1),
  (0x67c009c4aa8d9df0abe09237be58bac6e2b65363581a416808b647bbce9e355bf, 0x12c4970200b9e5f17ac155c67a94df7891e8fa97625a360892c44459c1202d663f6bd1ce2d688856b07cd59e57a),
  (0x166c48e12ae6ff7c2248, 0x7c8494fde4b83f92576c3a3e923c9604d8fbc29709c21194e17c95f530b39a6475ad10a4569236b7a224b9ab7778c6d4bce35651e89648b407959f36eace2d98d1da046aed152341f091ab7ad1e1a4468cbee46740533db7055e95d8f56d8d46b5c8123a35d1ec618248231245884a2cb1b6f79b3f17a6227bd5b7a2bb800d16208f16dc858c452c66b694a68b37358c270127c3ad60f9a2b16c159b11078a6b7ac536c516221caf710d),
  (0xb36247095737fbe1, 0x2909ac2fc0e705a846a71d123889c562d82b36220b14db14588872bdc435e29ade6b2c5c2396b9133818049967c2482312458848093e1d1658dacf6dc1),
  (0x1be059e2be4d20b3e5ad22d9af4f7b, 0x17637bc3fb7bd070b5ea4d91ed2c579a6e7),
  (0x67c2344d1b9bf12523677c0b3c57c91b48d669059f2d016b4536, 0x85eaef682c571f7b37cd7491485d7de42bbe69f64d2040ecfa0a48bd507a3e1c591f4458916c117bd5d8ac596c491d878490d68bde48dc5e38f11ed3262ce784bcd2413de4455af0276cf880645a0171ac02ed629b628b0de6),
  (0x2cd891c255cdfabe6b3a248, 0x116123aaa0a6cb268fa0439bc16e855b91d5f436a8f877fbcd2413ef215df35186f7849767d67dcd7281a6b0b3735a0bf29a88b2d6158967cdbab3c93134768111a0f848d5bd6f34d4469a6a2a3c3489e29ade68cbee46740533db70515dc0068b10446b5c809208c4049f0eb3a6fc9de6daef7c4511658da48b109),
  (0x19f1be057cc568e807178ae2bf7382b16, 0x34dc570125f790af5ded0567d0525e69209ef5316f78a37),
  (0x67c0940d1b9bf46c93477c0af98ad1d00e6c71759f2c70eb515c58c2bf5f38476, 0x5d413d9b39ef0904f7abb1bcd71e5ef0fee2f0f50d7a39845841fac5446337cd74cf857b),
  (0x166c48e12ae6fd5f359d, 0x7a845841fc5e38f162a23179a482cdf35d3de125d9f1b1535836509a19511d4465f3469aaf823357d00a2c5b0062b50e075823b58d3f52cf2474d5d85a714dfc3585f81cf2af0e687d673e3b723870191a9c7448e22f5bca0d8ac6a61acb17049da784f0d2178a6b79a2c4111ad720472d722670300932cf8490462024f8767b6e0c6f0b45e35ae2b3a6fc9de6daa2cb1b4916213bdf114),
  (0x19f002712a89291b3be057cc56c490b3a59f01222b8f7d, 0x8007144a336b27b91c1fac8d9af202c3a03674790b3b5a04d88e0490b2548a2f835e8feca70be57bcbb19cd0b08b43690da1b9ad14e20),
  (0x19f00273468954495be08ad94d88d669059d2d02b3cf7c, 0x11fc4b898e3486f02e7006c4957e2914b2545c4e012c09b0a7041339c4ef57d021a46070d1f445919c16824761e677b71c921ad0fbc85747b070defa57859d26ecfa0a44577002c60e21629b628b0de6),
  (0x166c48e12ae6fd5f2248, 0x47f1a437809715b69145435cd1d5092afc4921ad08f68d716759712395519e9888918ad97ad09bb5681791713804b075dade32e14e17ca2b623739a1617bd88e4668c0963071159c2fa58a6d8a3d12c808d1c4b3e6dd59e498ace2d99161bcc68ed022341f0a3c3489eadb1a8d41a86ab5ffb4d3514d197dc8ce80a67b6e09a2c4111ad72024823159d37e22cb1b491621253a59c9de6daef7c4522b16c0f14d6f29a2cdcd6309eb36234024f87),
  (0xb36247095737eaf9, 0x3a8c670b173bdb8efbc857bdf4af33eb3e5ef4396b183f28cd12122c36c4e31204b14521ace0d89c537f15f40286b0bf039e55e1cf8edce705a8470e0323538e891c474d5d85a73409c29a2cdc562d826b184f59b11a78a6b79acb170d16208472d722670300932cf849046248b1090127c3a2cb1b59edb83bdf114),
  (0x2cd891c255cdf91aeb3b35b, 0x18451f0efe4b44dc7cd484092afc5eb8d015de85e2585e194f2b3e2b84d53dea22bde1fd8b3824337c3bed7a93616b433b5e04ed16805c13436529a2cdb3db7051ad721bdf1147bd5b7923a35d1ec6182482312458848093e1ef35c791785667bc1f22bdc47915dc00f16dc859f36ea3d12c8d1da048f0d227ab6c6bc535bd629b628b0de65ac2b12cf24c51658da68b104),
  (0xb3601389555b3be07be9246f386905a02c5de7d35a, 0x1a00a7959ef5c9089ef1f4be69dfd1f0daa534a06aef42f4d7022e2b84d57bc3fbcdf0efb5ea4d9af130ef34d4469a6a2a3d12c9eadb1af14d6f),
  (0x1389551b249359d45722b6d7d, 0x5f229c592ce6824d228be0ad6c1d),
  (0xb36247095737e46b, 0x2fc49604d82ceb2e1254c714e08259e9abe4b81005ce2014e734a5eb08ad19c551bde1fdb5ec48563071159c2fa8ac5b0566c47e6b224115a65cade09bbd69551e79c76f18da958a6d8a3d12c967cdbab3c93159c5b322c3798d1da048f0d227ab6c6bc535bd5ad83a8d6b9029d2ce4ef36d77be22848e8d78bd3113deadbc920db691648847b18609208c4916212024f87459636de6b8f22f0accf783e457b88f22bb800d16208f16dc8),
  (0xf16013a2c337ead9df02be2f382493a01cd8d62f5e8ae5674eb4b16, 0xca82686ca4743259ac2f3abe245df352115de0498ae13512b9fbef787f79be1df125710b5e8441af05404b0e427bd5b79c537f08e1c07158d4c),
  (0x1e2c68d46cef81efa73639f1acd638b17, 0x3fbbde13535e8e622b8ec28b083f),
  (0x59b12384ab9bf, 0x448ceb047759ab608ac0d8d67115af787f6d7a11058a892456a1c2b7826ef5a96b7ac2063d70cd9634fd4714dfc3585f81ab8bcce7957873aab339a1f59cf8edce705a8470e0323538e8918f848d224579ae3c8bc2b33deadbdef07c8af711e8de168bc6b5c5674df93bcdb5def88a11cb5c95ad83a4ce06046b5c80932cf849046248b10978b6e41acb1711658da024f873465f7233a0299edb82af4aec4577001a2c411eadb1af14d6f),
  (0x19beace9a416788d957cbdf516cb5c, 0x9c379a6e76bc09dbde264d6b16148f61b4),
  (0xcf812aef84490b3c02409291b315aacfa2da2bad7b, 0x2c638a2f09b593dc8e0fd646cd790161d01b3a3c859dad026c4702482a194e81327788d0b5813b48a3b28b43690da1b9ad14d53),
  (0x59b12384abbe1ace89215f2f7d, 0x3780d2008a91454329d0264ef2a355f0f7e91a2dc47c38b3e702d091d878490d68cef68223da64c59cf0979c48c7bc373b3e237ef349c2d79127adf272c6f213e2b491ab1a4d1ade110ad6c49916805c5340bf9ad58122bb80337a24a68ed024786912cf9b7408d1c48d6b9012411892297d88d5bd6024f87ace48a4560705629b628b0de659d45891a0f84d197dc8ce80a67b6e09a2c4111658daf14d6f),
  (0x4948f9249c5f1f3a536, 0x3eca3e1c5922d82248ec3c),
  (0x166c48e12aef84490f7c, 0x38b123a0891f491e8f87bf9bd0d2bef120d5f00c335e8269ad05f94d44a5f34e78cf8a1529b2c9bde15122b5af6156d0ebcd553c5eb67eb79c1c490d6847b070def11fc59d26ef34d4469a6a2a2bb80337a24a68ed022341f09a32fb919d014cf6dc14786913c535bc49046248a5f62356f59a2c410049f0e8b2c6d),
  (0x2cd891c255df0d6744915bf, 0x1714d166d1682773589876bc270ad62c2af34a88b5a2218ad6bdbc535bf37a24ab3e6dd2341f09a32fb919d014cf6dc156b60ea35ae4049046248a5f62356f58093e1d1658daf783e457b8943dec4a915dc0068b104),
  (0x1a411ee491ae06785f3a53c, 0x55cbe72a651f0f32f5a554)
]
private def learned43 : Array (Nat × Nat) := #[
  (0x166c48e12aef86b3a248, 0x2ae51f0daaf9c2559ac2aacef9864a76258f9a90ecef2ed5e69386f393cad791278de427a2d00bab7c9cab1a86a29a05fc5692366b59ed5bd12b24746bbde0f911ec618af71287bd89556724522b03828d6b9058a6d8bceb7dde35ae28f44b2124118811a38967cdba8b0de659d4589a3b408914bec4683e12356f5a2cb1b51e1a44f56d8d78a6b78093e1cd197dc8ce80a67b6e0a2bb800d162099bd125),
  (0x2cd891dbe157c9232b7ef7d, 0x60126134933b4300d12a08b083f09a2a99cd1a9d62931735ab020127c39a32fb919d014cf6dc134588222d1a8d6ad9e915ad7b),
  (0x33e004fbe112491a8924f7c, 0xf2a45afb4e687d717ad9f34860311cb5caf788fe4ce50d),
  (0x4e249235245e2ba4d1, 0x1ba9ceaaccd2180c472d72),
  (0x166c48edf089255f224b, 0x6a9b45365d6756904d0e2212570d893018099e26115a48dade8973dec4bd229b4c490e3a245118bc535bd9edb824b2c2e45963691a06b4049f0e68b104),
  (0xb36013895737dbe1124a3655f248d58d56fceb8f7d, 0x1511ef0eed79a4e127b0ad35e1d248e86548b02db09a2a994d02fd62931735ab0212769e13c3485e29adf15ad7b),
  (0x19bedf0ac615f77bf, 0xe78cf8dfe7cd3fdc5e057ef3554f17ad9f),
  (0xb36013895737dbe1124a3655f248d3a02c69efb5bf, 0x226475aa7b),
  (0x166c48e12aef86b3aaf9, 0x1699ded047ce0b1de7123163477acf8d427bc51ba2c36c637872cb140eeadf0559c6a6ca2b491b5bd1347bd23fdef44cd5f04671584de58c5701abb0b562d80273aab339a1f59cf8edcd617e0472d722670300932cf8915ad224913178a6b7c668d61e31b52b385e929c2f94e6b45c96585d9bd12523538e9acb1711ad4ee4681ad3458821a32fb919d014cf6dc138a6fe11c380c48e25a024f87),
  (0xb3601389551b2ad9246ac6a2b4d7b, 0x2db29a2cda2c1d25628541358987),
  (0xb3624709577c359d, 0x54ce779769f389dd79c15457c40ed6f82aeb79af6f9a90e8ad2a25e69385af226cf5a96b8ac26f2c62b80e7556673e3b73582eb91cb5d891d1ae248231357179bdeadbdef07c88f630c2452ad2bdc4d4e29bf8ad6dc646b53b91c380c8d4e3a4681ad1238969acb1711658da8f0d223465f7233a0299edb82af4aec4577001a2c411eadb1af14d6f8cd1ac3c636a5670bd25385f29cd68b8093e1c96585d9bd125),
  (0xb3624709577c246b, 0x130a7408b3bc95948d08d2bd8c311ed1ae48e1007be22412e0026fbdb2824abf18de427ae695cf37d78a4b026c58d4352c61d25629b628f44b259f36ea2c379967516268ed0247869122bb8022b4ad119a35878c6d4b5e1386f358a28d6b903486f02452c94921ad0248231245351a2d18c0e7067e472d7226703009344159edb82b580703458822d5b3d11658da2ceb2e67a6afbd60a8d670bd24b2c2e7ab6c6c562d82b3626ef14d6f29c2f94e6b45f37a24a024f87),
  (0x59b12384abbe1, 0x890f7c855bef6ca2c68ef637872d9be5714583a49c6a6c8e31204b18ae038a6fe2bd8bccd617e073aab339f1db91c380c8d4e3a2463e123489c235ae4049046248a6a345a3181ab9030e7067e472d722670300934415af09c315a5687ac151ad601c22b16c179ac51acd89bad5b3d0d658b88b2c6d3465f7233a0299edb82af4aec4577001a2c411eadb1af14d6f8cd1ac3c636a5670bd25385f29cd68b8093e1c96585d9bd125),
  (0x33e004e255df03675f3a5368df89208d669059f092962ef7a, 0x2b3ca790613ded8e48d49045e081cd210ba914b2f47c38b245b0462b4cb86d8aad24761e12435a2b79a2446cd7947b4c98b39e12f3cc546ce474),
  (0x59b12384aa248, 0x5547ad09b923a35eb78cb88f65cd8ad2a23de44e9629b628f44b2124118a4e9d056792628b0de634768112297d88d07c246adeb4786913d5b635e29ade68cbee46740533db704d254e6f9ab0fbcd19b94e9670a6817f35a2006cd2ede6f44955b17f48d90df0127c3c6f0b45e35ae2b3a99c9de6da9a2c4111658dbbdf139),
  (0xcf8013a36cd1bbe06cebe76f3ab3c29b09248d8af9, 0x20fd628b9c8b086157c119c56a1c1634fd46aec2d39e55e1cd0272b79a246b0bf02396b95e798a899ce4ef786e78de168bc6b5c4e29bf8470e03),
  (0x2cd891c255, 0x4deb790e0f5a96b39e55e1ceaacc8e5aed15a54424746b89208c4d5c5e6f783e447b18612295695ee278714dfc23870191a9c7448e2765340bf9ad1002cea672f3466ef9ab0f6cd2edcef36d77be2739bd12567b6e09acb1711658da8f0d220127c3ab62fe91b21beaf4aec4577001a2c411eadb1af14d6f),
  (0xf1629b80bd678f5a9adcd7673bbe1, 0xe281686d20149f05a29aa759a2a38ad246e6f0c26b78060538acb),
  (0x166c48e, 0x3691a29c402d0e288ac5b0014ae32b3546d9bc337def89f14e2b2e7342c335ab029ac24bde69b9d5ec618f58d5f47b17e2ce2d9967516268ed022341f0891a5908e5ae44ce06012670db3d2cb8058740f7a9377bc3c209a25a44952142cebd929a5eb894c4f515dc0068b1043465f7233a0299edb824b2c2e459636a3c3489eadb1af14d6f),
  (0x2cda2b646b, 0x1c40d14d7f59c5b323439151658da68acfd3463d3a33afa491a27ecf6dc1),
  (0x59b6f844aa027236abe737f5bf, 0x52dbef0aad9f566f59e57a5cd5bbacfa5a89703e424a8034686bf84e108c9604d8d14e209cd049bd6357ca7019ab3883c58a4c5ce781222b5af66b2c5c14646233d1a31eadb1ad7a9d3bde6cfc5e9889e2db908d6a5a56b635cd6ac09ef43208cebe924689f933818049a20b158b60acd883bc535bc96585ccf6dc1),
  (0x59b6f844aa027236abe737e6b3, 0xa3958d42a96687be379abc258a579cf41e2ce43b8d658b88b2c6d7bd0c83df116c515a2228c8c44675f492344fd9edb8319ada5),
  (0xb36df0895404eaf9cdfd6f962eb3c, 0x1f225c59b84e108d7356ef39a09359f4b52ce10104950064b075d67d52da3435fca74b38fbc17b68a6a9cef2565eb588828c8c47be22db3d1a31eadb1ad7a9d3bde6cfc5e9889ef4320f16dc846b52d233afa491a27ead6c6b26703009344162b16c159b10725961733db7062b491af14d6f),
  (0x2cdb7c225501391b55f39bf, 0x26c2580b614e132851cc72258264014264092ad20b34860b3b14358a6cc9ac450ab7a283158b60acd88392cb0b91658da8f0d2278a6b7922b6851ec86228ad11146462233afa491a27ecf6dc1),
  (0x166dbe1013d6fc26c46b, 0x123d1f52ecfbc5c825a26e457b748495a2cb5a22168a6bf89a0bf167cdba8d0e4534768122cb1b51e1a44f14d6f34567e9a31e9c91d1ae248e3047b218a33afa491a27ecf6dc1),
  (0x166c46dace84d8a7897b34c9b4c96424c, 0xac00467a32366bc9ad151cd9d1e40286395ac4ce89b213451c2d84b4b9c5ab67a23c3489e29ade28c8c447b218a33afa491a27ecf6dc1),
  (0x2cdb7c225501389215f35bf, 0x151d6b16146b486c5ad11092d137167d2d424b1462584a49b406c9630eda6967e32348a2b463600d60176978bbd29d2ce2ce87fd62931779a5449de43704d154e2b5af64b2c2e9ad5813de8640a68b373584977bc29cb3db7063346b0f18da9acd151bd6357d67028b39ad1735962e33d1a3119d7d248d13f7ab6c6bc535bf37a28846adeb),
  (0x2cda2ba46b, 0x1aa6d14d7f59d458a3439151658da68acfd3463d3a33afa491a27ecf6dc1),
  (0x11b6b3ab5d34c92dd2f653c, 0x151d6b133a6b481c),
  (0xb36df0895404ead97ad456d63453d, 0x1cb6339aa0d7cba2cef2e55f7b4beb39be73be6199de026235a96a2f8342f7c45b4675f492344fd9edb82f16dc8),
  (0xb36df0895404e46d57cad74d32b16, 0x5dede69b9d2f2292b3a9ab29d8a512d2e70495c42b182d28ac51b92c3908d61b32b56cf42596173de14e59edb82ad6c6b29c2f95668a8deb1abeb381459cd68b9acb1719e8d188cebe924689fbd5b635e29adf9bd144),
  (0x166c25501389215f359d8aeac5d2f6b3c, 0x17848e0bf27148ee4686bf94e96722b0382d14d539de4ac8a32311ef88b68cebe924689fb3db704d2cfc6469148)
]
private def learned44 : Array (Nat × Nat) := #[
  (0x2cdb7c225501389215f297b, 0x2aad6724533bd1f315826c8ce1e112c05b0b792fa28e63912d47400a13204956913be95f59d8a62c61db496585c8b2c6d47869123d90c4515a2228c8c434567e9a31e9ca70be4f18da9acd151bd6357d67028b39ad1735962e33d1a31eadb1b9bd14435805dac5452cd2cfc64691488ad246bc535bd6b4d095bd1477be22d94d166e6b092ef785394675f492344fd9edb8246adeb),
  (0x166dbe112a809c490af9, 0x9148ac13656715549602d99de8cb14731cde736a005099024ab489df4afcef1549674dcf79abbd4bc8a6ac5452cd2cfc64691485ad3424569236b7a28e5385f29cd68be6f45126b092e4b2c2e459636a3c3489e29ade8f64317be22dc5e1599ef0a72f16dc81456888a32310d159fa68c7a74675f492344fd9edb8246adeb),
  (0x59b6f8737e46b, 0xd8a9ac08f33e3546b356c0d1808f8ac8a02343915e29ade68c7a74675f492344fd9edb8319ada5),
  (0x59b6f8737f59d, 0x510f9a94167c6c53c625ee6b023d158d4c78a6b7a33afa491a27f19ada5),
  (0x6be809e2b8b16, 0x70f092b8855ac2204b0e42),
  (0x59b6f844aa02757c456eb7e24c, 0x19a53826c9cf02412c361e6b550e4ae7ef56b70f2c545462b5af6d7a9d3bde6cfc5e9889ef4320f16dc846b52d233afa491a27ecf6dc1),
  (0x2cdb7c2255013abe22b75bf, 0x52dbef0aad9f474eb5a221acf2bd3d6357c968d82b3e96a59c202092c5496b07ccb151518ad6bdb3d1a31eadb1af14d6f6bd4e9def367e2f4c44f7a19078b6e4235a96919d7d248d13f267030093441496585ccf6dc1),
  (0x2cdb7c225501391b737eb16, 0x5dd2c6a8e5af974459a1efbef708c6f35784b099539e0cd29c4f3ac623f15adc3c24ae2125872122c36c4d61b3248ada18be0d0bdf116daf53a77bcd9f8bd3113de8641e2db908d6a5a4675f492344fd9edb8319ada5),
  (0x59b6f844aa02757c66fd62e24c, 0x1cb9674860d7cba22cd0f7df7b8467780982584ca9cf06694e9d74a704d84b0d872573f7ab5b8791658da48ada146b52d45f0685ef88b68cebe924689fb3db705e2db9115a48dade8a9c562d82b362a0f14d6f),
  (0x166dbe112a809c4919bf, 0x166e4b81f267d52d84e108df7852eb9ab779cd323acfa5a967080824b15557d4c2ad6885162a2a915a48dade8a9933818049a20b158b60acd8a833db70496585c8cebe957a57622bb60c915b4248d13f7ab6c6bc535bc8d5bd6af714e),
  (0x2cd9afa25501389215f119dadfac5d2f624c, 0x1292b1876d34b3f194e9670d60176468d029de43714d02fc961b0e68e2fc9ad54392b9fbc4d1a2cad6e1e4786913c535bcd18f4e8f64314675f492344fd9edb8246adeb),
  (0x166dbe1013d6fd68046b, 0xa5b7de2e433eb3ee2bdba535a55368a6bf84d45151a1c8af14d6f3463d3a33afa491a27ecf6dc1),
  (0x166dbe112a809c4915bf, 0x14433e3629f340c33585b09ad2a984d13709690d86b454757c0f01a59f8c8d22b0b58b0a5ad110acfa5a84962ae978bbd58a8a8de695122b5af64b2c2e7bc29cb5ea74ef79b3f17a6227bd0c83c5b7211ad4b4cf6dc135768aabdc53a3346b0f18da9acd151bd6357d67028b39ad1735962e11ab7ad9e8d188cebe924689fbd5b635e29adf9bd156),
  (0x59b6f86b7d79f, 0x1888b3a1ff7ad0aa4ef36a0d658b8cf468c7ab6c6bc535be2f0accf785394675f492344fd9edb82f16dc8),
  (0x166dbe112a809c490b16, 0xd917cd07233e09dafbd744f9cb866be3592d6c5255f03c0978bbdbcd361acea6aca762959bee408ac15012d2e715adc3c24ae2158c16912c3908d61b32b56cf42596173df116cd5da2a5385f2acd151bd6357d67028b39ad1735962e11ab7ad9e8d18f56d8dcde8ab1a59f8c8d229115a48d78a6b7b5e0d92f3a2b55bd15946b52d233afa491a27ecf6dc1),
  (0x166dbe112a809c49024c, 0x12fa5bc3c212d4742c61db5674e5c9788cb8ce47cb5f2e8b3bcaab7ded2f9df30ccef0132b3922853a75d8ac13612c361e6b130e4ae7ef56b70f22cb1b4515a2228c8c48be0d0bdf116de2db90af714e29c2f93c636a567028b39ad17cde8ab1acb170d2cfc64691486bc1b25e745691ad4b48cebe924689fb3db704d60828b1515b2356f5c569236b7a2b2f14d6f),
  (0x37c22558ae9a6567915a35b567c8e697b, 0x4c9de23414e97856b0a8e7148ee),
  (0xb36df0895404e248, 0x4eccf8d917ce54cbe6a43b3bd19779abbd4bc8ae91c17e6b392288d0d7f35a4364560705a29aa6f5ac44adf27292d15e1675690b3e96a1258ae2d6885162a2b779d15a34b3f191a45222b491b5bd159acd151bd6357d67028b39ad17cde8ab11ab7ac96585c6b2c5c1464623de86419edb82cf468c4675f492344fdeadb1af14d6f),
  (0x2cdb7c274039e2b64e2eb16, 0x2ee9af97451bc396bef2051c6a6cab7c156b1a3bd8ad08822c36c5ef88b668acfd3463d3b5ea74ef79b3f17a6227bd0c83c5b7211ad4b4cf6dc17ad6222ce8a4cd658b8cf468c4675f492344fdeadb1af14d6f),
  (0x59b6f844aa027, 0xc024ce0b26717001a9b688e86541345533ad53db3ea96eb7891afbc5c88ad077457aa4962a2bf35aa8738a6fe1ac175d5adb8c73aab339f1db91c380c8d4e3a24715e2396bb123a35c491c606b2c5c4786913c535bd1ec862d7a9d3bde6cfc5e9889ef4320f16dc846b52d233afa491a27ecf6dc1),
  (0x59b6f8404c248, 0x14d23341049ac6c513422fd9f0c4a4ced7068c6c025e2ef4ef0f740320fa1265d6c668d62f34a8959ab6078c6d4b4535fc0d0e6b9bd14f8ad8a445645016716ccb3a8b14687229a3b4088ed1304685bc459636a3c3489e29adef7853947b2189a2b3f4d18f4e8cebe924689fb3db70492d63a24908f),
  (0xb36df0809962d9bf, 0x1774b1a7776be5d11e6a226fbdc231bcd5e23c205ce78078e707e4b188fc8cd6d29a2b3f4d18f4f17c1a17be22db5ea74ef79b3f17a6227bd0c83c5b7211ad4b48cebe924689fb3db7048e5aec48ea95124847a3c3489e29ade8b0db156b6e311ab824d61b32247161),
  (0x2cdb7c224d459ab662b735b7ad24ea33ab3d, 0x1d60d7cba2cef2e55f7b4beb39be73be95f9de2a93c535bd1658da8d6a5a34567e9a31e9e2f8342f7c45b4675f492344fd9edb82f16dc8),
  (0x2cdaf3d15b7ad67016797e1, 0xa5cf9c276ace67ab3e36473bc9cef9a0e47be22da33afa491a27ecf6dc1),
  (0x59b6f8404cb16, 0x10c4b40655ac3728ce936ce74f5d3bc72e5ad35935f2e8afbe2c8978bbdbcd361acec58f37dc8159a2a38cd1ac24e0531eb1abef18da939c216ace020a735a2f9bd1629ac4c3c560a81af06c979d15aade6bdc568440065bea6b4ac456b6e323435fc8d5c12d14dfb4586d89ac36656ad9e84b2c2e0460aab3d1a31eadb1a692a7334567e9a31e9d1658dad7a9d3bde6cfc5e9889ef4320f16dc846b52d233afa491a27ecf6dc11256a4125ac748e5aec48ea95124847a3c3489e29ade247161),
  (0xb36df0809b37e46d, 0x3ab0ce0a88d7035539ac520196fab3ea96d1a1afefbc2ab68a7103d6357eb3caf4b9ab7759c0f82cf92141182aacf468c4675f492344fdeadb1ab1516536739b11b3cfe2b16c159b15078a6b79acb17048e2c2cf6dc1),
  (0x59b6f8404d9bf, 0xc48ad2469e6a226b7809047840b9cf00f1ce14866b550e6b05d756b6e311ac59a2b16c159b1506bd4e9def367e2f4c44f7a19078b6e4235a96919d7d248d13f67b6e091cb5d891d52a24908f4786913c535bc48e2c2b15165),
  (0xb36df0809ab7e46d, 0xa219f1b14f9a0619ac2d84d6a9f06682586b45475ac5852d688855f03c0b3e48535768a9acb170d2d0f446885c1238b0925ac7449211f59a2a37ac6aface020a735a2e4b2c2e1256a433d1a31eadb1a978bbdbcd2a2456b5edef0a728cebe924689fb3db705e29adf9bd167),
  (0x59b6f8404d5bf, 0xae058c46a1ce9eb89607ab3bc86e19a53e4d6aa1cd60baead6dc62358b425e2ef6f34a8915ad7b7bc29cb5ea74ef79b3f17a6227bd0c83c5b7211ad4b48cebe924689fb3db70492d63a472d7624754a892423d1e1a44f14d6f58a8b2c668d61e31b52b380829cd68b92cb0b8495a919bd167),
  (0x6f849326998aeacf0d6d15aacf80d44a697b, 0x4db9de2340cea78d6b0a8e51473f),
  (0x59b6f8404c46d, 0x13b33e3645f39532f9a90ecef465de6aef52f22d425040f0196faa3435feb392295be4e568a6a9c560705eb58886b4a6c59f242ace8460d658b808c1557bd0c833db704d2d0f446885c1238b0925ac7449211f59a2a37ac6aface020a735a2e4b2c2e1256a433d1a3119d7d248d13f7ab6c6e6f459ef3a2b4b5a2148ad246d6f45a5e29adeb15165),
  (0x2cdb7c2026, 0x23516305029788cb8ce47c9ef12633bcaaa47a26d9df4ef5672450e741dd1585219ac4c39ac175d5adb8c46b16b6bc1b212c22a2f3a2b515a48dade8b4bc636a4e7085ab380829cd68be6f459d62a2ca2471612396bb125ac7491d52a24908f1256a412cb0b91e1a44f14d6f46b52d233afa491a27ecf6dc1)
]
private def learned45 : Array (Nat × Nat) := #[
  (0x166dbe1, 0x91b15ad53ade0182ce93226b550ed14d7f01431cab5b8791a1ae628ec6512548514d2f5c4a62c002516c6bd4e9def367c96585c8b2c6d4786913c535bd1ad4b48f64311456888a323122f4c44f7a1904675f492344fd9edb82f16dc8),
  (0xb36248892562f15d, 0xbae46a9e13580772cf1970d658b95bc1377ad6222cea670d159fa68c7a767b6e0a2cb1b59e8d188cebe924689fbd5b634e7532e472d764786913c535be779b6bbdf16d),
  (0x2cd8492b17bce11b56b497a, 0x7026ce73667c14411b3869f352106b48c73686e6d77a1796b89bad14e318ae1355ef27fd2f46d79be5797bd0c833db7077be2dab3e4857ae61c2cf2784d658b8cf468c4675f492344fdeadb1af14d6f),
  (0x2cd849269958bde708db59d, 0x6c54d61c659f051033412c7cd1a69ad151d5f03c097916f5ac2b1233afa491a27f9bc337def8b69abb4556793c26b2c5c),
  (0xb36013092562e46d, 0xee8ce26d273917c5144f858d3df25ea7fc4a081e032df5cef2e55ef11591a1aff59c2fa68a7104562d82b362e0f58d5f59c0f82cf2784d61c126b2c5c0460aabde86419e8d18f56d8d8de168bc6b5c56753393bcdb534567e9a31e9d1658dbbdf16d34b43d11a217092d63b79a5448ad8b7123aa5449211ef785394675f492344fd9edb82f14d6f),
  (0x166c49958b9acc96473e, 0x13fe97ab9dbde1352c69faa2b8ec2f14d6f7bd0c846f0b45e35ae2b3a99c9de6da9a2b3f4d18f4e8cebe924689fb3db7051658dbbdf16d),
  (0xb36013092562f15a, 0x46a2c61d7d2f0af319ab18cdf5114f78fc0e7a2e44b03d519a38cbc625eeb356c024ad4824b58e91cb5db37866fbdf16d3582eba3c348a6b130ead6dc62358b8b5e1d7af34a8915b16e24754a892423def0a72f14d6f46b52d233afa491a27ecf6dc1),
  (0x59b0098492b17, 0x2e366b90335de8339ad543c571dd1af53a679c542bde694e77b49e7bc7e047840b9ce01e1cf45c8e70a424b05e88ac8b99ac175d5adb8c46b17146b52d45e9889ef43208cebe924689fb3db705e2db913bcdb5def8b6892b52092d63a472d7624754a892423d1e1a44f14d6f),
  (0x59b00984939be, 0x1f81cf25de7bdb1cfbc21dbcf24f9ab8bcd5f5024d786c357b373a6698aef3466e8d6a5a8bc2b33de14e5e2db90b3a99c9de6daef7c5b4d159fa68c7a74675f492344fd9edb828b2c6d257722092b52093051c472d7624754a892423d1e1a44f14d6f56b6e311ab824d61b32b15174),
  (0xb36013092673ed7d, 0x112697a9ff5ad2fbdef1da0e787e0b3c60325a2e04f7b64c67054519a8fc5ac101ce6824eb7826ef5ac4459d4ce4ef36d51658dbbdf16d24b58e9ad2b116ad9e8032df54686bfb4537ec1182aab183f239c01e11cb5d891d52a24908f4786911a2b3f4d18f4e8b0db1cdf551bd6357d6707b64b2c2e1256a433d1a31eadb1af14d6facd6a64560a81af0ebd79ae3c8bc2b33de14e5e2db908d6a5a4675f492344fd9edb82ad6dc62357049ac366562a2e99bd175),
  (0x59b009849339f, 0x65f39bc39decf559e301d67115a7bdb217bc9d3bdf201b5ec5d9eb1abeb383db25961745e9889ef432024ad4867c1443e6a60ab35a991582a06bc3af5e6b8f22f0accf7853978b6e4235a9695adb8c46ae093586ccac545d337a2eaf5ac4459d4ce4ef36d77be2da68acfd3463d3b3db7051658dacf468c7ab6c6bc535bd19d7d248d13f),
  (0x2cd804c249, 0x441af53a715adc0bde694ce745dd5adb8c46ae093586ccac545d11ad4b517a6227bd0c83c5b722b7826ef5ac4459d4ce4ef36d4d159fa68c7a767b6e0a2cb1b59e8d188cebe924689fbd5b635e29adfbdf16d),
  (0x166c026, 0x38c8cd04126b1b144d0a2967c1441de8ae1f34e757bc26acde19bc5738c449975b79a544acd5b0346b7e5a29afe0687358ad8a445645016792628d0e4534768111da2608d0b782471784786913c535bdef0a72f7a19047b218c6f0b45e35ae2b3a99c9de6da9a2b3f4d18f4e8cebe924689fb3db7051658dbbdf16d),
  (0x2cd8492b17, 0x180499c164ce57b03536d11d0ca99f05101343653ac11dbe69ceab356c115c7618ac2909ce0b50d60baf9bc3379ac4c3b5e1d7af34a8915a87038a6fe11c380eb7826ef5ac4459d4ce4ef36d4d159fa68c7a7459636b3d1a31eadb1bbdf16d39e55e11cb5d891d1ae248e3047b218a3c3489ef0a72f14d6f46b52d233afa491a27ecf6dc156b6e311a9c7404a2f26b2c5c),
  (0x166c249, 0x456ace0d8def274e2b0540d7b15158a8bd35e1d7af34a88f58d5f8ad4382ce0b78e29bf8ad6dc639e55e1ce0b508e1c0646a71d35962e3de14e51ad4b4f7a190ade09bbd6b1116753393bcdb534567e9a31e9d1658dacf468c7ab6c6ef7c5b48e5aec48e8d712471800945e51ec8628cebe924689fb3db7051e1a44f14d6f),
  (0x2cd962f15d, 0x75d29d2ce12c200c4a5ae624a54b4686bfacf1971a29b704b2c2e14646256f04ddeb5888b3a99c9de6da9a2b3f4d18f4ecf6dc1459636b3d1a3119d7d248d13f7ab6c6bc535bf7be2da025179),
  (0xb3658b89356b497a, 0x2364ce06067c1440933889f352104d0d9725a44b577a179a29c62b5c4dd8ae1355ef27fd2f46d79be5797bd0c86f7c5b6f34a8915b17c7bc29cb3db70567d2d4f5cc3859e2a592cb0b804a2f2cf468c4675f492344fdeadb1af14d6f),
  (0xb36cdfacf92f6f9d, 0x39151a1afe4687e368a7189a587822b8e74af834d78a6b79a31e9d19d7d248d13f67b6e09abb4548d5bd624717b),
  (0x59b2c5eb3a24d, 0x34088d0fc668e77f34b2a3a3e1844d690d84b44dc09a1b2cd636299f0510f9b17e4bc8bead61589678a964b2c2e478691123a35c491c6002517947b21891ab7ac48e2f79bc337bcd2a2456c5f1ef0a728cebe924689fb3db705e29adfbdf16d),
  (0x166d59d12604d8d6453c4bdb470a7c97d, 0x4bf12c4519634f7c6d05868de168bc6b5c56753393bcdb534567ea2cb1b77be2da46adeb34b3f191a3408d1c5f8268d163463d3a3d90c519d7d248d13f67b6e0a3c3489e29ade24717b),
  (0xb3658bc5692f6b3e, 0x361c95cfde4b0bc357b5d8c5709aaf793fe97b18029e567cf7a88b37d63119a30268d6fcbde86423785a2f1ad7159d4ce1a2b3f51658daf1897b09a1b294e96704a57af3bcdb50128bcac61db4d2cfc6468d0234717e09a3458d18f4e8f64314786911ac02eca6946d35898756b70f092c5fdaf0ebc8d6a5acde19bde695122b62f8f785394675f492344fd9edb83bdf16dacd5b03c535bc8d5bd624717b),
  (0x59b2c5e2b497b, 0x4a4c66ac609602d99bea2214731ccf7980c05066ab3d18158c3b6a2cb1b4515a2228c8c434567ebc625ecd6017646adeb34b3f191a3408d1c5f8268d163463d3a3d90c51e1a4424717b29d2ce094af5ca6946d35898756b70f092c5fdaf0ebc8d6a5acde19bde695122b62f8f785394675f492344fd9edb8359ab6078a6b7cef36d77be2da025179),
  (0x2cd962f15a, 0x1b0e4ae7ef2585e1abdaec62b84d453cacf59e301def27fe7bd44497a36bcdf2bca5e46084a57ae534a369ac4c3ab5b8784962ff59ab60459636bde8640d159fa68c7a70128bcb5e1d791ad4b59bc337bcd2a2456c5f1ef0a728cebe924689fb3db705e29adfbdf16d),
  (0x2cd962e24d, 0x2099ce45f14e128d634f7c7140d44bd4ff91c17e6f788ac8d0d7face17d3453881eb1abe252bc159e2a5ace10105658384b2c2e1464623de86419e8d18f56d8d78a6b7c6f0b45e35ae2b3a99c9de6da9a2b3f4d18f4e8cebe924689fb3db7051658dbbdf16d0128bcc56c5f0d6177846adeb34b3f191a45022b230624717b),
  (0x2cd962e4b2, 0x2fd59c71000a18e5a29afe28e16c468401a2cb1b51e1a44f14d6f47b2188a2b4445191888cebe924689fb3db7062b230624b184),
  (0x2cd962e255, 0x1ef963576697a9ff2ce5905ef34a73bda4e2584ca9ce104c5e9889ef4320f16dc88de168bc6b5c56753393bcdb534567e9a31e9d19d7d248d13f67b6e0a2cb1b77be2da0251793585de11ab7acd2cfc64691401238bd94e09b096230b159183),
  (0x166cb17, 0xe2059c17eb4535fc050c728d0d73147632894c61a2b23068b2c6d4786913c535bd1ec86228ad11146462233afa491a27ecf6dc1),
  (0x166d15a, 0x155a46cd7936c5b99b3a4e15f4e44cfac5d4cd31594f2b3d678c06d9a6c5cde71e4f7b639f7843a8d824ebcd3af5e7927c95cfdecf8d426bc1502bda8dd1658da8d6a5a8bc2b33de14e5e2db91bdf16d35768a91ab7acd315ae468de64586d89a2b3f4d18f4e24717b1296b9a3435fda29bf628c8c44675f492344fd9edb82ad6e1e12571092c390962a30e025179),
  (0x166d9be, 0xaad2366bc9b62dccd9d270afa72267d62e94f2b3d678c073ded8e7de10ede7927c95cfded786c357b373a6698adb34bb779a33746b52d45e1599ef0a72f16dc859d4ce4ef36d77be2da8b2c6d35768a91ab7acd315ae468de64586d89a2b3f4d18f4e24717b1296b9a3435fda29bf628c8c44675f492344fd9edb82ad6e1e12571092c390962a30e025179),
  (0x2cda73f7be, 0x1bcd6b56ea53cacf35a1e34f7ba5d6b040697a9ff6bd4e9d6f04ddeb5888b3a99c9de6daa2cb1b77be2da6967e32346f322c36c4d159fa68c7a756b70f12d2e70495c424b0e425ab67a566b5322b2310d7875ebcd71e66f46262f0accf7853978b6e4235a968a704120251791296b9a3435fda29bf6b1518714646233db705eb1abeb383842356f5891c5ecd658b8cf468c4675f492344fdeadb1af14d6f),
  (0x2cd967d39f, 0x19bdf201e77b3d5af4ed159c456bde8c53d6357d6707086b2c5c46b52d3de86408d5bd624717b56b70f092b884961c84b151870128bcbe737859f0510f9a982acd6a666f46262b2310f5ac4459d4ce4ef36d77be2da68acfd3463d3b3db7051658dacf468c7ab6c6bc535bd19d7d248d13f),
  (0x166d39e, 0x8a8b5ea74e2b5b817bcd2946b52d45e9889ef4320f16dc8ade09bbd6b1116753393bcdb534567e9a31e9d9edb828b2c6d67a346233afa491a27ef56d8d78a6b7ef7c5b404a2f2b15187)
]
private def learned46 : Array (Nat × Nat) := #[
  (0xb36, 0x100daf5d2f7bed909ef301bd6357d67a31653820959c1c24e74631af0ebd79ae3ccde8c4ab5b8784a5ae624ae214686bf92c3909a29bf6b151872356f5891c5ec04a2f317a62234567ec5e15999e8d18f7a1903463d3a35a968519188f785394675f492344fdeadb1a8b2c6d35962e3c5b7219edb82f14d6f),
  (0xad6, 0x1bb8b3518d),
  (0x4d15d, 0xc2847869112c8c0de298d935adfd1256a4123aa5449211eb3518d),
  (0x4dbe1479d6fe33a97b47c1a35afe249, 0x8d458c2b792c0d1cd60bae35ab17235381ac6c27406a17a6b2d493471f891a217092d63b1bcd149af1751d6a9044e92f04b2c2824754a892423c495a90b3518d),
  (0x26df0c56b37cf16, 0x162e35a21001a44c8932eb4095b8ad1a7fe03439aa343914d1da044685bc1238c835f2e8afbd84117c1a134567ebdf116d1ec86268c7a746b52d13422fd9ed8b2d18e344bc5debde07b96b0b92b5a0cf8de68a5e6c30096887535e2ea9ae48cc668d609658515bc48d78c4bda3c3488495a90f16fae4675f49233e1c91d52a496b1d124847c56c63eb34a80b3518d),
  (0x4dbe1cdf0926f388f3, 0x3082fbd74517c1a16be8c83df116d1ec8628d6a5a8cd1ac33db6e5e31b535bccf659c0414d78baa6b46064b2c281256a43c5beb919d7d248cf8724754ace6b45cd1589c46885c124847bde07b92f177ab3518d),
  (0x4dbe18ad66f849379c, 0x153c6c31a3795dc47212eade8674d7433d1e23247350c869a85b457366de2a32269687a23442e125ac7449211eb3518d),
  (0x26df0c56b37c249, 0xc35961309ab6b4d9ce6c0262ff23669e89cb12c08d61602a6c212734891c84b85751a6bbcd6d27b0ce93c298a3390c873432629a04b34622fd9ed8b4f18c554bc46593437a44a4cc0f784588cd2255e706ec9a54fd35acf60471bfa3d82362f53591783dc1262f2e77ae56b7806a8f0c2826760623cb482bbda944b291979a62c4d74302f3632669687a23442e092b521e2df5c48ea9524b58e892423e2b631f59cd199ac71c5669501a6a16cb3518d),
  (0x988d735d, 0x1a74d1c3f68f0c2847969012c8c0de69b0c24ad4878b7d7123aa5449211eb3518d),
  (0x9b7c39be78b91aef388f3, 0x162e0348991ad1080932eb4095b8ad1a7fe26845f81a1cd51a1c8ad18e3447b2189a31e9e3346b0cf6db978c6d4c6f34516b419eb380829af1751a3b4089684504b2c281256a4233afa4919f0e48ea9524b58e892423e735a2f5bccf69ad8cabde07b92f177ab3518d),
  (0x9b7c39be78b91ac8f379c, 0x18b09380b1e69a400687054790fd9a437bc9649f22b20f515a7d9245a274d1cd3a8f11962792369de1eea2f05aa24ad4878b7d73ce3122735a2eb3518d),
  (0x136f862b59be, 0x8605e6c65e6b9a955de035ade67b4d6c6548ed1304685bc1238ca3c54645a6a16cb3518d),
  (0x26df0e6fc4935be, 0x86391b0244de0c36ad806278d0151b49e808de194b587a98de57723c30a0d712ea8f2d209ac613c57366c964606b9ad0a79a6c3566a835e2891b35acf61256a43c5beb9a6a16c48ea95124847c56c63d5aa31cb3518d),
  (0x136f8737e4b5, 0x6292ce11799f54b63582df7de5a8d66b09e379a2939a9ea78d7624d62cce6bc5d424ad484675f49233e1e335b4ab3518d),
  (0x9b7c39bf, 0xd4aaef01acd7433eb7a3322465bc2340fda3cb481e69b75358c27acd3752d63115e308fc68e69d47861412cc66a335b4af16fae69a85b123aa5449211eb3518d),
  (0x4dbe1, 0x3b35bc48dacd702bc537322b23319bd19b68a6cc34d42da2b631eb3518d),
  (0x91e24b, 0x1c6002508f),
  (0x4c490, 0x152a24908f),
  (0x496493, 0x1c7402508f),
  (0x4c498, 0x163a24908f),
  (0x49602a, 0x105c02508f),
  (0x4c492, 0x1a224908f),
  (0x4d79d, 0x18504b29194781ee4d743022f184424ad4878b7d7123c67a6b5aaf5bcb078ad8c7ef7c671a6a16cb3518d),
  (0x9a338ad91ad2c711b17be, 0x21c92c2e756311f897a9ff6bd4e9892b5237be3384971a0),
  (0x9967919c56c8d696397be, 0x31099ed4b48d71a47bd213ef7c67119d7d248cf87),
  (0x984928f3, 0x4503de31673bdbd8cf61908ce855bde98891a0e5317ad10bde8d2ac68699a2dad91bc2d12ac3168d62a98d60baead6dc65ac3729d62380eb88a0f1ad71acd613de7350633587f5dec6e35a03d11a9c0ce7532e47407f59d2674d62ccc4a92b135e2ea29a4694d7246406a17a6b2d492396bb12cb0a0495a908cebe92467c3cef36d737866f1782d5bcd8d1bc5beb8d1c27246885c1248236f7c67091e33cb3518d),
  (0x26124d6766bf19d, 0x1fec6b45471351c1ad61fd0d60ebe2b461e26845f93c29896311a84d29bb4bc2bcb4e377b37ca7cd18dac78c62ace6b7c8d2d0f446885c124823125c6822b9b36f14d22258686893179499d8184b2fb34788d366f0cdef36347bdf19c1256a4577b529a6a16cb3518d),
  (0x130926b3b35f, 0x6ef4e6b795a713779bea054bc465af79c3ef39bec6bc39567b39b1b4b6b88d85ac6d4aea37830d91ab8d88dc78e6cebeb35903d13498785641ea6b4a9a15a3fa2d63115e308fd19b1a7cef5ca9bcaf4ebbda94f34c5824b8d01244689a6a16cf14d227bc05423d8235e2df5c24c5e526760612cbecd1e234c24ad486ac3d156734666b099f9bc337bcd8d1ef7c67166a31aad518e),
  (0x9849359d, 0x140b9bede55ef387ce6b778d78f0a6d2dae23571b34e26eda74d6646c2d635903d1349878da8f5a6b4a9a15a3fa25e0dad6b188a97a9ff78c23f5ef344233587f35d1a86ac3d11244689a6a16d3bcdb534b43d11a217049208c4971a08bd4d63c5beb8498bca4cec0c2597d9a3c469b37866f79b1a3def8ce092b52166a31aad518e),
  (0x9a2b4249, 0x602026dad3ce0fe09aa604d70f406d300301508cae736884f174e2b887569d35994d04fd2f53fe252660cef338def00b51e5a404d28caace6e7bcd36ea6b184f59b1a91262f2933b0322f535808e37f2597d9a3c46988d10b824ad4878b7d7125c68049208d3bcdb59ad6abd6f2c1e2b631ed350b6cde19bde6c68f7be338b3518d),
  (0x1309211e77be, 0xd702677df0932eb51646748d0e4534567e81a1cd4d18f4e8f64313bc1bc33db109ef09da77a2b87bd213a33afa4919f0f9bc337bcd8d191bacd88ed13068ed022342de2ce933a779b6bbdf19cacd613cd62ccc5681ea2b24f9259614123c678495a90b3518d),
  (0x984908f3, 0x21586901ba468394c5eb442f7a356916b0e68b6b615618b56b161559ac275ae094ad6833ebbd8dd358b3312a4ac0cd08f096887535c919259614092b52091e33c4911a2ade583c56c63f37866fbdf19c8bc16ade6c68de2df5cb3518d)
]
private def learned47 : Array (Nat × Nat) := #[
  (0x4c248, 0x7d7def3440055c3824e02c9ae62c01a1c15e69a4068c25a3486f7a3c87ed22d13b17a9ac34734e92cbecd1e23584768982342de092b521e2df5c8cebe92467c3e6f0cdef36347bdf19c),
  (0x4c249, 0x6e63c5348a2b23548f11a6),
  (0x26, 0x235c2471ad),
  (0x12411a0cf8, 0x8ce892235c9190148f6431),
  (0x124d6766bf59f36abded9f26be, 0x5ef11c92f8e688800b25c59ac46cb4d0e5404a35eb3518d),
  (0x273a249df0d6766be4f3179d67def6cf9, 0x1eed35a3572695f234d23648f493024ce0b9ac0571ef2850d680f406a62e35960d11a9084d7a362b58c5936960811b356004a35eb3518d),
  (0x23713426becf8, 0x18b80d5c166b2c261260301b39cd966a31a0251af),
  (0x2376f866bef1635f34f1a2e0b5, 0xb049de371b45abe567506e6d0aeb9ad67b45f0d4e2b90675bc035bef6eed77a6cde2db08b3518d),
  (0x124ef866bef168bede751a046d, 0x351cea1dca2d68f3bcb048bc6ae345abe4da15d717c3538ae419df7b776bbc3e2734bde12870a11c92f8166368d14d7f69d1f6a3434b4d194a04681ad34569ba34af59164b76d3439535d3940229318d788426be261359381bc5b610de1c2e6d2c1027869091b356004a35eb3518d),
  (0x493be1126cd7de2d59f8bebdeaf3a8d0, 0x8664ba08569d5822ef38e5a2c70c8d0d07246451c5e36a049093a8d2bd69de0ff922b105a686aeb3a837459400de722826b59ed17c353345627134af933bd72b5bc035bef6ee91e92608d156c24ce0baef5511ef2850d394b006a62e35960d11ac6d4964c784f0d2178b6c20bc367404a35eb3518d),
  (0xcdf09277c315a126cd7ef7cf16, 0x40cd6583535acf634d0bf11a931ab7806a468c4e0452ddd7786a4d150028b2c354678db5e687b9ef236517a3eeace48a0bc3675e2db084f0d219cd68bd6695019ee3664cec0c25931e11b356166a31a0251af),
  (0x124d674d7935b, 0x17bc4724be39a5aa82c971404a35eb3518d),
  (0x9277c28f3acecd7d9f2f7b78c1bcd1a046d, 0x752349014cd6b3d849c2275bc035278608577b528da6362934b7c69a46cd6734666b2370268d4e47b1f89a329408d035a68ad374592dd9a3b524d74e5008a4c635e2109ac9c0c8d9ab00269fe2796093cd316004a35eb3518d),
  (0x159d27abc608d935b, 0x44c49d03c4f0c1a0592e29acae2c04a35eb3518d),
  (0x493be112692426bef7b78c23426b46b5, 0x44e49a5be12e82151ed1ae4925a55de71c812380849093a02e21968b27812330909158822f0be42686f4a3488d11650024f01132691ab9a32940d1589c24e50923d24c11a2ad8499c167bca1434e52c01a98b85e57d8f34c588be1a9df7b7766b59ed5bc035aef6a534d23659ee3664cec0c25931e11b356004a35eb3518d),
  (0x249df0a3ceb3a24d9afbdede308d0, 0xd4e1340149a32940d2548a4681ad49a6159a2b4dc9249868b25bb2468ce934987811582c248a6a126284823146c0d04fc24e11327860d1a3b524d6637735acf6ade01ad77b529a691b33591ba2358dc809a7f891d8504f2c1279a62c0ad054d6b18b2cf71b30152259bc186c8dd1d84cec0c25931e11b356004a35eb3518d),
  (0xcdf09277c28f3ace89366bf79c, 0x30409e02266d2478127284cd6b3d8d342fc24cc1469a46cd6f16f48d189c08a5bb9ac1ad22d0934d150028b2c354678de2d6ac29e2db46b58c598bc1e53de07b99ee3664cec0c25931e11b356004a35eb3518d),
  (0x37c335f7bd4572b3ef1846934f2b7c0b5, 0x1c345e06eda2d60979c8a08be1a9e77ae56fbdbbb3bc6e3aef4d9acea0de6b59ecb3518d),
  (0x124ef866bef7a8ae1b02b3ef188bea349a795be, 0x43b9ce81aa779608516b4768b1c345e06eef3914117c353cef5cadf7b776bbc3e2734bde12870a11c92f816637c0251af),
  (0x9277c24709afde75ef57be8ae2340d686c035e22d2b3ed36, 0x1c33458a922f184535aa4eade8dfb4e8fb51a1a5a68ca502340d69a2b4de2f47dc6f061b78b619234af5966a31a0251af),
  (0x124ef851e759d2384d7ef3af7abdf45711a046d, 0x1ad3452ba11a29411741be68c3895de6d92351b1d6ada4af1693c8bc0ddb56a88ef3914135acf6278608677ae56b7806a6d2395aef6a534d4702b39a333591b84592dd9ae9ca011498c6bc42135f1309ac9c0cda87f8d56ddb2366ac00946bd66a31aad518e),
  (0x9277c224d9afbdea2b88d046abc62b3e6b5, 0x10cc97410ad3ab045de71cb458e191a1a0e48c8a312424ecef07fc9158831781bb59d41ba2ca0049e022779c8a09ad67b45f0d4cd1589c24e509cef5cad6f00d6fbdbba468ab6126705d77aa88d394b006a62e26760612c98f004a35eb3518d),
  (0x493be1ace89366bf79d8ae23408d8d36, 0xdc6b3a83705940f4d6b08849c2273bccec8bc49e13c3068d6638559cd199ac8dd3c5b0c91a57ac4f2c1279a62c3de31699ee3664cec0c25931e11b356166a31a0251af),
  (0x9277c335f23634de2f4f18, 0x6ae4d2be423d24c093382cf7942806a62e35960d0bc03549e127935acf6ade01ad77b52804a35eb3518d),
  (0x1be14684d75aba8d75df9ad049646a, 0xb24534bd724524e8948ed40d4e666ba38945d1c01a32940d1589c0251af),
  (0x337c249df0a3ceb3a24d9afdefa2b88d0, 0x17ae25222e29a43e022837cd756108ba57434f1989a286b48d238a2488a335903d1230af916449a6b4d625de6d92351b1d169d96b56d2578b8e245e06edab544779c8a09ad67b677ae56b7806b59cd19aef6a54d638e1a6a38646b1c12374763de31699ee3664cec0c25931e1b50ff1aadbb779b1bd2366ac00946bd66a31aad518e),
  (0x337c249df093426be8b5, 0xc1a2780899ac840c49ca1335acf634d0bf09330508d498d5bc03578b76591a3138114b775de1a945a1269a2a00566a31a0251af),
  (0xcdf09277c28f38ad09366bf7be, 0x18d915b1c678a8dbd66950119d86a8b31c726760612c98f166a31a0251af),
  (0x66f8493be1479c56849b35f, 0x984d7c3e246b1c339a5ef11c92f8165366d34d4aaef01ac56b5eeb79c1d7bd1c846761aa2cc71ef3637b59a54026760612c98f004a35eb3518d),
  (0x9277c359d2482342f38f1837989b4d6808d35e1a41a6f5be, 0x2934983209a35391aa38a8f63f134652809229a9779c724681ad127089c5f209da2d5f268ad372786081b434609e5824d5aa234591129b48015e69b0d35acf62366ac009a7f804a35eb3518d),
  (0x9ce89277c28f3ace89351a179c7bddef9e3046d, 0x30409e02266d218f12713f34e05d00d16528d297146a0eb23d8fc4d194a0f7a9792340d693daea0d15a6e758b6a45912691d1deceb4c148b45bd05a252b569b86b7a394d348d99ac8dc1a3b524d74e5008a4c635a2f19af8984d64e0626a3175ad5852d631659ee36048ec2837830d91ba3b099d8184b263c2366ac00946bd66a31aad518e),
  (0x2b3acf97bdbc608d8d36, 0x8dd13cb04a6b11b2f34d44)
]
private def learned48 : Array (Nat × Nat) := #[
  (0x124ef8449a4904683deef3cf1869bcd6a6ba6b5, 0xb7c49a22712e82151ed1ae4925a55de71c812380849233a02e21968b27812330905e17c84d0de946955793c044c9a46af17c35334652809394248f49317de4e72340bf093382cf790499de9a634d08181aa298d680f44cec0c25931e2d631659ee36159cd191795f63cd361804a35eb3518d),
  (0x249df0a3cc49a8d07bdde79e302b623634de6b535d, 0x35384d005268ca5034952291a06b526985668ad37249261a2c889491a33a4d261e04560b09229a8498a1208c51b03413f093844c9e183468ed493598e693cb049e69b0c0269fe2476141bc186c8dd1d84cec0c25931e11b356004a35eb3518d),
  (0x19be124ef851e759d126cd791a179c, 0xb2946a82d1a329404914d406827e0242af91a06b449c22604e59e34569b93c3068d1da928b224d35903d22d16f416894ad5a6e135a7bb56f33da6b639d358e3869a8e611ac72cde0c362b226015a0a9ad6ac29e2db46b38db95ac62cc5e0f2af385f17bcaa77bc0f74e6b45c05489646e8ec26760611b35619ee36048ec2825931e00946bd66a31aad518e),
  (0x1249b026bb5c1, 0x17bc4724be39a18582cae4404a35eb3518d),
  (0x46ebcebde8d7919d9df234ab8117b, 0xb128ce455b46204e2b56739de8a036857cde736a1a2dab8d14d7f),
  (0x9266bc8d0bcebde88da8d578c1bce33b5be, 0x1d1346073cda0ed319d07568b1c345e4746b7e3a0d3a3ed4686969a329408d035a68ad37459112c5e8fba77859935acf6bde70711b3560d64e066be2610452631ae9ca004a35eb3518d),
  (0x249df0a340d68d36adf9d722f517d, 0x2d1c4a1c3a51693d0493dc91d0058128eb295a8bb49a6269a52ec0d24a64468a50346696a340e19a2c54935aa4e38b5d291c380c04a35eb3518d),
  (0x66f8493be12384d791a179d7bd11b66b4d36, 0x1b6137a1a559b3b84d7ae21165a6e68a1ad2345281a334b51a070cd169f70ab6872d5b182f787dd17b1d33681d13461e062f184475a60a9ad52756f474a3346b06f061b78c60dbc5b0c91a57ac6be26135a2f182293199f55586cec2635938191b356166a31a0251af),
  (0x9277c28f39af2342f3af7a0469af1a6f5be, 0x35a68a57423452822e837cd18712bbcdb2bce6e22351b1d6ada4b378cfa78b67634da8c09e18206d20056ad511cef0b326b59ec6d43fc6ab6ed91b356004a35ead518e),
  (0x9277c35bf3ae45e9a3317d, 0xb4728b49e89438508e8ef60b269a05a252ad6b52c04a35eb3518d),
  (0x9277c26b435b34deb7e75c8bd3c626c068f, 0x34469b0abcde86956ad8c17bc3ee8bd8eb3458e191a52e28d0d2d36960813c24f08d9ab00251af),
  (0x124ef86b7e75c8bd24dcd2d17d, 0x168e250e1d28b49e8249ee48e802c0947594ad45d9c5ae948e1c060251af),
  (0x249df091c11a0d5835a1b00d6c08d69bd6fe2f4f18, 0x1b60b367709bd0d2855b43af787dd17b1d845969b9a52ec0d1435a93452d234528235021cd1a3af35e3e736960813c24f0de0c36cfaaac36761311b3560eb4c140251af),
  (0x8f3bce9ad8d78d3778ccdf4a7068f, 0xb5449b12b92485a4d243c25348d51295b64de33e9a6cc80068b294694b8a4d2f351a8d8ed56ddb05a70cad5b49404a35ead518e),
  (0x66f8493be1479d6748e135e4685e75ef446d, 0x19f537888169b5181cd98d0da499a68a1ad2345281a34768a6c4308ba0df23a3bdcdeb4d177880c0b4e19bde6302d6b669169d96b56d2578b8ecc5e3088eb4c1535aa4eade8ea91c8face68a14d351d49ac8dc1ae9ca011498c6b45e335f1309ac9c0cda87f8d56ddb2366ac00946bd66a31aad518e),
  (0x926f3af7aacfcef896c6b5ae009391a517b, 0x5819ef926c8f565b35edec8ad455c672c49a30534b589a6cef45013413c2f39b50d16d5c35a03d34535fc04a35eb3518d),
  (0x124ef8449b35e4685e75ef446c46abc62b3f5be, 0x8525d219aef35b5a7439ed1843226817146741d5a2c70d1791dc468683923228c49093a48ac414590409a2b1388d02fc24ce0b5ab6b156fa998d3420606a8a635a03d1acb068968af04f0cec5ad27145e8fba77859935acf6bde70712c98f004a35eb3518d),
  (0x37c28d039bd6fe2f46d335bc5f449646a, 0x2d1c4a1c1451626e03938b9251a3c0e8db275a6184ad2749a42bfcd2894468ca5034562724592bc92233e0251af),
  (0x9277c24b44681cdda6d5bf8bd1b4cd6f17d, 0x4760eb4338694bb034f19891a47792692e89164af2488cf892228c919a0e8d038668b1524d6a93804a35eb3518d),
  (0x68dbdfef859fa8b5, 0x22aa6bd934b3518d),
  (0x6f851a04f335adefcd1a48e, 0xa0cde869566c20b35e58803524e922b1051663c02488a367d058855b43966a31a0251af),
  (0x249df0b468d6b7bf4693465169360, 0x3ecebd60277a09923a20d93410c8499c1606a10559b0a0b469ffa6f434b1bcd143ab69611da7ec2ada1c0251af),
  (0x124ef8496917a68d1ad6f7e48f, 0x106c9a0864474b011267059d794040d4b1135f1e24595933458e18915ad28d0d071248ce9d5b4b004a35eb3518d),
  (0x66f8493be1ace89366bc8d0bcebde88d8d36, 0x36c26f434ab365d39af16c9a52ec0d3c662468c4e3458f0b3e82c491a3c6956daabde1f745ec77cd680f46b2c1a3681d113c24f1a30f03178c229ad52756f4776b39a3319a3589ac8dd3c61a589e5824f16c324695eb3cd35108d9ab0734bde23912012c98f166a31a0251af),
  (0x124ef8449b35e4685e75ef446c69bd67eb7cf18, 0x35b577810ad1843225d0b91340b8a33a0ea4d2be468b1c30bc03562f23b824ce0b5ab6b101aa298d680f46b2c1a4686f513c33b22f47dc8d31ddbde7074ef0b32b7dc524b45785ad2714d6b3d804a35eb3518d),
  (0x1be1479a342f3ad379aebc6449646a, 0x33ea6f1b88d36640bce6d9234aabd77a38a68ca506ad511a351b1daadbb66b207a35a6b12d5b49566a31aad518e),
  (0xcdf09277c28f3126cd791a179d23634deb3f5be, 0x17ae53487c1291171aeac201141bebbcdfa78e34ba2e95d0de1a6e69e3313450d691a479849114648c2be4591269ad35891a8d8e8b4ecb5ab692bc5c795ab544735acf6237476133b031ef18b4cf71b024761412c98f0da87f8d56ddb2366ac00946bd66a31aad518e),
  (0x124ef849688d06ac1cdda6f5bf8bd1adcda717d, 0x11d83ad0ce1a52ec0d3c66293452d2348ef23506a049114648cd074681c3345b52d6b4cf00251af),
  (0xcdf09277c24b44683561ef446c69bd6fe2f4f18, 0x1b6137a1a559b2e9cd78b64d2976069e3312346271a2c7859f416248d1e34ab6d55ef0fba2f63d06d03a268c71a2d699e0d680f46b2c1a8cd1ac13c24f1e30d2c46cd5839a5ef11c890166a31a0251af),
  (0x1be1479de74daed37adfbc6492c68f, 0xed40d4e66252b6c35d8ed14d8a766f19f495a4e969b3201a507891a52e2bbc4065ad6cd4deb4d2f798c06b207a35a6b12d5b49404a35eb3518d),
  (0xcdf09277c28f3ace89366bc8d0, 0x1be8ba6340451171cda2044a56d9378cfa29b10c34da8c0eb43386d24cd34f1989a286b48d14a068d1ea24a178092228c91857c47477b9bd69a2ef101916449a6b4d6205a70cdef31816b5b348d46c745a765ad5b495e2e3d3178c229ad52756f479eb39a33358e3869a8f211c89008d63b66d43fc7bc62d355b76ef3639ecf71b024761411ba3b099d8184b263c2366ac00946bd66a31aad518e),
  (0x66f8493be1acea2d491846d, 0xdb059b3b84de86942ada1d7bc3ee8bd8ec45e308af343dcf78c595ac5852d696f4eb43395bccf667d55633dc348d2976069e3319af5c44d68894d9d84c4688000452631ac9c0c8d9ab09340f978b765a2d093404a35eb3518d)
]
private def learned49 : Array (Nat × Nat) := #[
  (0x9249a08b59ad3c61ef735d, 0x18206d2478278089b4d2364d342fc24e50967b03011a313849982868a08104511291b356004a35eb3518d),
  (0x24926822d4d1ccf8, 0xce80d04d268ac4e12603011a434966a31a0251af),
  (0x124ef86b3a4d045abc619f2f7b, 0x2dead6ac2ab799ecb58c599ad8f6a2d09366b06b4b3518d),
  (0x9266bc8b578c11b1ef55be, 0x20669a17e35960d11a31389e19d868a0819de1664d6b3d966a31a0251af),
  (0x37c28b524a45e923268d34ab3fe2fa75c, 0x44693a02b28b5a3cef36044a0f4ab3a16634830c01a0ce804a35eb3518d),
  (0xdf0934116a68e24a3c6049673735bd6fe2f446a, 0x168e250e0a28b13701c9c5c928d1e0746d93ad8f8c5e8fbaf7a3c0cfc86367d29e09309a52b49d206833a34a2511a4b0dcd1589c4f093c48b257924467c04a35eb3518d),
  (0x337c249df0a3ce2b424d, 0x36c166cba737a1a54ab6d55ef0fb99f555917b1d83676309d686726bc5b2694bb03492991a78cc48d23e46b2c1a27849e45e308a6b549d5bd1f035a5622d5b3faf343dcf791ef67b8f71cd2f788e448046b1ec1246b4bc5bb2c91564c8b424d49a07c9248170d197dc8b2c354678f5cd7472499d8184b263c2366ac566950166a31a0251af),
  (0x493be12364d766be4b5, 0x4983de50a11e8720d64cf2b3518d),
  (0x9277c224c7bdcd76b3e4b5, 0x1819ed8b24ced725ac41211ca590f789306b407a12905f91e8720d64cf25348d212670d91aab7d66a31a0251af),
  (0x37c224c4683dee6bb35a24800c5a6e4f302681b273e46a, 0x15aabbcd2625d22734e05d12696f84925a547b46b81238084900b648cc24245620a34aabd16410268ca503456270bcafb1e69b0cb3518d),
  (0x249df0a3ceb3a24c4683dede3135d, 0x5f88d23ed39cd27cef4d301aa298d348f06b4a3c35960d1b4b0400955de4f011369a46cad6316405c432f14d9d127284b3d81805e1ad648ec2826760612cc7d6b39a333591ba2796090bcafb1e69b0c46cd5812670d91aab7c04a35eb3518d),
  (0x124ef86b3a24e2363deeb7e4b5, 0x18099dae4cf6c592391f5ad62c28e685d8b5a65335933c92d10e804a35eb3518d),
  (0x139d124ef851e759d1262341ef6f18, 0x14786b4f76278089ad63165e29b3a24e50967b0300bc35ac99d8184b31f8ade67b4d6c7dc499c3646aadf),
  (0x66f8493be1479c5691a0f7b, 0xc5abcd1e533db0d22f1b46d16cfc78b8fcce6b45eb34a8024b1f3),
  (0x49cf7abced67e77c7c023b4d811a517b, 0x46db462c48eb01f919cdeccef45013413c2f39b50d16d5c),
  (0x493be11262341ef579d78c56fab3e4b5, 0x43268c6b6934106e33a0ea756e1268b1c35e728ce2f23f68d0d32246451892016c91588335e49b5de38311d28708e52c84f0cec4598f81efac0cf7893075a68535d43e09482fe77890935d1f4adf16511e8720d64cf25348d212670d91aab7e2f47dd7bce0e59d41bcd6b3d966a31a0251af),
  (0x493be1ace89311a0f7abcebc6233b5be, 0x16067be0fc23d2879d6236da316248d0d07246451892016c9158828b31f09ae55111d28723391575deb95adf5331d69a173bd1404d04f035960d5e706eda2dab915ac6c278089c5e0355e29b3a24e5091786b5933b0309663f959cd199ac8dd13cb049e69b0d35acf612670d91aab7c04a35eb3518d),
  (0x37c28d0adfc5e8d6e73723a1b4c8d517d, 0x1a6448c8a34681c30924779a2da96b5a678),
  (0x9277c28d078c56fe2f46b568d134d9fa46a, 0x2809d7ac066be3c447441b68b394a3434c91663c048d1e13ab6965ef0fba2f63fc68ac4e27849e1ad01e88e47d67342ec3681d111b356166a31a0251af),
  (0x37c28d078c56fe2f46b568d09249a6cfd, 0x36c166cba737a1a54ab6d55ef0fba2f63b0934c4d3ad0ce4d78b64d2976069253234f19891a47fc04a35eb3518d),
  (0xcdf09277c359d1262341ef4f18, 0x120067d29e13410c899dae4d18e342391f5ad699e0e685d86b407a35960d13c24f22f184535aa4eade8fec668d61e30d2c24ce1b23556fde687b804a35eb3518d),
  (0x493be147991b11a179d78c94dd16935d, 0x37e9e38d2ebbcb0837869b9a78cc4d1435a4691e635d43e34d30c88dd9080b4e191470c58ad3501e29b08046d431244519230af8d69ac4b56d2546a363b55b76c04a35ead518e),
  (0x337c249df0a3ce2b48d0, 0xb6c9bc67d14d8861a6d46075a19c3692669a78cc4d1435a468a503468f556f33da6b64044942f01244519230af84a51aa47477b9bd69a22c8934d69ac40b4e19bde63014d0aa11a8d8e8b4ecb5ab692b4d30c9e2e4024d43e036a1fe355b76ef343dcf791fa2366ac5669500499c3646aadf1258f980946bd66a31aad518e),
  (0x124ef844988b59ad3c61ef735d, 0x60612cc7d499e3db59cd19),
  (0x9277c359d12622d5e30f7b, 0x23decf606026760612cc7e2b799ed35b20412670d91aab7e6b06b4b3518d),
  (0x9277c28b523a33feb7f17a48c9a362fa477, 0x351cea9b8a2d68f3bcd811283d2ace8598d20c3075eb013ad47581a0ce804a35eb3518d),
  (0x124ef8516a68e78c1add9facffadfc5e923246a, 0x23e4492b231246b49229cc08ea40d17a3eebde8f01a2b1392681f24ced722391f59cd06b004a35eb3518d),
  (0x19be124ef851e715a, 0xdb059b2e9cde86952adb557bc3ee8bd8ec1d686726bc5b2694bb034f19891a481d22c6e3178c229ad5271acb06ab7a3e04f01139ae8e3b3f218d9f4a78cf8b5b127284933b5c88e47d67341ac35a5622d5b3faf343dcf7920578b765a2d09352681f268cbee45961aa33c80c8d55be24ce1b1258f9d66950166a31a0251af),
  (0x4e748ddbe18add670d7cd3669e345da320b5, 0xd4efbdb2917cb16cdf33fcd746d1e29b98b3841a9ac6aabc5b68e2f1ac2b3518d),
  (0x4e74493be18ada342b3846d, 0x6a717cb04bef6ca4ef21df37d71c73a70939c0609cd2f788e497c0b320968b57c9b414eda29afed3a3ed4686969a329408d035a68ad374695eb22c8895a68f406ba7280452631af1084d7053c6be261359381cd696c26b1aaaf16da38bc6b09bc385cda58204f0d2178a6e611b356004a35eb3518d),
  (0x4e74493be18ada34049b59c, 0x4292e90cd779c72d3ab0468b2781341e5da29afe8d0d0724645189212749158828d2bd6459040b4d04ae2f86a668ac4e2695f25f7b6508d02fc24ce0b9de0ffe6f9e7cd3420606a8a635960d11ac82a6b4b60f16da38bc6b093c34845e1b3af14dcc59d04912c98f0970012b9a7da59c20d4d6355404a35eb3518d),
  (0x9262b759d, 0x7282358dd1aec6e1e2db47178d612796093cd36ea6b1aaa0251af)
]
private def learned50 : Array (Nat × Nat) := #[
  (0x139d124ef862b68d0, 0x1bdc8f106479a0e02596b59acb06849641646b20a9ad2d84d635549e1a422f0d9d78a6e6566c83004a35eb3518d),
  (0x9ce89277c315b, 0x40cd342fc6b2c1a23462711a9318d147d408a00745961aa33c8349e1a4335a5b078a6e64d6355566a31a0251af),
  (0x493be147911b5e30d37, 0x1131274f793c16f80d95b047477b78d01502d1294eb4c151bcd14ade67b4d78f9e6b400a6be26135d3942d6b151ef4f977bcd9f8bd4d623d82359ece6c6cec263593819b4b6b8920db624919d24648f1238ce119d8428d0bdd48b44e91b356004a35eb3518d),
  (0x337c249df091c08daf18, 0x11d49ae8dfd6f293af343dcd3a3ed9ad4abbde23651a57acd3520f7bd3e5def367cd184b517a9ac47b0469a39a762b58d8f14d22467610a342f751e24106be26167b39b1b3b098d64e0646cd58ace68ccd646e0d74e5159a5408ac9074e6b45d66a31a0251af),
  (0x493be14791ad011a6bc69bad66f3b35d, 0x15d0d1435a8ba0df2348e2a3506a1779b6448d19dbce6e20922af66f19f448e09169b51823cb481ab54466d200579a6c3233b0851a17ba6d43fc6ab6ed91b356004a35ead518e),
  (0x11b8da0d37bce82d9e70251, 0xa3069b67d1b4ab626f15d006c9ef27940f02c9a6804a35eb3518d),
  (0x11e46b635e34def3b37d37a923892846a, 0x19f5378b5469b48e24d895cd2508c8d297134711a9a3294119d8428d0bdd),
  (0x19be124ef848e046d, 0x33ea6f1102d36a3039b31a1b49334d1435a4692132490c4923467449157a48e3bb47b3e5bde85689eceec24f21245d06faef1018eb4c155bccf69ad9089bc9fb08e497cf36d6e37b21591d1dec164d3537ad343ab711bde3168169c337bcc605ad6cd5e68f29169d96b56d2569a61945e368de2e420cf67363676131ae9ca011498c6b45e335f1309ac9c0c8d9ab08f12088ac9074e6b45c04a35eb3518d),
  (0x37c315c126a3e052317f35acd69ef735d, 0x855de62992e85c9a691b2f7c4472695beb3d8182fbc02624ce0b47969056fa9980d514cf34d8626760612c98f004a35eb3518d),
  (0x273bbe147909351f02918bf9ad66b4f7b, 0xb1135ed14035705c6f00a84980c0f1ac6467b62cad699e16b1eed5bccf69ad90ac56b1b1e29a444cec0c25931e1ad01e966a31a0251af),
  (0x66fb7c359d47909348d8f18, 0x293ab7837735ac22bce22c5e687b9ef242d358b8b35971b1241b6c49233a48c91e48b44ec5f1b462f07b828e19f47b0469238ce2735a2f15ac6c78a691233b0851a17bab3518d),
  (0xdf0a341a6eb59bce892e6ba46a, 0x33ea6f1b88d3691cbce6d9234a5c577a38a68ca5035903d1ad35891a835048d19d6ab6edb56a88d5aa31cb3518d),
  (0x9277c28d023811b1a6eb59bcea2d049735d, 0x17ae25222e29a43e022837cd75610bbcdfa78e34ba2e95d0de1a6e69e3313450d691a4861ab54466d43fc6ab6ed91b356004a35ead518e),
  (0x37c28f269bde74d6d37d36b9bd491c49424b56fd77e46a, 0x5b614d8a766f19f42523b54ad274b4da4700d4e666941e24694b89aec84cd194a08cec214685ee9ac81e804a35eb3518d),
  (0xcdf09277c224d, 0xdf45d31a02288b8e6d102252b6c9bc67d14d8861a6d46075a19c3692669a78cc4d1435a46921a5de20356f33da6b64324942f02490c4923467449157a48e2f64796903cd181c9e565824f2123793f63cdb5b8d9d7d66b207a37b2159b50ff08e8ef60b269a9bd69a1ad3589ef18b4d56ddb45912682d3866f798c0b5ad9abcd1e533db0d1169d96b56d2569a61945e368da2d9f8f1721723912011ac8508dd1d84cec0c25931e11b3562b34a80f14d22467610a342f751e241115920e9cd68b80946bd66a31aad518e),
  (0xcdf09277c2f18, 0x42023cb4809663eaf34d869ad7bb2d631659ec0c04ced72ace68c91c8fae6b17167342ec35a03d1acb8d8920db624919d24648f3de480522d13a28e19f24719c566950119d8428d0bdd478904456483a735a2e24ce1b23556f892c86c04a35eb3518d),
  (0x66f8493be1, 0x16d9378cfa29b10c34da8c0eb43386d24cd34f1989a286b48d2434bbc406ade67b4d6c8649285e04921892468ce8922af491c5ec8f2d2079a30393cacb0de5480f36d6e12728491ba3b04a4b8e6b207a36a1fe11d1dec164d3537ad3426769f12c90e8d69ac4d56ddb45912682d3866f798c04b4e325ad6cd5e68f29169d96b56d2569a61945e368de2e43846aadf12670d892c86d19d8428d0bdd78a69123c48222b241d39ad172366ac00946bd66a31aad518e),
  (0x1249afa6bb5bf, 0x97c472bde0593771cd13f804a35eb3518d),
  (0x11bb7c179d35e345de315be, 0x1ab8d16af98bc1e89b42ce6f3da2515ab07),
  (0x124ef82f3af9d35f1ad8d78cfb347b45d1f6f18, 0x3c2b4e93a0da58208d297127849e34d0e762f184535b21eade90f91b3562779b6a0251af),
  (0x9277c179d7cebc688da8f3, 0xb5612713f13c07900d165247477b05a70b5ef105d1a8d8eb56d258bd6f13c5c8811f0b0268ed496ab6ed9af1084d68bc6756e2335d39434535fd1a1a5a68ca502340d69a2b4dcde085e46e1c046761aa2ca4bd675b22cf882836761311b356011498d3bcdb535938180946bd66a31aad518e),
  (0x493be0bcebe75e3446d, 0xb561274f793c07900d95b047477b05a70b5ef105d6ada4b17ade278b1ee1b4b6b9a6873b178c222484db4d6c87849233b5bcb0724648f456b1b091d3ec9186f578a69123c488519d86a8b292f59d6c8b3e20a0eadc466cec2635d3940229318d788426b27032366ac4ef36d404a35eb3518d),
  (0x493be0bcebc626ba6b5, 0x683a3435fc919146d14b2d12424e93413c09158828cec3568b6ae13c044d1653384b21c88bc1e88939424d1589c4ced7223d41d5e7b44a2b560e24ce0b23455b11c8facf794295bc5dc0354531a70d54e685d8b3a8379ae40ccef36d404a35eb3518d),
  (0x493be0bce91b1e3135d, 0x37756f2c1c16503d15ac6c127089bc534849e18346b32232796093cd361966a31a0251af),
  (0x2499dfbe766b82f335b92411a024a, 0x9d0d3a71f2695f223486f88f87d024ce0b23a4759f7a7e00d423e75a9b869a1cead6b81d9f15908f8716246451d6f33dab7da340251af),
  (0x2499dfbe766b84f31799ad49208d0, 0x4ce1a2b139165882468ab624524e9a70d540d423eb3ad915ad703b3e0d3091a33a249225ade67b1ad01e804a35eb3518d),
  (0x13bf7ce93411a224a, 0x36459f16b6b3a6fc12659f122b5a49197d28b2c35),
  (0xf9dadf93411a268d, 0x16b624c26967c70381a0ce96b43f068cbee45a126a2cb0d404a35eb3518d),
  (0x2499dfbe74d6a46b, 0x6c8b3e20a16746aa6cec6134e55b1a494c88d9ab00251af),
  (0x493be0bcebe748d8f18, 0x24508cf226345627123b5d91e07b84692292676b911c8face685d86b2c1a17806a93c24f22f18455bccf69ad9124ef36d404a35eb3518d),
  (0x3561e320b635a0944d1e8f3, 0x27e0345949a3b5251a8d8e0251af),
  (0x337c249, 0xc8c1244db123a7d9230dea8f122b3465fc2349414de085e08c51b1275ab09ba468921c6c46e8ec46761a93c28f0d9d7d66b207a1365ad133b4f85641ea8b224d35a6b102d3858969c657bc41715a648a2d3b2d6ada4ad34c3278a6c245eb789e2e45446b22236a1fe3c63155aadbb6f9ab0f8cd0f65e68cdf7be43a0269fe2366ac00946bd66a31aad518e)
]
private def learned51 : Array (Nat × Nat) := #[
  (0x11b77c35bf29b893233a8f34bd9a6563a291, 0x3b6ac61c00d6075855a3da02a253894b1949602d80251af),
  (0x491be178c01226c15bf29b893233a8f368d25ed9f08d0, 0x4791b3b5e44d9ab446c56001331300a18e451e45a6d01b258d5dd1a59f8daf9744468d02bef6101a38bf22f8342268d167be22d9a31e9c5191888f643146b52d11ab7ae379a28ad6e1e),
  (0x248df0d6feb3b1bece035ed6f6cf849b9a3091a46e, 0x692fbc890b7cb107be42aa2d967d734fd0b1a4c22ac1bb9569d6c4a94a48b8aa54586a31a4b184dac9ee6ce027134619abd848d15db060251af),
  (0x19bedf0bc60d6b79c, 0x22c5992116098455a75b25835a89519dd6350aa26e9920135c389ab535ef92226f61d51364791b3b5e48da45eaf612302445922bb60c915ad268a7f712459191a0f852681f268cbee45961a9232fa519e45c492d3f26703033db6e62f5790b785ff4bc5deb5e1385ef03dc046718acd4d114d2348499c3624a63c259554a3c00a8de0f9cf1ac648de68a66fb67a6bc8aed18e348cd1ac3c636a567028b39ad175ad33c1ad01eab799ed35aa2e2356f5891c8b166a31a0251af),
  (0x37c35bf12623412b88b58bea34c526b19, 0x6482584019569d6c5188442543510142890a2af1d160242b3518d),
  (0x37c2f189b056fc49875c8bd23419faf7c3469a4d2b88b5, 0x206b3bd6ecd9c6727ce13b2360939635406cf8dfe4583d42c5c8c45214548d038648b30c5efb10da2dc0d17a3ee59d0b35ef4782379a28ad8dd0),
  (0x4812623416327198bea34c52655c, 0x42201421c0a3200c8e0dd04b0648),
  (0x1be135a8122b7e5371261d722f48d0349ac64e3317d, 0x21100a2bf0519ae606a8211292538150f68ab6466290a2a4681c31ac275922cc30d16d4b5ad33c1ad01e966a31a0251af),
  (0x46ddf09ad51697bf, 0x282b36af79bd0d2955b58e6bc8aeb3518d),
  (0x337dbe178c1ad51a046a, 0xf68ab4c900544a7258401894b5cc5181b2cf8e077cd254a3e21f91a070c71723468b6a5c5e8fbaf7a46ab167a84586f822cc8c92b49d26944a23480289a38f4cd1589c04671812531e1d684f08e80fe47246e29a46912caaa59f54b6fbcb5178d63246f34526bc8aef7ac5467b29cbde159a2f184579b2305ad33c1ad01eab799ed35aa2e2356f5891c8b004a35eb3518d),
  (0x37c26b5adf94dc4984d38bd23408de8b5135a34d63317d, 0x8bb38b3901a52ebc4e1a8e026dad13533b81493484a8eb60543da2ad36c245a8a89213a2291231246451a5681dc49164649437a2496d59b4097da2da96b5a67835a03d24d03e566a31a0251af),
  (0x46ddf09ad59fb7bf, 0x1b60b36af79bd0d2955b58e6bc8aeb3518d),
  (0x19bedf0bc60d6a8d0, 0x32412c2134ab4eb626c2e312a33b80999544d402068a34545991bac5b7f84d120ecf889f3467229b4097d1a070cd16d4b8bd1f75ef48e08d804e6ce03434768111a48d99f54b65348d24780153ef2d45e358c91bcd149af22b93410c9a31c6919a35878c6d4ace0516735a2eb5a67835a03d56f33d8499c3624a63c259554c5e308af3646135aa2e2356f5891c8b166a31a0251af),
  (0x19bedf0cd82b7f59d29babf62f49372359a322fa6d1, 0x1bb5738fcf19cdec45c3f467782d17353f4f9c1637cd39e2be13f59f1bfc8aed8358b090ac61a2563498448ad694ad03b9560ddcab4eb6248b2324a1bd09529489247b08b0d46349630c6f34504d18660251af),
  (0x37c35bf29bc6fa2f468c3699b4091ab18, 0x1ed015129cab4984252d0158d0b189b1ac1f38a66cf8dfe4580022be13f515db060251af),
  (0x49917a8be9b4cda04730252c6523255c, 0xb8c04cd9a26c84d1383901241b60960c907166e8),
  (0x66fb7c26b58bd22d48d717d, 0x8bb38b3901a52ebc4e1a8e026dad13533b81493484a8eb60543da2ad91e245881cd205a08b012158b91d81222c8915ad295a0771245919250de8925b564706162360139b3c8e8da04bed16d4bacd4d114d23495f542cfbcb5178d63246f34526bc8ae6aed1526821934638d23346b0f18da959c0a2ce6b45d6b4cf06b407aade67b4d6a8b8499c3624a63c25955491ab7ac48e4589340f91346199a29fdd66a31a0251af),
  (0xcdf6f85e306b5, 0xd8345727e922b5a55f04f8248b237cd39e124b4fd9f1ace4ce54c9bc1622cdabdd9f647137a1a52ab6b1def0fba2f647a68a7f72341f0a4d03e4d197dc8b2c3546791cc5e308af36460fbcb5178d63246f34516b4cf15bccf69af22b9ad01ea6b545d39ad172356f5891c8b004a35eb3518d),
  (0x66fb7c246fadf5e70d328f247c45fc49a736, 0x18ab19a8dd78c4325f7911e3386def7cbb46ad0281b51eb5ab08304ba0855de84c33d81809a87c024c9960592e2e6fa9309a588ed56bff9ac19334d4322b34a81158dcc78a691133b031a303646d0e4625931e25e2ef404a35eb3518d),
  (0xcdf6f848df5bebce1a651e48f88bfae748ea24d, 0x3ccda50e4d38d2669a60dce7349de310c826c504cef14ac6735b5a2dc7359cd195df117aef02166b05124ba51c39a91f8ad054d6b0a8ed181b235a4361b439189700124b457801522592c98f08d5bd624722c5ad2714d6b3d92f177b59a5408ac6e63c5348804a35eb3518d),
  (0x6d04bd9a644a8cfa, 0x6809b406c84d8d60d18d51),
  (0x1b408df35d7bd8a466b426e, 0x8a8d348d93695ccb3da3c91e5a40f34d86),
  (0x337dbe178c56faf3846a, 0x2192339adaf18c455de278ad62c90b792fa25ab32139331b4606c804db1e6d0d011369211cd0c9ab39a322520bf25d3fa8128eea6b12864b443a29a46912ca10049648159a54023933a4563731734fb517c6d10471bf8a3867d1ec11af14d2259c54fa3c3524d2cfc668e3d39cd68b91b009cd9d84c6b323e12391623cb481e69b0d35acf67bc0f725e2ef404a35eb3518d),
  (0x337dbe178c09349748b59df670049d35b, 0x1431b4b13097410ad3412b69d5822ef38e49a57c8d164f01786cec5f0d4c9a0f2ef14dccbef6ca4561502b346b4d14dcd36872312c98f08d804e6cec2635991f091c8b166a31a0251af),
  (0xcdf6f85e3135dbce09359f28b5, 0x15c273451c37b35612e82148e56ca46e9885de71c80b8865e29b3a6f046068b2780bc2f904dd6c44d0de9269494c5f0d4c93461f7de4e74de5ace77997da691b359cd199ac922011b01c499828248d69cdf14c4ef154811444a48aa9c45a12691b009cd9d84c6b323e1239162cea0dcde57a62f2bec79a6c35e70be0968af0b5a4e25ac62c92e0025734fb4b38db97bc0f74e6b45c04a35eb3518d),
  (0x24878c3dec49a4b656c923e6b715ace01a39afebbe, 0x56b37b356236194097445e46e9886cd0912efabb4de0df77de35378a48a45f38e6b38b96d1652c46868392c98f004a35eb3518d),
  (0x248df0bc62b7cf7b2358935a2ead9247a3626b759d, 0x15acdecd588d86502375f3b668488de0df77de3538be3c83569edc97410abbd2466be1ba34594b11a810e68c33c6ab5ffa34af5b37d498d34e388ac70292d15e16b49c535acf646868392c98f166a31a0251af),
  (0x23592d11acd36, 0x439a30cf1aad7fe8d2bd6),
  (0x11bdef6cf945a092eb3ad36, 0x18569341a02490c4a2e9a64164b8a48a97c9ac46c9b4b13004a35eb3518d),
  (0x24878c1bd516848c, 0x89893aca09e188246e063),
  (0x273ab3b125a3026b79c1, 0x185649218949a18302c99fd2712d80251af),
  (0x337dbe178c4d75ef646b126b3e516824b, 0x615a4d261892431293aa49059371cef2c11a7450c4ba0855de71cc5f0d4efbdb299bf24b68b5cd23411ee2b0a8159b2499ac46c9b4b131a691ce8b801245f13ca2e9a651a599a68c24a2468cece6b45d67506ed14dcd36872312c98f08d804e6cec2635991f2ce36e49164946f2bd379a6c3091c8b004a35eb3518d)
]
private def learned52 : Array (Nat × Nat) := #[
  (0x37c224d5add67da764bd, 0x1a4f9de2959ce6932ef88bd77810a0251af),
  (0x9237c2f189aebdec8d624d67c892891f35a, 0x1470e695c2472b6537b356011b4a88dd31068c25037823000b8865e29b3a26e10c1785f312491391a8f6e4bb24d69c0ba356a88d1a42b0934b7c69a46cd673464de57a62f2bec25a2bc2d693896b18b28f68d724761423c1a74d1c3f68f2d2079a6c312c98f166a31a0251af),
  (0x66fb7c2f1846856faf3824d, 0x1c6c97410a93a8f75de71cc5f0d4efbdb28692c4d9de71ae6fb841268196d3ab6969c4cd3458abc9257ccd3524848b36d8bc36751a92504903d778a6e635614562b0a8159b2479ac9272358d0d1a1a0e48c8a312492622cc914970012b9a7da59c6dcab5b7b99ee36048ec2848a6f023c1a75a29b9a690def3470fd9b43918964c7939ad172360139b3b098d6647c24722c4796903cd361a6b59ecf781ee6bc27091a490c04a35eb3518d),
  (0x337dbe136823426bb79c12634d896acf8, 0x4a1d6695026b1837158dcc78c865bc5385d1e17d06f0c3614731c89ba648d2d2162b254e13468b00a35e804db1e02ade33463d38a323111ec8626f61d513647900b0e800947742cebd912905f94d234966a31a0251af),
  (0xd6846f23589311aa04c9df456e2fe68f, 0x6c789b1410da16da0265fd68b58234535fc4d1a2cd3a9464686969a3b5251e1a44f14dcc),
  (0x66fb7c2f184684d76f3846b1260929a6c4b5, 0x25f44b525a5bc4f169d5822ef38e5a2ca588d024c68a6e69b434044d85c602672f1344839a34944d15a6e6f0e178be1a9bc53732fbdb29158540acd4a1e6f828a6b11b2b38db967b92809482fe7789084ba7f50251dd14d234a735a2e46c0273676131acc8f848e458b3a8377bc0f7123228d16553848ad694695eb1b4b13004a35eb3518d),
  (0xcdf6f85e308d0adf5e70494d36, 0x3db92eab55ab4f20bbce39025577b4594b22f826202e21934619e23549211a1a0e2f0d6b259929234af585e57d8f34d869ad67b11a490c49649e48c8a3),
  (0x92c91a8bb, 0x240251af),
  (0x92c91a8bf, 0x1ae0251af),
  (0x92d16e48d, 0x2f40251af),
  (0x92c91a8c1, 0x4f20251af),
  (0x92c91a8bd, 0xd320251af),
  (0x92c92e0b6, 0x5e00251af),
  (0x92c92e076, 0xd1e0251af),
  (0x92c92a0b4, 0x3120251af),
  (0x92d3c249f, 0xe8e0251af),
  (0x92d34249b, 0x4a0251af),
  (0x92c92e95b, 0x1a60251af),
  (0x92c92e961, 0x2de0251af),
  (0x92c92e95f, 0x4c60251af),
  (0x92d37e49d, 0x61e0251af),
  (0x92d2ba497, 0x77e0251af),
  (0x92c9360ba, 0x9ae0251af),
  (0x92c2b0499, 0xa260251af),
  (0x92d33e49b, 0xaea0251af),
  (0x92c92a93d, 0xce60251af),
  (0x4d76b7e4b5, 0x15fcb3518d),
  (0x96a536, 0x11a4b3518d),
  (0x96a4b6, 0x874b3518d),
  (0x12d6b3b35b, 0x1286b3518d),
  (0x12d6b3f35b, 0x1340b3518d),
  (0x56a2b6, 0x1eab3518d)
]
private def learned53 : Array (Nat × Nat) := #[
  (0x167535b, 0x834b3518d),
  (0x4d7516a48d, 0x1538b3518d),
  (0x26bab3c, 0x106eb3518d),
  (0x26bab5c, 0x9c4b3518d),
  (0x4d74d6b5bf, 0xbb8b3518d),
  (0x4d7516b5bf, 0x61cb3518d),
  (0x4d76b7e0b5, 0xddcb3518d),
  (0x4d7516b5c1, 0xb70b3518d),
  (0x4d7416b5c1, 0x1722b3518d),
  (0x12d66bf5e1, 0x8e2b3518d),
  (0x1ad66bf5e1, 0x1544b3518d),
  (0x22d66bf5e1, 0x352b3518d),
  (0x567cd6b35b, 0x15cb3518d),
  (0x22d6b3f35b, 0x72b3518d),
  (0x4d7496a04d, 0x774b3518d),
  (0x4d7496a4bc, 0xfeab3518d),
  (0x4d7496b5c1, 0x594b3518d),
  (0x11b66ba6b5, 0x145cb3518d),
  (0x6f866bb5bf, 0x149cb3518d),
  (0x4d7405a2b5, 0xa9cb3518d),
  (0x26beb3e, 0x4ceb3518d),
  (0x26beb5e, 0x1378b3518d),
  (0x22d66be08d, 0xb76b3518d),
  (0x1a3516b35f, 0x1002b3518d),
  (0x4d7c96a04d, 0xdf0b3518d),
  (0x22d491b35f, 0x1058b3518d),
  (0x1ad66be06d, 0xc5cb3518d),
  (0x4d7cd6a26d, 0x5e8b3518d),
  (0x11b66be6b5, 0x9a0b3518d),
  (0x11ad16a68d, 0xfeeb3518d),
  (0x22d40d668d, 0x674b3518d),
  (0x22d451a256, 0x6a2b3518d)
]
private def learned54 : Array (Nat × Nat) := #[
  (0x12d48f535b, 0x1064b3518d),
  (0x12d66be59e, 0x3d2b3518d),
  (0x12d66be49e, 0x9b2b3518d),
  (0x9a624f, 0x1c440251af),
  (0x135416824f, 0x132c0251af),
  (0x2d7449a4b7, 0xaf00251af),
  (0x93496eb61, 0xb640251af),
  (0x49a4b5, 0x18f166a31a0251af),
  (0x9356b64b7, 0xd820251af),
  (0x2d7c49a4b7, 0x112c0251af),
  (0x1678b5d, 0xadab3518d),
  (0x22d491a04b, 0x1164b3518d),
  (0x4d7ebc20b5, 0x1366b3518d),
  (0x924f4247b, 0x3220251af),
  (0x924f3e47b, 0xdae0251af),
  (0x66feb3acfd136ef8452a6b5, 0x1ea0b3518d),
  (0x924d1a46b, 0x35a0251af),
  (0x9248d66a1, 0x6620251af),
  (0x66feb3b35b, 0x99eb3518d),
  (0x66feb3ad5b, 0xf44ad518e),
  (0x4d74a6e255, 0x17e0251af),
  (0x14de6b6255, 0xb360251af),
  (0x95677e53d, 0xb380251af),
  (0x4e744aa53b, 0xbe40251af),
  (0x14de6c2255, 0x104c0251af),
  (0x14de6be255, 0x140c0251af),
  (0x9567c253f, 0x159e0251af),
  (0x14dc16c255, 0x11aa0251af),
  (0x14dc4aa056, 0x94e0251af),
  (0x9542b0539, 0xb260251af),
  (0x954a7615a, 0xb820251af),
  (0x2f7ed59, 0x1c08ad518e)
]
private def learned55 : Array (Nat × Nat) := #[
  (0x6f86b7ed5d, 0xdc2ad518e),
  (0x2f3ad59, 0x1bb6ad518e),
  (0x1a404a206a, 0x4fc0251af),
  (0x34ec9aa24f, 0x940251af),
  (0x12d66b64ba, 0x2cab3518d),
  (0x26b6b5a, 0xf52b3518d),
  (0x92c92a93b, 0x10cc0251af),
  (0x92c92a93f, 0x15280251af),
  (0x92d26e495, 0x16460251af),
  (0x116a936, 0x1f2b3518d),
  (0x116e936, 0x626b3518d),
  (0x12d66b75a1, 0x1cb3518d),
  (0x1ad66b75a1, 0x998b3518d),
  (0x22d66b75a1, 0x3d0b3518d),
  (0x9e6251, 0x1a780251af),
  (0x13d4168251, 0x103c0251af),
  (0x1b400dc251, 0x13de0251af),
  (0x4d6c96a04d, 0x34b3518d),
  (0x12d409b361, 0xa7eb3518d),
  (0x1a480d4253, 0xf4a0251af),
  (0x4d6cd6a6ba, 0x760b3518d),
  (0x492473, 0x1c060251af),
  (0x8de249, 0x1ab00251af),
  (0xd6a6b6, 0xf4b3518d),
  (0xd6a736, 0x5d8b3518d),
  (0x11b40926b5, 0xe30b3518d),
  (0x11b66b66b5, 0x2a4b3518d),
  (0x1ad405226d, 0xcaab3518d),
  (0x1ad44da256, 0xceeb3518d),
  (0x11b4d6b361, 0x8aeb3518d),
  (0x4d6cd6a75a, 0xfab3518d),
  (0x1ad66ba79c, 0x1c0b3518d)
]
private def learned56 : Array (Nat × Nat) := #[
  (0x1ad40da056, 0x1042b3518d),
  (0x1ad66be69e, 0x14b0b3518d),
  (0x9248da6c1, 0x4c20251af),
  (0x9248da6bb, 0x53c0251af),
  (0x9248da6bf, 0x8420251af),
  (0x9248da6b7, 0xbc60251af),
  (0x16c0b5, 0xd34b3518d),
  (0x492028, 0x13fc0251af),
  (0xe6c6b7, 0x358b3518d),
  (0x1a3516a736, 0x1b6b3518d),
  (0x9248ea737, 0x7d60251af),
  (0x9248ea0b4, 0x97c0251af),
  (0x35749ae24f, 0x3e80251af),
  (0x93c9ae0b6, 0xe080251af),
  (0x4d6cd6a69a, 0x822b3518d),
  (0x92d33a49b, 0x10a20251af),
  (0x116a8b6, 0x49ab3518d),
  (0x4d7516a95c, 0x16fcb3518d),
  (0xe8253, 0x1c140251af),
  (0x128253, 0x1c3a0251af),
  (0x4a60b4, 0x1c280251af),
  (0x9248f2158, 0x13f60251af),
  (0x9342b04b9, 0x14a80251af),
  (0x1ad66b606d, 0x39ab3518d),
  (0x1ad40db361, 0xb10b3518d),
  (0x22d451a02b, 0xa24b3518d),
  (0x9242b447b, 0x9b40251af),
  (0x9342b44bb, 0x10700251af),
  (0x92c93615a, 0x12840251af),
  (0x22d66b695a, 0x63ab3518d),
  (0x4d7516a8bc, 0x224b3518d),
  (0x22d411b35b, 0xeb3518d)
]
private def learned57 : Array (Nat × Nat) := #[
  (0x4d7411a8b5, 0x44ab3518d),
  (0x22d411b361, 0x1710b3518d),
  (0x66fcb3a25b, 0x3de0251af),
  (0x6784b3e25b, 0x16400251af),
  (0x22d66be95e, 0x48cb3518d),
  (0x5784abe257, 0xcd00251af),
  (0x93497609a, 0x101a0251af),
  (0x1ad66c2760, 0xa02b3518d),
  (0x9357c24bf, 0x54c0251af),
  (0x93497607a, 0x115a0251af),
  (0x9248ee096, 0x2c0251af),
  (0x9357824bd, 0x45e0251af),
  (0x924fc247f, 0x7d00251af),
  (0x49a02c, 0x8960251af),
  (0x92c0d848d, 0x93a0251af),
  (0x934976ba1, 0x9620251af),
  (0x9248da08c, 0x98c0251af),
  (0x924d2a46b, 0xa640251af),
  (0x924eb6477, 0xad80251af),
  (0x9248ee75f, 0xe540251af),
  (0x49e08c, 0x18280251af),
  (0x9248ee0b6, 0xef60251af),
  (0x9248d669b, 0xf100251af),
  (0x93577e4bd, 0xff40251af),
  (0x92d38249d, 0x11740251af),
  (0x93573e4bb, 0x131c0251af),
  (0x9248d669f, 0x156c0251af),
  (0x9248ee761, 0x16020251af),
  (0x9248d6697, 0x17600251af),
  (0x49e06c, 0x1c160251af),
  (0x23404a208e, 0xa360251af),
  (0x22d04aa08c, 0x45c0251af)
]
private def learned58 : Array (Nat × Nat) := #[
  (0x1ad04aa06c, 0x76a0251af),
  (0x6f844ba5bf, 0x12fa0251af),
  (0x56744ae55b, 0x6ee0251af),
  (0x93c9b60ba, 0x6d40251af),
  (0x57044ae55d, 0x6760251af),
  (0x9248f60ba, 0x13a0251af),
  (0x22d4d1a696, 0xda6b3518d),
  (0x1a3516b361, 0x1154b3518d),
  (0x22d4d1b35b, 0x7d4b3518d),
  (0x22d491a536, 0xdd8b3518d),
  (0x22d491a476, 0xe60b3518d),
  (0x22d491b361, 0x160cb3518d),
  (0x22d66b648d, 0x1230b3518d),
  (0x22d491a496, 0xa0eb3518d),
  (0x22d6b3b35b, 0x6b4b3518d),
  (0x4d7516a99c, 0x10c0b3518d),
  (0x22d66be99e, 0x137ab3518d),
  (0x22d66b68ba, 0xfe2b3518d),
  (0x26c2b60, 0x384b3518d),
  (0x22d53c1361, 0x1318b3518d),
  (0x22d66c2960, 0x5b4b3518d),
  (0x1ad66c26a0, 0x5b2b3518d),
  (0x1ad66c27a0, 0xfcab3518d),
  (0x567dab6bbe, 0xed8ad518e),
  (0x4d6eb3a0b5, 0xb8ab3518d),
  (0x12d66b649a, 0xec8b3518d),
  (0x4d6eb3f9e1, 0x112b3518d),
  (0x4d6c16b5a1, 0x1084b3518d),
  (0x4d6eb3e0b5, 0x1416b3518d),
  (0x93cd1c06a, 0x4d20251af),
  (0x567dab79e1, 0xe42ad518e),
  (0x9540d4694, 0x3c20251af)
]
private def learned59 : Array (Nat × Nat) := #[
  (0x3576b82be0, 0x21aad518e),
  (0x16b6ada, 0xc4ad518e),
  (0x4d6c16a0ba, 0xdbcb3518d),
  (0x4d6e2fb19e8ad6f81ef88f8, 0x2124b3518d),
  (0x9259f046b, 0x21a40251af),
  (0x66fb7c26d04684d76f3824c69b92d6b3acf8, 0x1648b58c452de9873c6432c4b56648f0be81391729bc30d8e6a19028e6391374c91a5a42c566500268d160146bd009b63c055bc668c7a714646223d90c4dec3aa26c8f20161d01bcaf4de69b0c4b526902593d8b3af644a65425352688ac702b453662b39a3335926a),
  (0x337cf189aede708d6d378ad09704d4028, 0x6630471bf89cacc91e1a047350c83472fe9a5a42d1e5a40f34d86),
  (0x19be78c1ad26bb79c2358931a6e04c8ad4d684b868f, 0xb7c49a0e8a3d8bf0d24f3668ed4901710ca3c067c5e1a2628eb991366c7809cccc0d1b8a268d164796900bcafb1e69b0cf781ee36922a11b009cd9d84c24722c),
  (0xcdf6f85e308d09aede708d624c69ba35096b59d, 0xd7a01432f0a3079c5249c006e22d13723024d3134de17f06929a434699a096cc38b79648b58c5967b99956734666b24d5158e053676131acc8f8de57a6f34d867bc0f7345366096a4d204b27b),
  (0x66fb7c2f184684d76f3846b12634dd1a84b5, 0xbfa268d160136c79a32fe04d9a2668ed4937870b8bc36751e1a44f14dcc8ac2a0566ccd40964f66d24542360139b3b098d6647c24722c),
  (0x66fb7c2f1846856faf3824a, 0x2b5577a6484ba51cace68c91cad94e695c3358e386ac1182351e2808da546f66acacd2a023da35cd197f046ebe7025577c56373091d8506f046001710cbc536751e033e26e68b1786b58a3a10096666cd5aa234690ac34d494c91914624722c4796901bcaf4c5e57d8f34d869ad67b3de07b88d248624b24f),
  (0x19be12622d493535b, 0x1b3af14dcc1786b5c56150096664d59b31b),
  (0x337dbe178c2342b7d79c, 0xae139a28e1bd9ab09755aa46ebe72395b2812abbd779c726f046001710cb4593c04dd6c42f0be42686f492c9d809a525317c35324d930df7939d3796b39de65f69a46cd6734666b26704992dc023603a66cc701165da8b52dd5ac62cace36e5166494cf680a24502d923467449266e24ce1b125927de70be1ef03dd39ad172360139b3b098d6647c24722c3795e98bcafb1e69b0d35acf6),
  (0x1243c60d695bebce92d09aa46a, 0x232d2f03159de8ab3785f3d6fc9d48dcd580b329137b0ea89301819ed8b4f78458bce0ddc56b1b23390c91783dc47b046bc534891e1a926967e33471e99b3b09a6b59ecf18c558cd22545e8fbaf79c1c4cec0c),
  (0x56f91ae68e247b5f6f3e4bc, 0x5c935e1aa5ab4f6e8d63a8),
  (0xdf0bc62b7d79d126a35cd1c48f, 0x20eb5be98d8ce6b6aefcbe177810a4bb33bbce519c5e3571af4960d1873268b296346a3451a1a0f17a3eebde7072d6c9c26b59ec4b3294),
  (0x490f1837ad67449735b, 0x6812698568bb25824992d922c92816664a8b331b),
  (0x1be19ae92d8da4f7a125d67da308b5, 0x4c1537c95849a4c19df6a8456a2ae3385d6d1829a5ac32fe77a2809a09e179cda8126980cef154ab7e4e808b2ed45a96eacec9bda29b9b17825f),
  (0x1246f85e315be8ce92d8da468e7bd092eb3ed18, 0x615924c96d2690160b3275adf455e77a2823385d779c1bb68c4b7456968917e4ae8bb25824592522cccf91a0a5917825f3795e9bcd361a6b59ecd14dcd),
  (0x1be178c4d762fb79d25b3465a788b5, 0x10c9a3039e4d02e28ce83a8934c056ad9fd3bc552adf93a022cbb516a5bab3b26f),
  (0x9ae892d1815c1, 0x615924c96d2690160b3275),
  (0x9237c2f189aec5f6f3a4b6247092da32d3c, 0x2d1ca2c44649325b128970a4ea924164dc73bc1cf8ce83ad6fcd05a3080e8d087845f92ba2ec9609164948b334059d9379bcaf4de69b0d178d5c),
  (0x248df0bc60d688d0adf5e7449ad36, 0x34dd1665da68a67d045980a2d19a44988648d073268c6b6c6741d49a05c55be98d5ab6d92efcbe177810a4ba28669d9a11bc1fcaf39467178d5c68b99fd6734666b267a2488a324699e3de31699ecf4e68c33c46a92411a4ce8da58984d2c474695eb1bcaf4de69b0d59ac518cd22545e8fbaf79c1c6d0e4625994a11b009cd9d84c6b486c25a9492d6c9c26b59ec46adeb),
  (0x1246f85e306b49aebc6849b5c036a4d6a77c46a, 0x92692e9471a701e67343265ac2a3a5e232f3bd15779cda823933a456b1b23390c91783dc1470cfbc534891e1a926967e33471e9a3cb481e69b0c6b486c25a9492d6c9c08d5bd759cd19),
  (0x9aeb4dcd24d38249e785ab44bc, 0x5ce91808826a96cc6722ac4986c715a7f62690b956fb8a5ab5446914de0),
  (0x4d7449a6d269bcefab3e6927bd09291a4d18, 0x8848c0c9c6735416b052b3be64d5df97c12ecd15ab26579de8a024836dde736a122c55f17825f69b71bacec9bc96a524b5b270),
  (0x26bad5869bcef88d624a8cf8bcd2324bc, 0x26d923028c49001849d38d9354b64d2589a24cbe449a22713485c9ab5446492be6),
  (0x6f85e308d09aec5f6f3a24d36934dc8d624a, 0x9b648c0a11241ab5a31adab56db25de04292ecd1d22c40e2f00d5bce519c6741d62f1ab8d17346468683923228daae55c4b52925ad93856fb8a6779c6ad3ab69ace68ccd638e2b358a2690def7bc62d33dc6c091d8508f069d3470fda3cb481e69b0c4b3294),
  (0x1246f85e306b446856faf3a24d, 0x10a4ba1725de6b6934af91a308644d02e2126980ad5b3f81165da8b52dd17806aa2cc92a33a0eb178d5c24592c345ccfd1751ce68c24a46961212346749e19d82493487bc62d33dc6c091d8508f069d3470fd91a4d12b39a333bce359ac71c1b49151a756d35bee2969a9a19b4391896a5244b32942360139b3b0996b64e08f2d203795e9bcd361a6b59ed59ac5178c62ac66912a2f47dd7bce0e),
  (0x1243c60d6935dbcebc680995c09df4d684a846a, 0x132426ec2f0136c79bd8754de031426d24267b62d25e232def08b19de8abbce6d4456b1b23390c91783dc1470cfa3d8235e29a448f0d4934b3f19a38f4c8d804e6cec26),
  (0x3c60da08d0bcebc6849804cae04ef84a8f7b, 0x8abcef465c56b1b233843c97818a78a70b9bc30bcd2d216268d161374c9009b63cd18f4e6f61d51364795e736a19ed8b5178566),
  (0x6b4237c67449804c68c1a4233c68f, 0x14104d9b1e6d028f0132feb462c484d1a2c8d0d2d)
]
private def learned60 : Array (Nat × Nat) := #[
  (0x35a11bd1a119d126123c09825468c1a40d1b19e, 0xd0136817589b0b8da3077002672f46829609a241cd1a6986cec26),
  (0x1ad08de24c46a813277c46b348467e2ba68f, 0xd8f1363641b4037804cbfad181cf68a6bf89a3459a7528c8d0d2d),
  (0x78c1ad08de8d0bcec67449848f45a23540995c09df09508d717b, 0x1a026d0dcd136171b45159404ce5e8d052c1344839a34d3a2b515719d34d34569b9a3b524de17588f008d37b2d0677a2811ec8b179cda868b6ae3de4d2de318aa6cec26),
  (0x1ad11a004c12a45e8d1ad18, 0x39789a241c04c5c668cd2d136680a340e18da04be6cec26),
  (0x24c46a813277c46b348467cda468f, 0x1b1e26c6c80132feb46073c4d1a2cd3a946),
  (0x1246f85e306b44684d762fb79d1260929a6c4b5, 0x98716f13c44b525a26c2e35de6b6b4e873c04ce5ed187321344839a34d451a0cd26d014368b9a822d0a023391f268ad37cef6821a3b524de0fe579ca334781ee45e4d3c8d2694b56e32129950cd649aa7789095bf27d25d93e012c9ec96a4d25352682360139b3b0996764deb5b270acd628bc6315633489448c8a3459937122b5a51a57ac6d2c4c),
  (0x248df0bc60d688d0adf5e74494d36, 0x14b1a2dab868c33c8bc06a91a4ce91a1a0e2f0d6b2599a9134b11d1a57ad35acf68bd1f75ef383849669248c8a3),
  (0xbce8930da93be4690131ef517b, 0x2fe9a39ebc4d1a2c026d8f47b22c1a314b04d8a08d36cfabce6d4345b5726f1b4e6d0d18),
  (0x78c1ad11a179d78d0932b806d446a4ef84a804c, 0x5fd13468b009b63cd197f026cd133476a49bc1fc85e01aa8f03dc8bc9aa3de4d2cd9d84c8d0dea),
  (0x1246f85e306b446856faf3a24a, 0x132a690def48b15789a35388d07a668cbf868b6ae0098588d1da926f04608bc06a80b88651e033e26e68b1786b58a3a1009664f604b3554686f5094ca86779c6a8d215829a1541b49151a756d35bee2969a9a9923228c8d804e6cec264796901bcaf4de69b0d35acf678c62ac66912a2f47dd7bce0e26a1f0093386c496692d572ae),
  (0x467449759f24b134f3c2d1b, 0x982a6f9e609343a89580e8),
  (0xb3dbcec67449c24b45ad67def55c09df1258da517b, 0x982a6f92b09349833bed508ad455c670bada326af9de8a02682785e736a1a2dab8d14dcd),
  (0x22fa24b24b5e7da324d3, 0x930a6f385493418e9562bb),
  (0x19bedf0bc611a15be, 0x1898d34929369363126c985378cf6bbcd6d69d0e7b4610c89a26b319d0752695f2345897c5e01ab79ca338bc9ac1b436ac92a4c44932b59de2a922ecbad2b65bd5bf27449a95b3de316ab39a328b324a67b4054d64cf49140b648d19d1249ab093386c49669319a44aacd628de6cce4de57a6b3b26f79a6c345e8fba6b59ed7bce0e2360139b3b098d6647c24722c),
  (0x66fa6b897b25a1b48d1ed36, 0x364d1878134b3f1c668d608d0678f18c1b4695eb091c8b26b0b6139ad17),
  (0x6f86b7e4b424991ac4d6691, 0x4b6816894a4d48955ad632246a7b5e340551bcd149af6c63cd34804985848f21fb478681356cab499d818690def),
  (0x37c2f1846856fdab4f7b1268929a3046b, 0x29225a94aa3508c16b18b28f68d767b8d8123b0a11e0d3a68f35c1344ca9a437bcd18a584906db48b157a34341c9191464b3294),
  (0xcdf6f86b7e97b126b4e04de699479346c9af19d, 0x442691b1b4e03cc49a5b46d302425d04282d1295f34952bbcd6d5ad71a23e08de3390c8f18c559cd68bcd6c9fc0565f4cf8d51),
  (0xcdf6f85e308d0bce0934494d18, 0x884d236369c0798934b6897410a6d266105a252aef101896a52ab5ac645ac622bc680a9e306b11bc8b98cd9af1352ad0da8f5ad181b24786a49a59f8cd1c7a646935d69a9ad9a314b04d8a08d36e379cd68bcd6c9fdab00f0d5b2adacd0ecd6f4d69ef03dc978bbd36872311b009cd9d84c6b323e123916234341c9191464b3294),
  (0x66f9e306b46ad25ec9680b636a12f1e3446a, 0x11900a00a0521c4824d2da2375f3934811008c96e4d4ab448b44e8a3867cde0314d380f336a3d6a3c3524d2cfc668e3d39cd68b91b009cd9d84c24722c),
  (0x37c35bf6ad3dee2f64b41253c688d68d6, 0x3123479ae23c30a04d132a4906db24746ba459e191ec460690def),
  (0x19bedf0bc611a179c25a092896c0b636a2350978f1a, 0x34784e0a440260eb2476141348110e2d11026e46047834eb4e1f3cde17f068e25a12696d01222bcd185244d48a946a9b091a4d82735a2e6b323e6ac03c356cab6b343b35bd35a7bc0f745e0f292f177a48c8a3),
  (0x66f9e306b46ad25ec5684b605b1b5097846a, 0x48d09b9df44d96b46f29c601331311b80a1e69a400282324795be8a4389049a5b44d204402325b9352ad122d13a28e19f69c0799b51eb44d1a388f0d4934b3f19a40144d1c7a739ad1779b71591b009cd9d84c24722c),
  (0x6f85e315bf25a09288d6691, 0x26b826899524836da45a2751e1a04690def),
  (0x66fb7c2f184685e7049a24a, 0x52201307589c3478e2d11026e4602690221bc2fe049a5b4d381740244579a30a489a91528f68d746a4b0123b0a11e0d3a68f3642349b1bc64d8897410a8d285036933082d129577880c4b52951591302d6b52d6b1ad8b38ddf69a152345cd7c91914739ad172360139b3b098d6647c24722c9ad93fb5601e1ab655b59a1d9ade9ad3de07ba2f0794978bbd8bd1f75ef2a9c96652802b2fa),
  (0x9237c2f1846856feb3af7b25a092da6e8d5, 0x5f391b9ab0de0f9c6f60248de68a3c680dd2b143135e3c84ad018a2fc95c9158824f011312798582314151665ba8b45bd34a584925496416894ab5ab0a5ac62cb3da02891a33a46862f),
  (0x337dbe178c2342f3824d, 0x2220e2d4846f0bf8238717a34cd99a691b268c24a67b40511a18bc91a33a24936525994a091c8b2b343b33585b09ad93fd6f4d6a735a2ef781ee),
  (0x19bedf09ad11a15bf7bda5ec4984b5, 0x90b34b920809b63d9f1c0e2532a502595fbe692a66bda288f82378de01523c3524d1c5f8268d163463d3a3d90c44d91e4cf6c5978c622ad62c29e358c8b5a65325a93494d49a0d9d84d59a1d9),
  (0x490f1835a35692f624c25a12d816c46a, 0x2301bc2f9c4dd23446e02801411909b2e0808c96e91689d1470cf9b51eb51e1a926967e33471e991b009cd9d84c290dbc),
  (0x19bedf0bc611a179c, 0x148804c1d67168881372301bc2fe009115e68c29246a11823da35c91d8508f069d3479b211a4da51a50a048c8a312402d922b1051665ba0b44a545a2de92d194d6b5614d348d95ac62c93c044d9ec0c024e50913870c133b0309666d024ce1b1259b3a5e2ef5ef03dc24722c35991f4d616c26b64ff39ad176ac03c356cab6b343b35bd35a),
  (0x26b919d23592d11a4d36, 0x3991a30cf1a30f028d2bd6),
  (0x1be178c467449a69268c89291a44b7, 0x138a4b72e348d4f692426d96f4680156d0e8de68a246050af787dd35f31f68c71a45eb52d6be526b5b292)
]
private def learned61 : Array (Nat × Nat) := #[
  (0xdf0c6755b2919125123c96d7bf, 0x136c9182c1248356a358191af4b32b56c60),
  (0x1be178c23426b8d5c379c6748d6ad9126b46523224a, 0x149235260cd197f117a3ee4694285ef4db496a6d8d3536b468683923228cd21bde4b3294),
  (0x1be13693464496cfd68d5efd16b360, 0x9e695f25f4bd4071250aec9a086424d3010453b82cdb6c1a3473d37a1a58de68a255b6a892e4c8156d0e),
  (0x248df0bc626b919d2358934da4d1937a892d9fad36, 0x2191340b8849a6024b52930459772d7cc7e6be6de8b324a24592b22d19a56ad8c17bc3ee4689b5b461e062f45484b3294),
  (0x6f85e304f38ce8934da4d19125b3f4d1c4b7, 0x92b122b105168cd28b336f4683995ef0fba6be63ed18e348bd6a5ad5b89d6be526b5b292),
  (0x6f86b7f17a279b46449717d, 0x13725680c4a2d68e8bf257128970922b10492a4b20b32d345996e82d1295168b7ab5ad4b),
  (0x6f844968d569b9b52f7e8b6, 0x6966bc79137a22045f92bb4d9c38914d46b56c60),
  (0x491be178c11bd1a15bf8bd46748d624d, 0x25dc08b3019af9b789310c9166494d18e3424592b2d696f516a6e64d02e25ab6305ef0fba2f66e46d266125a9b8b4d4dc11a584868c24a67d05892346744926dc916207379520345897cd21bde46ebe736872312cca51e6dc5735b27f6ad95693c24f0de0fe4ad6c6b57b2603de1598d5da2a46adeb),
  (0xdf0d6fc498537369ac662fa26f, 0x3da2ad3240154aa496109a252d01),
  (0xdf09b42b7f17a12614dc92695c36989ad63317d, 0x1c80e2d176270d4734a5d781493480a87b455a6d848b1039a434d404c5c626d375),
  (0x1be1246b3f6f7e8b5, 0xdb09bd0d2acdab0e6be630556d63),
  (0x35a23422f44b568c0560d1ab39, 0x9a8094caa8094296536ae3),
  (0x6f85e306b446856fe2f424c246924d2b8d18, 0x4d404a654a04b2bf9af0d2cde850566e6f068ad374599bb855b43af787dd17b37658b6ff09a241d9f4e7ccf889f346696a340e18da04be6cec263783f914d49a0965ad62f00d5),
  (0x37c2f1835a11bd1a15bf8bd0931a3424a, 0x28337a1a559b0a5cd7cafc095b1e0265fd45949d09a3458d159fa26c6c83463991b428ed1a14aa556d630ab6875ef0fba2f5a96d173794ad03b924274492818048c8a32456b49a3b5251e07b84d43e06ab628356cab56b4ca64b52692596b58bc03549a086424ce1b),
  (0xcdf6f85e308d0, 0x24be95f32124a15dcd7cdbd2adb557bc3ee8bd6a5b45897cda1b564932b549a95b22cb1059f416248a05b2468ce8924de89a0864d18e345ad32992d49a4965ad624ce1b1259ba11a0f4e3346b068ed4917806a93c24f1e312b48f03dc8bc6115e6cdaa6b64ff5bd35a2360139b3b098d6647c24722c),
  (0x19bedf0bc6049b5be, 0x3131a682e46d228625d042aef35b49a57c8d1843217806a9340b89a7668519d0758bc9ac345ccfeb39a3335931b7bc62d46691296ad9fd59ac51bcd922b3d818092a4c424d30125a9494ef15492b65bd5bf274045976ad6c9c16764df17a3ee9ad67b5ef38389197d268cbee45a96e933b030da1c8c46c0273676131acc8f848e458248d6924559312cca5116586a8cf37b),
  (0x9237c26d045a92d1e38cf8, 0x7ce8de68a1bc2f9e6be5dc46e6ac0459809bd87544980c04cec0c),
  (0xdf0a2d4da424b68d3466f7f360, 0x60c3468e799f66df1bcd14),
  (0xcdf6f85e3024d, 0x10c89a05c424d30125a949822cbb96be63f35f37ebde1f745eb52da2c4bf178c22bcd0f73de31659ee6fad18e348cd1ac3c631156b1614f1ac645ab6cd2d696f6b343b335b27fade9be09235a491564c6d0e4625994a11b009cd9d84c6b323e12391622d4b7516586a8cf37b),
  (0x4e7516e24bacfb3e496af7b, 0x126124d3b026f2d65671b72b58c59),
  (0x337cf18237a2d449d35d8becefab3ef7a, 0x62634d24a4da4d8c49b2614de33daef35b5a7439ed184328ce83a934af909a26b2d1625f17806ade728ce2f26b119a44abcd0f72cec9beb7e4e88bb2eb24a931256cb78da1b5649326649d4c324d4ad8491ad248b26e),
  (0xcdf6f85e315be, 0xad525d28e2ef38e4e695c2d164f037b35613437a48dd7ce472b65025577934a4a4de08c117c13101710c926c9844dcd162f0d6b4de5ac92cce01a691b2b58c597bc9c0b3d8182b39a324ced3f9ac99c124c9989325b8046c071246b4cef15485e57d86f2bd349d4c3266cc701165da48b26e59d937bcd361a2f47dd35acf6bde7074e6b45c8d804e6cec2635991f091c8b126a56c8b52dd45961aa33cdec499c3624b37f),
  (0x337dbe178c14dc91b79c, 0x4c24580021568f6962c6200552a929c95212c1ad44a585e26e99258d42a809ae1def92226f61d513647933db1662f0794f781ee9cd68b9b3b0989197d224b37f5ac5855668764092530af61234576c19a2a4e8d6647c6f07ce8de68a4d7cc61e358c8b5a5bdade9c122d4b7516586a8cf37b),
  (0x19bedf0bc60a6e48d, 0x45d9c59c80d2975e2706cd02a1ed0098b8cab64784913761369baac5c8ecda04be9162078bc6115e6ce0da2da9717a3eebde9bbb3eaba5f796a295a0778de68a1254c6a6be6300492981346199a43758d247de68a93a9ad93fbc6b1908e0c2c4d043268c71a4668d61e3188ab58b0aacd0ecad696f6b7a7048b52dd45961aa33cdec499c3624b37f2360139b3b098d6647c24722c),
  (0xcdf6f85e3024b, 0x24be95f32124a15dcd7cdf92adb557bc3ee8bd6a5b45897e2f184579a1ee7bc62cb3d8180da1b564ced3f24995a91b009cd9d84c6b323e12391624d4ada6b64fe4d043268c71a4668d61e3188ab58b0aacd0ecad696f6b7a7048b52dd45961aa33cdec499c3624b37f),
  (0x66fb7c2f18, 0x27085353162456b48924e1516586a8cf37b),
  (0x1be15acde7523246f36a0935aba693, 0x6d95e7371177810b378cfa25d02834da7d4da890ed572ae),
  (0x37c317a5acd67c49a4bd, 0xd2b9de295bce6d92efcbe177810ab58e3f),
  (0x248df0bc66f3a24d25e092891f35d, 0x16c424d2d91374a71352e0404da9c8f699324755e89a1134d1c3f66f0058346043a3c1b1c8d00a26d405046a3db9a44e1cde57a68f2d202690b9356a88de69b0cf78c5a67b61a345b3f1aae55c91618dbde63045eb7889664d26d26612360139b3afacd69c5c46adeb78a6c234d30c8969c64b56d25),
  (0x1245e7416d37d48c8ad0d6846f36a12f0d7846a, 0x66d39b18889c95f88e483802662601450c8a3adf51e40b424d2da1493e3934a0326f19f40464b726a55a24d895da6d3ea734bed36a24389a3470d25bac8f0d493480289a38f4daae55cf36d6e),
  (0x78cde76f7c24a247b5708d624f, 0x2368d2ccc4d36cfa4bd0ca4de016892d2fe8f21fb4bc1db1a3a64d1ed70248eabd478363a3522a49aa5b44d261e69a6190ad3500169c32f78c5a67b61a345b3f1aae55c4b326925a7192d5b495e6dadd37ad34),
  (0x921a6f79d05b12d8d684d079c11ac49c691, 0x34401301589a46c626e77d69b67d1bca7188dd2120262139bc02d3cd3480de13422682c24790fda3c3524d21bde4b3269)
]
private def learned62 : Array (Nat × Nat) := #[
  (0x24878cde766fa4bc24791ac49c8f3, 0xcda7363111391c991c992804d29c49299023748489bad8926c4b06f29723785fc134a0326f19f40488af3461491a49239a6cc808d46c749a5e682d3865aae55c8d285069a61913cacb049ca124ced3e25a7192d5b495e29b08f36d6e),
  (0x179dbdf12d8978d5c23589384a88f978d9bc84d668f, 0xbf769b4064de04589a56c45367733793f61bda9d84dd29cf7a1d60136a72350a49e6dadd37ad34),
  (0xcdf6f8449a24a, 0x3930134a7124a6404dd6c427266d49b12c1bca5c809115f378cfa269022235021da6cca4d387cf3494d21a34e38e6c62247264a23748489a1134de1342f183124789c6a3da64cd1e7182532a827959614d0aa049ca124d43e01269c59a437bc8d27146ba0225de203356cab6b799ed35b389469428123228e735a2eb5ad9a05a70cbde31699ed868d16cfc6ab95724586362f5bc42b326c15a6a01accb1119d86a8b32dd45a76592cc9a499da7cf36d6e9bd69a5ef3180da4cc246c0273675f59ad38b88d5bd6f14d8412391612d38caf347944bb388ace68ccd638e2b34a81158d6169a6192d5b4962f1b46f17386),
  (0x921e328b46ac12f049735d, 0x24b08ba8e7245031a34a9c48dd2126f005836a0281bcaf4dab5446f34d8669a61911b009cd9d7d66b4e2e5ab69291ab7ade29b0848d19d),
  (0x34def3a0b64683ce091c251, 0x2471a6d9f48d25059bc5740234c2c9e65780b32d3),
  (0x1be1bcedef8496496adf93e48e248d, 0x29d9ef4eb86f61014ad018a55b6f917e4ae8bb258),
  (0x37c28b6bcedef8496496adf93d49f2471, 0xbd379a5681bc818c9167248b32dd),
  (0x66fb7c224d, 0xdbe45d1c0255a9bcd152da6f09092379c993d9dd89e565824f3915de20356f33da6b6720694b0924a92c91a18bc91a33a24938f25d9c4091c8b1e29b08b5ad9a05a70cbde31699ed868d16cfc6ab9575e68f2919d86a8b32dd45a765bcdb5ba6f5a697bcc605ab692d6734666b1c7159a5408ac6b0c5e368da69864f17386),
  (0x9237c28b6bcedef816c24c27a93e6b7e24b, 0x4849bc34dc8de72668a5f624a92c922816c8d5bd68b32dd),
  (0x490f19bcecdf523224c35e123cde44bc, 0x3930134a7124a6404dcd1627266d49b12c1bca5ca6f19f40488af69b329235021cd2534868cd161342269a3ce30e6c6228f138d2349c502d3865aae55c2b326c15a6a01accb109664d26d26612360139b3afacd69c5c46adeb46942834d30c88e4c9446e9092795960939424499c364ced3e25a7192d5b495e29b08f36d6e),
  (0x3c65ab04b646811acd2026a, 0x363a350a491e089a68c907),
  (0x179d9be92d04988bc46a1bc809826b, 0x18d0e6ccda68a72f13930a809a5384dcd166f29729bc67d34d9948d19a2cf36d6e),
  (0x1243c66f3a8d079c09384d446b, 0x9cb9a3ce31a698640b4e196ab9571accb10d69c5c46adeb26769f12d38c96ada4af14d84),
  (0x491be178cde751a024c5df923d1786f2, 0x286451d08002829447902d0a49f1e6f19f493625769b4fa9a4b7591e1a926900513471e991a4e644d273004aad525d9cb24586362f5bc46b32c4259934bcdb5ba6f5a697bcc6036933091b009cd9d7d66b4e2e78a6c2093386cd7404446adeb46942812d38c96ada4ad34c32),
  (0x9237c2f1945b5e744995bf, 0xa50524f8e028a1949b12b8a3a1000955aa6928464786a4a3c816897671468e3d39bc67d11a4e65a6d00e268d1637952009b2e08d197f046ebe736a02c1bc4e691a50a08ba2ee246451922b5a449272a6ba0225de2032d6b668169c32d572ae48b0c6c5eb7885664d82b4d40359962233b0d51665ba4b326936933091b009cd9d7d66b4e2e2356f5b4d30c89e5658f36d6e9bd69a5ef31809eceec24e50912670d933b4f8969c64b56d2578a6c23de31699ed868d16cfc),
  (0x12422d0dea48c, 0x90937869b91b818cd14bec46adeb),
  (0x248df0bc66f3a8d01261234de4bbf, 0x9cd22e8bb891914624805b),
  (0x921e3379d46809311a979e, 0xd161349cb91a0f4cd18ca468e7af69b67d23d91626f1b88f78c5a67b61a345b3f1aae55c6d26612360139b3afacd69c5c46adeb78a6c234d30c8969c64b56d25),
  (0x337dbe1, 0x3179268ea429229434942300a2864d1c7a68f06c72349cc812ab551a8712268d1625d0281a32fe0da80b06f139d35d0112ef36caf3a73c8d2850246451892016c91673828e8403795e9a3cb481ab5446f34d869ad67b56f4e6c499c3624b394236013bcdb5b89664d28cec353675f5cdeb4d0969c64d572ae45996e9ad38baf798c179a3ca45a765ad5b495a69864f14d848bc6d1bc5ce188d5bd624722c),
  (0xcdf3c644966f2, 0x5ab13c10a449e616956dcb046282a2f1974915c548d2e2f5ef68d91c1eaaf3d4fe7180738cf146891c8b1e318ab19a1ec8bc6d1b4d30c919d86a8b32dd45a765923467492a4b20b4e165ab692def105e2f5bc5bdf39f),
  (0x66f9e3224b, 0xdbe45d292255a9bcd152da6f13a034a58492549648d0c5e24722cbcd19bbc53611169d960b4e16bde20bc5eb789779b6579c6958bc6d1e779a637be73eb56d25),
  (0xcdf3c652324d6, 0x1bd523136c8f06c724800c23522a5aae55d79a33778c62ac6687b37be73e48c8a31249d0a33b0d51665ba8b4ecb),
  (0x337cf1925e1bc88d68f3, 0x68f09c27749a40880260eb69c3e781222bcd1852448e22846a363ce6b45daae55cf14d84469428123228c4927428cec3545996ea2d3b2da6986426e7ed38c039bc631563343d824d2da26a9d1245881cd21bde4b326925a7195e68cde2f1b460b4e165ab692def105e2f5bc5bdf39f),
  (0x19be78c92f0de446b, 0x111e2682c248c37a9a38c491e274624d2da26a9d1245881cd21bdef18c558cd0f645e368c169c2d7bc4178bd6f112cc9a499da7c4b4e325ab692de68cdf7be73ef14d84),
  (0xcdf3c6449a6f2, 0xb56278558093caf09aa5b44f2c121265b13cd27189a4b126f257d69d0cd1a62b5c8d27484bd2f55ef68dde7a9fe33c51a26e7ed237484a6698ade75bcf3bcdb56ab9573c631563343d80b32d305a70b5ef105e2f5bc46d26612360139b3afacd69c5c46adeb78a6c2091c8b1a698644b4e32bcd19b92ecc11779b6579c6958bc6d1e779a637be73eb56d25),
  (0x1ab0f1925b1bccd1e46b, 0x6c74784d0a350a48d21bde4b3269),
  (0x66f9e3224d, 0x162497a5ea4d2e245ef68d8a40036f3d4fe02802848c37ac67856451cb848f0d493471e991a4e99a7522c24d2da37c50b81192dc9a956868cbf82375f39b50160de274b3bcdb57cd587b55cab9e318ab19a1ec8bc6d182d385af7882f17ade235996212cc9a4da4cc246c0273675f59ad38b88d5bd6f14d84123916234a1409191462493a146761aa2ccb75169d964b4e325ab692de68cdf7be73ed34c32),
  (0x6ac3c6416c4b624789c40528f3, 0xeb02445792388a11a8d8ef14d84),
  (0x66f9e326f2, 0x223c4d05849186f534718923c4ea0d2090e6d4b820134ee89b2468e300e626e7ed6ab9573c631563343d80b4e16bde20bc5eb788d9d7d66b4e2e2356f5891c8b099da7cf14d842464518924e8519d86a8b32dd45a765893386c4e1c30916a2a1486de092ce9c9664d24b4e325ab692de68cdf7be73f178da3),
  (0x337cf19, 0x340500509186f51472e123c3524d1c7a64693a602325b9a32fe08dd7ce6d40583789d48a436f049674e8d28502464518924e848d804e8cec352599349b3afacd665888b32dd25a71902d3858d69c5d7bc41745a765ad5b495a69864f14d848bd6f111ab7ac48e458d572aebcd19bbc631563343d9bdf39f),
  (0x66f849a6f2, 0x134145f92b892228c919a0e8d052c3467eb11a2b5cd3134ed1a88429e953894af5ca6827a4bd2f55ef229d6f82827bdb1d1bc3cbbcf29d3de31689a09e0cf6060126948934b11d6789240b327369a6abacec9bc915c555bcb0746761acd6b089a2dab8470a428ad63622cbab62f0fe471688837b5d611b986de29c2f3bcdb5bcd19ba6698af7be73ef173aa2676061b439188d804e6cec2635955491ab7ac48e4584b3294),
  (0x337c24d2475e84496b59, 0x3309b4a459a6873ad3a8769ad0c422f04cd26985668ad3724992da2ccb741665a6bded1b45a67f02d3866779b6b79a33725a9492d6b81d9f08c86f8a177cd58791a137c8d804e6cec2635955491ab7ad1a58484f011312759411baf9cde27564b32941239163c5ceaab79a25bdf39f)
]
private def learned63 : Array (Nat × Nat) := #[
  (0x337c24d46ad6fd26e8be, 0x3309b4a459a6873ad3a8769ad0c44ef36d48d804e4b52925ad703b3e1190df142e46ebe73789d59b3b098d655524b32942356f5891c8b1f3561fbdf39f),
  (0x337c24d8bd092d6b048c, 0x259da7522c49d25c369330a77aa209a57c8d3439dadf68d0934c066b64e408a92f45a351a2cb106779b6a46c027278089893aca1675b224b52925ad703b3e1190df142e46ebe73789d59b3b098d655524b32942356f5891c8b1f3561e2f00d5ade6895e78f45e2e755bdf39f),
  (0x19be126923a2f424b, 0x12739ad3c082cc96da68a5a492c2b68c203a4d4eb51a0cd28bd25545a3e3122ceb96ae75919a1ec5ad703b3e1190df142ef9ab0f46a0d4355cabaf3466e8d2c24278089893aca08dd7ce6f13ab68b12f9b439188d804e6cec2635955491ab7ac48e4584b3294ade6895e78f45e2e755bdf39f),
  (0xcdf134091c24a, 0x1227467451cef36d5f3561fbdf39f),
  (0xcdf093491c8b4, 0xc2b24992da4d4eb41664e75bcb078ad2d122f4955174a4848b24a34569bb453734da1c8c6f2a4079b715aef0c51675b22cf846437c50bbe6ac3e779b6a4684df2360139b3b098d6555246adeb46961213c044c49d65046ebe73789d5891c8b1e2e75535ac224685cd345b5722f275e2493b026760612cca52f3466fbdf39f),
  (0x66f849a48e, 0x260926c9849a09e115ab074de22e8934c06b7a4e493a2b7045497a2ccec66b5844d16d5c8bc9d78924ec2779b6b79a3372676063453734da1c8c46c02759d6c8b3e1190df142e46ebe73789d59b3b098d655524b32942356f5891c8b1f3561fbdf39f),
  (0xcdf09362f44be, 0xda5b78e948daa1a6bc3549a30cf11ada3a8d2bd629a09eb4d355e6b56be93448e34954da4e8ada779b6a4b52925ad703b3e1190df142e46ebe73789d59b3b099f3561f5bcd12bcf1e8ef7ce7c9257cc2f00d52341e99a3b524d6555246adeb12391623e1c5891d8508f03dc78b9d512cca5049233a48d3b2),
  (0x66f849b17a, 0x346ab7e65b35ad576ad44734d2f591a85248d233c346354a358191af014eb56d1b5ef97a92f4ecd1f0e2c4683d3ade689123b0a0d1da9379e3d14781ee3c5cea95adbdccf61d537b35612d4a496b5c0ecf846437c50b91baf9cde27566cec2635955492cca508d5bd624722c7cd587ef7ce7c49233a48d3b2),
  (0x66f849b5be, 0x7a6468def3474e49a437811ecc346d405048a3fb5e7b449ab40bd15ab076ab95711b009def18b4cf61d537b35612ecc11778628b3ad9167c2321be285c8dd7ce6f13ab3676131acaaa48d5bd624722c7cd587cef36d4920db69162af68b6ae45e4ed2f3466fbdf39f46868392cca5049233a48d3b2),
  (0x337c24d, 0x9e94d2f5c97a5ea2532a75ef22994f22127bdb1d1bc3cbbcf30d346a69d1ed81a4d04f039a28e1a62b5cd1c7a624d29123919991a0cf09a588e8d2bd6059939b4d355eb7a76a68c52c9ad611345b5722f27688d0d072469d912ecc11678924bbc31459d6c8bde31699f08c8cf61d537c50b9bd9ab08dd7ce6f13ab36872311b009cd9d84c6b2aa925994a11ab7ac48e4593bcdb5bcd19ba6698adf3561fbdf39f),
  (0x66fa2f424b, 0x24b89dea8824e11fad6b81d9f16b64ced3f24995aa4d4ad9168d468b2c4124502dbe6ac3c499c364f093c5ab71912d49a6f3466f5bed1a9ad93392cb5ac5e01aa24b3b6ade6895e78f45e2e755bdf39f),
  (0x19be24745e8d186d0, 0x24991607a0b189492ab6f894eca8c0aa552b1651f25835a894b0be2f5a2026e5f4bde213809ae1def58846f846413635833d91d1b34bb719a1ec56c6e83de159af394666f07f229a93412cb5ac5e01aaf173aa1259db4d74a18092530cf8d9159d37e22cb0d519d14648ad691249dbcef36d5f3561fbdf39f),
  (0xcdf123a2f446b, 0x6b1bde6882de8e1e2f4ff653b2a358b1e8094af6516cf94556d00167115ade02e8ab662202c4f258c3bd095294804d3e493a7414586a31a4b1844d9aa46cf3b857c27e89a30ccd1651519a1ecadf68d4d6c99c965ad62f00d51259db56f344af3c7a2f173aa4576c1a4d4ada6ba50ccf8d9159d37e22cb0d519d14648ad691249dbcef36d5f3561fbdf39f),
  (0x66f891d17a, 0x7c268cbee2349dca33a28c49276e24722c),
  (0x66fa2f624b, 0x260b4537349364c26d0dab4de33dc56ac1c92656a8bb2ebade93924d4ad916588248a05b27860c93413c1a2dab824ce1b1259db2ef0c516764df3bcdb52360139b3b098d664fd35ac22bcd19bef7ce7c8d5bd624722c),
  (0x337c48e, 0xc35459937233a28c915ad22493bb9ad61145e4eeaf3466fbdf39f),
  (0x337d17a2359a351aad37, 0x48b1b49574df0be82552f213617189bb0bcab8ad202672f129951ad7153c094ea653a9ab5de6342ceb6456b5c0ecfe5e0134483b3e227ebbd8dc68caf19ae14cbe6ac3cde0fe44b52692596b58bc035449676c6ce03434768123c0f71e2e7548cebe969d5909234ef2779b6bbdf39f),
  (0x66f8d20cfa, 0x1044d1a2c8f8ac834644f892ced919d7d248d3bc),
  (0xcdf45e88d68d4, 0x1f00da5a26d3a4e81366c7a3e010404cbfa268d163465fc1bc1fc88d84c448d3bc0253a9aceb6459f277c68ed024781ee3e6ac3c965ad62f00d578b9d5092ceda779b6bbdf39f),
  (0x66fa2f446b, 0x9de9a28a411a677e8b47c669a1cead6b81d9f277c68ed027cd587922b5a449233a48d3bc4781ee4d6c99eb79a2579e3d15ab71912d49a4965ad62f00d578b9d5092cedaf3466fbdf39f),
  (0x66fa2f446e, 0x36cb1a8023583471574bc8aadbe2254bae02a95492c05b04a58ca28e3480142b01b62ab6f394665352682596b58bc035408e58d5dec6e8de168bc6b5c45181b28f8ac867c6c8be6ac3d62ca3f17ad10bde213bdeb109674cd53bcdb567b29cbde159919d7d248d3bc9ae9449acb524d1c7a64693c04781ee3c5cea88d5bd624722c6cd2edef7ce7d5b1ba024b3b6),
  (0x337d17a, 0x44d9ac1a39635004556d822ae9790954b2496109a26ad4d1363581b3b5e48da782b1651f3684d3c5eb441a35b177bc4278de168ad70425ef5884cf8d9178d6b8d77b1b9674cd535d28935a9621acb524d315ae68e3d32349e033d94e5ef0acc8f03dc2356f5891c8b2779b6ad9a5db4cd315be6ac3f7be73ef173aa56c6e8092ced919d7d248d3bc),
  (0x337cd37, 0x6c7812c9ec04cbfa4b2d6b3476a48bc36751e1a44268d1678a6361a319484d900f15ab074690ac1b49152b79aae24b3b62469de34db3ea6f1b4e46c0273676131acc9fa6b58451793c2bcd19bef7ce7c8d5bd624722c),
  (0x66f88d64b4, 0xa5868c33c4686839234ef1a2dab91793c2bcd19bef7ce7d1a57acd353c3),
  (0x66f896a68e, 0xd013686e689b0b8da28aca02672f46829609a241d19d7d2d16d5c3676131acc9f88d5bd624722c02593d894ca84a6a4d068ad3737870bbc531b22b560f5bd2674599374d6b08a2f278579a337def9cf922b5a449233a48d3bc),
  (0x337c46b, 0xa0826cd8f36806f00997f5a29afe268d164687229a34f14d1da928f0d2278a636456ac1c0964f75bd2672599e2092ced9a2dab846c0273676131acc9fa6b58451793c2bcd19bef7ce7c8d5bd624722c),
  (0x19be, 0x933d6f2c1c96508115ac6c1470cfbc534891e1a9268e3d32349e323cb480d664fcf34d869ad61145e4f0849676cf173aabcd19bef7ce7c8d5bd624722c),
  (0x49a46b2476f85e335bf, 0x2f78e694004732d834594e891a424de17f08d224745c00791bba05735b94f1a4c4278739093caf09a42560b32d325c97e2ef101816894ab9e74034612534d30c96b5b348b32dd45a79113cb049e69b75358c27acd3752d638fd6ada4b9bd3c7),
  (0x24d8bd11ac91dbe1, 0x2f78e694004732d834594e891a424de17f00b332f46912382e08e917001e46ee815cd6854d6b3dab7a791358c27acd3752d638fd6ada4ad34c3278b16ade6b4c4d184959bd3c7),
  (0x8d569bdefef3824b24b13e48e248d, 0x1e0958b977bc139d66b09cdec2033582474ab6e5a2e495117a4ab9bd3c7),
  (0x12422d89ea48c, 0x5e99bcce71e695a08b32dd),
  (0x235923b7c08d569b89219f2f19, 0xa6f378484a55b72c8de7948bd2552459e59a52c249ecd9c4f2b2c24a92c893cc2c491146f36d0b046282a33b0d66f1b5e0b4e167bd6fc22ccb76f35c4b7bc41745a78ead5b4962f5bc59bd3c7)
]
private def learned64 : Array (Nat × Nat) := #[
  (0x49a48e46ab4dc8ded19bcec6fc49648d, 0x66125a94b1b4a4956b9b173782dd68d5b0cd716ad1a0cd2d3670e45e92aa2d49596adc4b9bd3c7),
  (0x935a6e6b42378bcd6b01588dfa2d49a537a, 0x124ad368d036933092d4a596b9b16d1a6662695f20934c04114ee0b362cb),
  (0x49ad3735a11bef3af1a179c6fd16a4d2, 0x6d634610ca33563024d301cdf682822ca0ebbda9535c2dd9bc9e72d5b8942adc8f9bd3c7),
  (0x24d3693466f3a4d3, 0x19c1a30aad19ac3f5bc2fe4d74a096ba52c4b42e25ab71292dcb8c2adc8f9bd3c7),
  (0x9362f446b2472355a6e248, 0x13cd124451922b10519d86a8b33cf2689e846f0b45e34d4cf7adf8bde48d8bc03549e1278f1895abcd16abc5cf319ed868d1625f36872311b009cd9d84c6b2aa92356f592cca537be7939bd3c7),
  (0x22f5be046ab4dc49268c3501a788e0f19, 0x759ac273ac13d4d613e8a6c9cc534bd712998611acbf4d707ea08a6125cd6e522e1e326f5c1047530278d294b4da8c337cbcd378daf05a70b1bc25b4da499a8b32ddbcd712def105d169e3ab56d2578a6c245eb7888da5879bd3c7),
  (0x924d2c4f34ac056116ab39, 0x60d11acbf4d64ba608a770),
  (0x49b17a23592391aad37, 0x97e91ab0681165066b32ce9ae16ecde359d66e7a68b2d370ab723a55b6ecde0fe44f093cbcd16abc5cf499f10506cec612374761a54c24d3a60e6932fe34f94f1a2ca748da5862473d126760612cca537be7939bd3c7),
  (0x12d08d648e9ae34d89e71bf5ac4d69a328b4, 0x496c9258560b329949a4f8577bfce6b881119b36b68d5b0a3419a517e4ae8b5256124451922b10519d86af16c32),
  (0x34daf3b1bf67d934916b35e, 0x9808229dc0498cccb36d6768d2044de0b742adc8f9bd3c7),
  (0x9362f446b2474d71a6c248, 0x1b58d184328cd7f98934c06bbe4f008b2839ae9eb22ccf549a27a0d1625f36872333e11908d804e6cec263595549be285c8d5bd64f093c8de168bc6b0a77be792b56e252375f39bc1fc896652935929facd628de68b55e2d8659bd3c7),
  (0x49b17a235923a6b8d36, 0x4bf48d583408b2833599674d70b766f1acecf882859b9e99b3b185165a6e69530934e9839a4cbf8d1653a46d2c31239eb855b91d2adb766f07f227849e5e68b55e2d8659bd3c7),
  (0x117a235923b7c08d4, 0x1d66b09ceb04f53584fa29b27314d2f5c4a661846b2fd04530922e0134d707ea736aab5cd6e511d4c088e507669d30734f94f1a2ca75e34a522469092375389bc9961e6da1628c58546a0d44de36be6f5c100b4e166ab95622ccb76f35c4b7bc4170148d0e6fb795169e3ab56d258bd6f1092228e735bbcf1693c4676109bc2fe1a7140ed3691c27861223437a8d184959bd3c7),
  (0x2474d749e75bf, 0xc2b49a0c4124c96d17a4aa2488a3245620a33b0d41664e68b3272),
  (0x8bd09348d648e, 0xd12ade9ed5e78f449e127935b3d878b61934d4f511a67b3bdf3c9),
  (0x11ad1a024a78c92d9b386f534823f5e3a0ba46b1350dacd5c, 0x2d8849a62026e94e26c411809b53891d57a6f00581349cba3c0260d18564d56c50),
  (0x91e8d46ce1bd41744bc9ae9bc84ea68e, 0x94e1370860098e4c92489c04824849a626a360970d2534824919d),
  (0x11ac91e8d46ce1bd49ea69047ebc749740ba26a12f26ba6f2, 0x5b109ba53849a620026d4e26c41189a113491d57a8f013546c0b99a34f744e57b073451c23932511ba42448d0b824919d),
  (0x9348d648f69bbc677c2f1d, 0x9aa3605cd1e134268cbf83789ef4d6b3dab7a55ad5b3dc25d9821b50e2c9a42568d49285de03882e08e89715b6b9adca3486f7a33afa449233a8d285025a713b66a3715b265cd58a8f3795e993cb0491f491efbcc5767d60c3468e7a37902d7bcc608bd6f11b439188d84c468e1fb4796903cd36ea6b184f59a6ea5ac71fad5b4949665299bd3c7),
  (0x49a46b247b4dde33be1, 0xadb25c065ae6b4c09257ccd3664049a5e68bc05791e0054f1b3df9ac613c6f205a6f5a6959a6eabde63009246762f5bc4b58e3f46942812d389d6ada4b9bd3c7),
  (0x48f9bda352f7e0b625d1bc88e268e, 0x1c989c871c04d29c7363bc1375b111c9928924a1024d2da2793101bc996126d19c0488af26a4549349a8a6f5c108d40873494d234d9949e6da16d572ac),
  (0x4b4235a341e324b646a3e72f7ef7c25d1bc88e268f9ad12f89226f5, 0x1a234d9a8a6f544c4d2b6229b3b99bd89cc49a5b426e94e1299543de08c09a9702026d4e29a36aa3d83844d272e8f877f3470fda3cb481e6938d378dafbcd712b55cab0169c2cb56d2546a1493564a82b3584f9bd3c7),
  (0x46b69b8ad816cd5a69c5e8093224f, 0x844bc1bd9a5a3689aa5b44d261e),
  (0x12691ad1a024a67cb4dde339c146a3e7056d7bf78d9bc8d1f35a, 0x2b0131a2004c4264d23631341610934f8c92cd4897a3fa347070a3d88c2f3d88cd36e087bc139cde9960decfd826e77d3799f1123aaf51e12c04bd2f55ef502b564a82b3584e4cec0c3486f792cca516b1c7ef36d0b9bc6d7de6b895ef5bf00b4e1625c9832e735748dd21224685c46a14912d389d6ada4b9bd3c7),
  (0x24d235923d9f2d3778ce705e366f2, 0x2d8849a5b426e94e26a5c0809b5391ec1c22693973470fd9bcaf4d1e5a4048eabd269095bcd36e91e0d8f3593e446a1491a34f848dd2128cebe912342e09246766f1b5e8d285025a713be6b1999f1aa2d186708cd5e45e6b894da1c8c46c26225994a0ad3245aae558f7adf805a70b12e4c19739abb7bc417def9f045eb7896ada4b9bd3c7),
  (0x8d6f1925b2351ab06f3, 0x274c68cbf8),
  (0x24d8bd11ada6ef19, 0x4f95e30c7a6f13e66ab9565ef105f7be7c08d28508cd5e466f9798969c4f79ae255ab692c5eb7899ed868d163864686839234f6c9665299bd3c7),
  (0x8d69191252349a6f79d78d125637e4b6, 0x1238d244b09343329bc16ecd7352abbda0b9beb188cd6d6346050923136c91aa1349b4f31241ab56adc4b9bd3c7),
  (0x126c5e88d6d37, 0x1ad09214269188c248d19a466b0fda35b16b785fc9ae9412d74a5896a7d11bc2d178d35312dcb8def5bf0492be60ab723def246f7bda622f00d578c4ad5e68b55e2e7ce9162073486f789246759ed868d163864686839234f6c9665299bd3c7),
  (0x9362f446b, 0x1b16b5d2968de16892d0191e3558e8d66a97cd63335e02556adc4bbded3168d468b3e227de312b579a2d534619e3c5b0c91a57acd353e956b6f733db0d1a2c70c8d0d074675f49234f6c9665299bd3c7),
  (0x1a6e48e5ac9a3c493be1, 0x1a0f34d1b35acf635f967d6f4ab48d49f4d5ac5029a5ebb5586a04a66588d4ad403413a91e4c48d24fb06b897505c11d24d30ad735a60492a4369b48e234825dab151e8d80839ac613cdeb4d1b351b959a6eabde6302b64cb96b1c7f9bd3c7),
  (0x26f66b403524e573a255, 0x90035c28f01acc34d266599bd3c7)
]
private def learned65 : Array (Nat × Nat) := #[
  (0x117a23534dc91cf19, 0x2b51ab17e86b8900acd3ca81acbed2b143e48a3e529b273094cfb1735b94f1a4c412795e22e05d49e4c4093694dcef34acdeb822f39c4c292ab269b48e13c3090d283c4068b2949a29692549641665a68d29713599621b50ff11a83500b4e165ce6ae9ad35a9aae5597bc417def9f589198bc05234268ca50124451a33b0d5e6da168b32dd9bc6d7a2d3422f35c4ab56d258bd6f11a2b1388d89bf9bd3c7),
  (0x96868dbced6fc4928b5, 0x3c556b43f135d28424559322d4b777bda639bd3c7),
  (0x4b423534dc91cf18bce93ceb7e24b, 0xe34de0b7566c20b35c2343597b181acbecd194a048ac4146761aa2ccfb848cc5e68ac4edef698855b91d1a58499bd3c7),
  (0x23534dc91cf18bce92d09e75bf, 0xc35459593233a28c915ad22493ef),
  (0x4b48bd11a9a6e48e, 0x9f856f344b7bda6379e3d127849e5e68b55e2e7db9bd3c7),
  (0x46a48cb6726b6f1d25d02e8d74248, 0x284db00fc04641c37848480a28648dcc9428e67414962f11c8a25268fb0734bed34942323c3524d200a268e3d3236013a3cb480de57a64f2c1279a6dd1b3b098d64572b3926d),
  (0x12691a9a6e48f78ca4677c2f1d, 0x68d35f9679e681a08d49f4534bd79ad67b0949e0ab7a55a4920cb6ad04c24d2f351e157a48e09123c98911b4b0c48e7e46d27a046a4941ae25d41704744b8adb5cd6e50924675b351b8ad932e6ac547a3cb481e69b75358c27acd3752d638fd6ada4b9bd3c7),
  (0x9348d4d37247bc65233be1, 0xadb25c065ae6b4c09257ccd3664049a5e68bc05791e0054f1b3f39ac613c6f205a6f5a6959a6eabde63009246762f5bc4b58e3f46942812d389d6ada4b9bd3c7),
  (0x23534dc96d37b48cdefc5680b635a1b40974248, 0x1c739b1de09c95f88e483802662601450c8a3adf449a5b48f21db1494a681192dc9a95684d26a29bd70424d9478da890e268d1c39a5f6b4da7d4d25bac8f0d493693309ae266cd200a268e3d323601391ab7ade6da16d572ac),
  (0x69b923de328d4bdf8926b3a8f3, 0x1398a6c4f42532a83ac0eb94d0aa0d7a5a24d48a923515f4deb8211a8d8ed366409bc6d7de6b895aae5586b4d6a23a98102d38596ada4b9bd3c7),
  (0x179c23b12449f275a, 0x5423d8eedef1750756cf7),
  (0xbce1ad9ef824923b5674922250, 0x69023c8bd9e68c0e46b2d135e0eb9d64fdc9ecd9c4f2b2c79b685cde36bcd665899bd3c7),
  (0x34dde717bf05b1b408dc251, 0x28c1a6dc106d2ad89bd31001b4af49e65780b32d3),
  (0x69b923de328d4bdfbdf049359d, 0x55e923cfe11e27ec24919d23a981093cfe48da5866cebeb35a6b53c53610169c2cf36d0b9bc6d7de6b8956ada4b9bd3c7),
  (0xd3735a09266b6491, 0x1e80d725a06d209123517b11b4b0d1e5a40f34dba),
  (0x126c5e9a6ef19, 0x1b1d1a92508f0abd6ac547923cfee6b184f59b3fa1239fa92e4c18d9d7d66b32c405a70b2e73575ef5bf06b4d6a6ab9560ac8726f7882f3bcdb5def9fa234a14122d3e3378daf59d94b92d389ef35c4ab5ad9a5ab692bc536122f5bc402b2fa1248ceb3db0d1a2c70c8d0d072469f891a4fa89665299bd3c7),
  (0x25a11a91e6248, 0x6a49acaaa4d1c7a646adeb),
  (0x24d69b923cd1f79d279c6fc4928d5, 0x98501a8414498ccc4d055635960d346023d66c38cd1ad8b5bc2fe11acb4a33587f3782dd5ae94b1ad25c66b85324b4850468683a2cac98915ad224919d25994a12dcb8c2adc8f9bd3c7),
  (0x126b4dda3379d78d13cc49335f, 0x130a12621901aca1da31b586b2c1a8cd58c1340b888d65a39bed0525a94b1af0e56bbda94b5d2825ab7129b4b0408da5879bd3c7),
  (0x9362f4d37, 0x19989a0aacd1ad8b5bc2fe2d74a589691a04d2be412698501a8414d6583446b2d235a0abb46023da6c5f6b361c68cd61fcde0b766ba7fe8d33fe36960811b4b0c48e7fb1bc2d178d35312dcb8def5bf0156e475ab712def246f7bda622f00d527849e3c625691e07b979a2d578b9fe33db0d116564cd163862456b49a3160d1a1a0e24919d2469f892cca508d27d59bd3c7),
  (0x1e3179d45a1234d1e48e, 0x71a6f05bab361059ae94381acbec4911466b2f63def698855b91d19d86b9bd3c7),
  (0x34d96b02499ad34666be46d, 0x12d82395ef02cca64e683e35deff38cd6d63460e88da13ee6bf2cf35a9693c5b0c88da5879bd3c7),
  (0x9362f535f, 0x864d18dac126985466bfcc0d650f5df27735960d11ad0089a05c44b52965ae9412d5b8966b253f59ac5168b1c3234341c91a80268ca5046761a922b1049e12788b33ee1239fea3c0f72b79a2579e3d1def6989a2b1388d27d579a2d578b61934d50009665299bd3c7),
  (0x49b17a, 0x2fe2d74a596f0aac4b42e22683330934c280d420a6b2c1a2359691ad27dcda0574d1808f59b0e3346902233587f3782dd9aea01b458e191a1a0e48d40134652846f0b449158828cec3578d35322ccfb88da5864b72e37bd6fc56f34499ece4e2473fd0ab723ad5b896f79237bded31bcf1e893c24f1ef0acc8f03dcbcd16abc5b0c9a6a80068ac4e2349f5133b0309665299bd3c7),
  (0x935a6e48e34709216b3be1, 0x46122cf2c9725f88b45bd5cf3a056f33da6b5a14b9a00f45c123a34b3349e58246f2bd379a6dd4d6309eb34dd4f16da38bca022d6b6696b1c7f9bd3c7),
  (0x24d69b8920920b5b59ecefd1aa251, 0xc279ac123d6685591724a80b45052457150234c2c8e14848cec3538b44422ca4bcde17ce08b30112453511baca0498a124cec0c25994a3c5b68e2f28099bd3c7),
  (0x25a34dc490b5b36a4efd1aa4f327abdf449759d, 0x2f9cde0c7a46e6ac78c0e21bda3a633587e958b9769d43b4d716ad17a4aa4952592459e582d05591691919bd3c7),
  (0x126b4dc490b5b59e9b5277e8d527993d5efa24b, 0x2f604e4dfa73428913662011cad9404c2c44b8adb01710cae6b0e85e17c826eb6267b030134873808d80e24d30124c932822a4bd3388f28b2c4124592a0bcafb0de57a68b824779a6dd4d6309eb3680e4cec0c78b6d1c5e50108d804e6cec2635955491ab7ac9665299bd3c7),
  (0x12d091c24a, 0x61aa2cac9919d14648ad69),
  (0x126b4dc4962482482d677c08d5, 0x5449458e292b172f17ad10acd613cd716ae6b048e2512e145e92aa2e495092a4b20b32d32459e582d3859169bb57bc4277bda0413cacb09e022624f40678b6d1bcdb42e6f1b4f1794045ac71faceca5d6b5b346d266125a71391b009cd9d84c6b2aa92356f592cca52779b6b9bd3c7),
  (0xf182471a384908d4, 0x4441c5a908de17f0470e2f),
  (0x49ad372471a38490b59, 0x140adefa02892502491d8508f069d3470cb1b3b098d6555246adeb25994a234d02de2db47179404)
]
private def learned66 : Array (Nat × Nat) := #[
  (0x935a6e24b12423577c24f2, 0x24a848ae2a45c12391c290a6b184e716888459764d669ba8de17ceb58c452375943c628f449c2264b329478b6d1c5e5012335b4b9bd3c7),
  (0x6b4df0856916a08d, 0x9ea9cd45a4d7cbb9670e859bd3c7),
  (0x8bd92384966b43696f849e759d, 0x73d1bcd1468d05e4d7cc85334a2895f25f24a07413413c049a60208b40e459620922c9591682688d0b9a24c974b45b5b12b0fe61584775ac37534619c2335b4b9bd3c7),
  (0x49ad3724709211abbe1, 0x6af4e7a15a37873cb9f2fc68d18292e04ac9a09e04d2363126980ad696f41165d95bccf645a9e5a2cb105a6da6135ad0a68b69245e8fba6f5a6848b2545cd007def362496a52a8b8247acf719ad64ac96724db358c27acda0793cacb049e5764f140d78b6d1bcdb42e6f1b4f179404124a049b439188d804e6cec2635955491ab7ac9665299bd3c7),
  (0x34dc91c8d5128bdeeb3a8d0, 0x2ac0b45055ac62c8234c2d9ed0159bd3c7),
  (0x69b92391aa4f2128bdec11b59d, 0xa3d78c622c66b0fd6b119135d28345a96ea2cb0d519e8239bd3c7),
  (0x49ad3724709211aa4f2, 0x925122c950de57a68b32ec45c123bcd36ea6b184f59b412045980bde0c80498a124f633d127089933b031e2db4779ae3c8bca0209250249665299bd3c7),
  (0x49ad3712589211abbe0279d67517cb5b, 0xd108bd1c55ef109ca2d5122512e17bda0392549641665a66d266105a0ab12d4a548d804e6cec2635955491ab7ac9665293bcdb5279596093caede6da17378da78bca024d716ad2b172f9bd3c7),
  (0x935a6e48e1242356b3a48d, 0x5cd23404d1a2dad8b5941468c338466b0fe6b8b568bd25545a92b45e50104928126d0e462360139b3b098d6555246adeb25994a6f7d0409e28279bd3c7),
  (0x4b412422d5e34cf8, 0x63d8cd61f9bc2f9e6ba50646e6ac0459809bd87544980c04cec0c3676131acaaa48d5bd79bd3c7),
  (0x49ad3724709211ab59d, 0xd9e9af6e146699c17be5ead1829a25e14d93413c09a46c624d30125a94b022ca0d6ba50535cd10bde213e6fa405ef49daf78c5967ba0b45e9c4da6dc6ed16d6c78c622ad6232116a7968b2c41245a0ade6b8f0da1c8c46c0273676131acaaa48d5bd64b3294defa0813cacb049e5764f141379b685cde369e2f28099bd3c7),
  (0x935a6e24b124235677e4f35ad9b519f2f7d, 0x50216758844f2b2c12795dbcdb42e6f1b4f179404),
  (0x126b4dcda4b589ad893a37f17c, 0x720ae74c19a34ccc4b812b268171134af91a2ce262f085278b6d1c5e501096a52ab592b2),
  (0x24d69b9238d1c248, 0x98312e1e5d7380464d04f09ce694b45b6fe2b005b17b4198de168def109de34d4cf7b41867b0300934c041165d88b2c4124592a22e091cda53c159cdcf5ac9592ce49b66b184f59b417278a09cef36d77be820b5740c469a059b439188d804e6cec2635955491ab7ac99d818f16da38bca0234536604928124b3294),
  (0x49a24967ca2d77c24f2, 0x184f3592ecacd8f7822cc05ef064024c50927b19e893844c99d8184b329478b6d1de6b8f22f28099bd3c7),
  (0xcfd45aef842b408d, 0xc529cd4f52ce1d0a6be5dd9bd3c7),
  (0x49ad371249a80d3469667cb3f516bbe1, 0x27aa7358a535f32259c0a79acb0688d65fa08b41c4ac3f985611deb3584f35814d36960813c506c8da5879bd3c7),
  (0x45ec49269649bd674eb517c, 0x7142512e028b4820249ee48ea5ee094a474ac5e21c599b08e25859bd3c7),
  (0x117b1249a78d2ccf949ba2d77c159d, 0xc1a23597e9accb3811650735cd108bda0f13c0cf6f7884e4f63207bd276bde31656b119075800378b6d1de6b8f116a5bb9bd3c7),
  (0x126b4dc8d6249, 0x22624e9c113662013c30409e582408b2ec3690a6bcd36ea6b184f59b41fdefa0ea2cb4dd9f55586f061b367630a4d31348dd1d8cf733134a9849a74c1cd326066932fe34f94f1a2ca7404e5a846d2c326760612cca51e2db47179404),
  (0x126b4dc8d648e, 0x5068d18494247420),
  (0x49a692125234b7c359d, 0x9ed48d343c6f34517348b535f31f5af94992d064c920db69162af25c974345b5b02b08eeb586ea8bca02246230a335b4b9bd3c7),
  (0x49a48f9ada3522fa68e, 0xcb24908612e2b6d26989a26e4605cd6921a4a690de17f0d1652c78b6d1c5e501049233a8d0d0725994a1bcaf4de69b759bd3c7),
  (0x12691ac495be146a4e71b388f367c9a3d1acf7d, 0x17cc2f015e2492273c684d526989b35acf625d98223605ce379c7a692b00ade956aef01c49715b73bce3549c3623568759735874d3a9ec47b46b923b0a09665299bd3c7),
  (0x24d235892b7c2d9c8be9a3c49ed19, 0xdb649078f48b2521364c411b02e691a9ed05c11d12e2b6e379a50b9ad2468d3919a437bc9665299bd3c7),
  (0x1a4b7c35a06ce093c9264ba, 0x131005c11d1361e3d734d0e91a9ed8de4dcc560f5d229bc19bd3c7),
  (0x24d69b91af7c224f, 0x64948d4f6ad69d02379abd5bccf69cf42b4d6b42973e5f8b9aadb25ca131241b6d22c55ed1742559c93692d4a55b351b8ad932e5ac9591a3508e2f47dd7bcd89acf719bc5b68e2f28088d22119ac613d66d0891a1a0e24919d3486f792cca5091a8439bd3c7),
  (0x935a6fbe19adbc7049cd19, 0xbe42690958bc05789715b71bcd285cd6923469c8e2f47dd7bcd89acf719bc5b68e2f28099bd3c7),
  (0x126b4dc8d7be1, 0x19252353dab5a7408de6af56f33da73d0ad35ad0a5cf97e2e6ab6c9702564906db2691b1a458abda6dc6ed17428126a13bc69a99ef68488d4292346a11b3dc6c091d8508f069d8bd1f7366a370d1c3f77bcd8925a94aab64cba7340be8f2d20acf719a3488456b2564b3926d79a6dd4d6309eb36844f16da38bca021a437bd19d7d224919d46868392350849665299bd3c7),
  (0x126b4dc8d668e, 0xa44270d1e0130758934b6809115e4d494446a31f02d0559ab254159ac272694064d6508e6f5af0f1863d38b44409b91822f456ad366523785fc13c044d1a50a024ea6a25a94a92ecc1091d85119adac5ac6b62ef31a11e0d3ad1873268b29633f9780d1c32cf16da38bca021b3b098d6555246adeb123a10233afa449233a8d0d07246a1092cca537be8539bd3c7),
  (0x49ad37235d6756b719d, 0x8bc25e97ac5714f97bd40b9be9017bc11823da35c91d8508f069d3470fda3cb482bbda94f34c589ae61fbc5b68ef35c78914de03486f792cca50920db691678646a14912d4a54d1a8551794046ac950092467491a8439bd3c7),
  (0x24d69b91aeb3ab5b, 0x1a2135c29bbde21392f4bd5ef49dabdea052695f23de08c337d6302f014947b46bbc6258091d8508f069d3471610934b689a85ce9188c28cda1589a2654920db717a1ba48b3c32350a481682ac4b52952676063c5b68ef35c791794043486f792cca5049233a48d421defa149a350a9ab25419bd3c7)
]
private def learned67 : Array (Nat × Nat) := #[
  (0x25a11ade348f2, 0x3161e69a4135cc3f4790fdc6691f8d1c6259bd3c7),
  (0x126b4dc8d6b5a, 0x25ea4bc8bc5ef6e145714fa6bdb3d19a8c248c0c992d4a5abbda94b5d2829ae6885ef109f37d202f7a4ed7bc62cb3dc6c091d8508f142d24836da458abe2f4e52d16d6c78c622de6b8f22f2808914de03486f7a33afa449233a8d0d07246a1092cca537be8539bd3c7),
  (0x9291a44b6bdfa46637eb9e, 0xa1348d19a1241ab5a35c82b56d5d),
  (0x49a46b125234b7c04b69add679a7717c, 0x7b549c580246a84cd2589a49006c49a06592e4c1973a85f39cd922495f3677b71e3785a29161ba1784295efab01e341357bc3ee78b6d1c5e5010d21bde4b3294),
  (0x126b4dc8d6f7d, 0x3a34d6b55cdecd58734289ade58391baf9c8e56cb15ac6c37823000b8865e29b3a26e10c1785f3124832d26989a692b0025c56da4e1b11735874247420defa14811b4a8d1a8546f2bd31795f64e6b779a71334cf71b04675f4a3da35c91d8508f069d3470fda3cb481e69b75358c27acda162d650b9e2db4717940425994a092467491a8439bd3c7),
  (0x935a6e46b, 0x3d725c9831241b6d7380469162af9ce694b45b6fe2b005b7bc4277bda18c5ed0c1a7133559cdcf59c936cd6309eb368584b52955aca176f7d0a51a1a0e24919d246a10a453780d21bde4b3294),
  (0x4d02356f84eb468e, 0x31499f4a7939a9ea1269952ce20526be62806928b45961aa33a940d1589d9bd3c7),
  (0x1a6fbe1ace892cd6a8b4, 0x13b27353d4b384729af1e401acbed17e4ae48ac410ac23ba34b09091a33a4f0a3d78c622ad61baa335b4b9bd3c7),
  (0x34dcd1bbe1aceb460d1e24b, 0x6294e6a7a967102935f314459a1a33e82c4d65a5a8d0b9a2468ce9d61c3119d7dd9bd3c7),
  (0x1be10ad22d0d6a06d, 0x9ea9cd2764d7cb956708e59bd3c7),
  (0x126b4df7c359d, 0x1ff9a3547d1bcd145cd22d4d7cc7d6be5264b429a2682780934c280d686c6b2c1a2359691ad0439a3011e8d0d07459593123228c915ad22494354675f71a350ccda15f246d2c31239fea3c11f89e147a4b92e868b6b63c631142b08ee75870c5ac375133b03096652917940434562711a50ca335b4b9bd3c7),
  (0x3c608d5be19adc5f51a824b, 0x293493ec1ae25d44d1a9c934c2b127089ae6b49004e5a8492a43278612345ae6848cc5e48d19d2796093cd36e8d194a08cec3545998a9a2b1391a1bd59bd3c7),
  (0x126b4df7c2d19, 0x4c409b0d2824cb7d78d0150a3867d1e27fa2472c323660813c044c49e5786d27a005999793484acd712ea0b823a25c56dc6f34a1735a48d1a72325994a11a50c91e5a404f2c1279a6dd366a3715b265cb592b28bd1f75ef3626b3dc67358c27acda1bbc5b68e2f28099bd3c7),
  (0x126b4df7c2f1d, 0xd284f011326c988093caf04986c60b332f26909582e08e89715b6b9adca78b6d1c5e50109e5824f34dba6cd46e2b64cb96b2565358c27acda1bb4db8dda2e8739bd3c7),
  (0xdf0d681e388f2, 0x4dcc563732378054f14d22),
  (0x935a6fbe1, 0x42b4e7b57973e5f91bc7fe25c095b468c149a46c64d04f01269852d699e00d65c86b52c4ade67b1acb06a6b5a1446b2d05cd4ba9ae1e80da54604f0113236961893a9a848e7fa48ec28478a1dbc6d0e9a6dc6ed17439124a1c23437a91a412e68ca508bd1f7233b0d6f79b124b529545998ad67b8cd6b2564b3926d9ac613d66d0dc966528f16da38bca021a2b1388d28659bd3c7),
  (0x117bace892c492474af0a56a73a519, 0x48211d1140eb036e75c89703a92d1ce12249295139bd3c7),
  (0x22f759d39b81a9232253, 0x36e758a8403a38b9a44b000e65bf9bd3c7),
  (0x24d69bd67449668e, 0x2050eb036eb38c5203a92d4e6d0f492951251638a128a1f24587962f5a217bc42767d29e3deb10849a654958795aef6372cea6719ee3dc06928b34a989cd74a1116586a8cea5026760612cca522f280868ac4e9de6daef7d0f092233e4732d739a2851b50a308d89be48d19d6ac95009198bc8d28659bd3c7),
  (0x117b69b9a36b3a24b39b9a3d2b517c, 0x151251638a24a92d09450f80e836e06928b3ac54222cb104d2087648b2564685cd22d17b5a2dad8b58a9a35a4b8a34b09122c3ca4f0a1178b6d1923467492233f9bd3c7),
  (0x68ddf033e62fa8b5, 0x84ef7ac42bde6882cea6726ba5093bcdb5),
  (0xd372471a3e2fb7bf, 0x91c46911a34db8226b9a2137ad78),
  (0x126b4deb3a24b, 0x44c49e55e4f0c243476a4a34a5c4d66588068b2935a54d02d05596b18b2f784ed7bd213def510a2f68808f03384ac3ca923a4799ed0146941e24675f71a350fce68a146d428c46a0d411b137c91a33af16da3bcd71e45e5010d1589c469432defa1e355b725ab25419bd3c7),
  (0x24d23556751a517c, 0xeb9d62410d7a5a251638a23560d0944b84d665884753020599699ad2a681682acb58d6c1239feb459ca49e14228f09ac25994a3c5b68e2f28099bd3c7),
  (0x24d69bd676f7e249, 0x229cf7b64d7be5eb19a08f25e14db460a6b37d2024d23632682783de316449a614b58a9a0359439ad4b10d65c6c46b2d135e1cab3dc6ccda599e46d2c32676063c5b68ef35c7917940469b7044deb5e167a5024b52965ae9414d73440920db69162af68b6dfc5ed1108d28648d0d07246a0492cca504928879bd3c7),
  (0x5e72bc069935b4578de4b5a, 0x53ecdf2bcc6698f52f0a8ef18c45),
  (0x126b4deb3b7bf, 0x29f46698f737caf2f189444bc3d693c044cda956824f2bc26a96d02ccb4c1682acb594463785f391b9ab0dec3aa24c06067b6fc3de9f26f7d08246c0278ae6cd9b3b0991ec11af14d2235a4361acaaa51e27fa6967e32356f5891d11496a52c4f2c12aef6a52d74a09e698b135cd102676063c5b68ef35c791794046ac95045ed1111a1a0e48d409124a2192cca508d28659bd3c7),
  (0x4b44683dec8dcb5a, 0x47e478614466b0fc91e36135d1b367b62cbc6311499d8199bd3c7),
  (0x78c4efc494f7d124a350d68490, 0x12d135e3c29b4b0408d5834d3a9ec278089a3da35c49d4d446d2c3),
  (0x126b4deb3a249, 0xc3f8cd23f4d70e55e302b84f01133ac0eb893caf4d7a5a206cad823571b1b4b6b8920db691689d478614123d124d9d84c6b32c423a981234a140d695340b415625a94aad651208da586f16da39de6daa33afa491a81224944325994a3de13b5ef484f7bd447defa1e5e6b8f22f28099bd3c7),
  (0x935a6f59d, 0x46013748d1bc2f9c4d96b446e02801331300a08c8521c484d258925e97aaf7a81737dbcb39adde69c079b4eab1849a5b40464b736933082d055896a52ab58c4578c23f466b6b1a303644d4ab436872309a34708d804e2b21c9367613245a27451c33e6d47ad59d11b1acaaa51e27fa6967e334802891ab7ac48e89497836b4bd4ffdef511dab25404b329401597d3c5b68ef35c79179404234a194ef36d77be8799bd3c7),
  (0x935a6e24b, 0x48001acc28d70fb069202912628489a3539735a48934c2b8bd508893844c04e5a8d16b9a24952193c309048cc5e48d19d26760612cca51e2db471794042796093cd36e91a1bd48d2097346528233b0d516662a68ac4e234a194d6309eb368979bd3c7)
]
private def learned68 : Array (Nat × Nat) := #[
  (0x49ad375ac093a37f17c, 0xe415ce98334699989702564d02e22695f23459ca45e10a4f16da38bca0212d4a556b25648d0dea46904b9a3294119d86a8b331534562711a50ca6b184f59b44b),
  (0x126b4dc4937bf, 0x98312e1e5d7380464d04f09ce694b45b6fe2b005b17b44d8de168bc69a99ef5bf0cf60601269852d5b5a80d65c86b52c435960d11acb40d70f406d2ccf278668133b030966528f16da38bca0234536637be878b3926dace6e7cd6309eb3689646d2c3),
  (0x126b4ddefa06c, 0x459cd6b55d2681975bcb0747b46b92496962b58d848ec2801710cbc536751e033e2f0be41475be93484ac9715b6b9ac3a67b030012380849a6144cec0c78b6d1c5e50137be8788f2d201795f63cd36ea6b184f59b44b246a0489251309665299bd3c7),
  (0x935a6e249, 0x4fec91e8926b32e4035a27bde909ef7a89cf16da38bca024ef36d77be8788d2097346528233b0d516662a68ac4e234a194d6309eb3689624944c),
  (0x49ad37, 0x260c4b82895ce6d11cd1199a7558d35ad574bd4ff9b4a782b7960f7bc02d23601391c99d22b58d9158dcc36761345ea6b051c33ef14d22359554a3c4ff4d2cfc646adeb123a2823cb482b39b9ef34dba9ac613d66d12e779b6bbdf43c234a1912cca51e2db47179404),
  (0x8bd8924d1b59d125c5f19fa6b5, 0x8143ac0dbace31480ea4b539b43d24a5449458e284a287d5dec6e034945cd74a1116588248b2564ac3caa2d17b48e65ae6944a25ac54d1cd4b14d6a5884f0a1178b6d1a45879492233f9bd3c7),
  (0x11a91a66b4, 0xa5046761a9a334b516527468ac4e),
  (0x93449268dace892cd6b17c, 0x14f049a520cfb4522680f1933b030966528d16b279ac94fb4d51462f28099bd3c7),
  (0x49a249bdf91aab3a24b, 0x19e93c31049ec64048b2fb7bc46c81aca1d9ee3668b32849ae68845ed150d668a68d0b9a2468ce933b030966528f16da3bcd71e11b4b0cd1589cd16b279ac94fb4d51462f28099bd3c7),
  (0x124d675a308d29af92db3826b5, 0x97c91f2de8fbcf4d15c53e9ef6c9c66823da305344d04f01269852d62a680d650f5df27735a96234535fd67a5039bd3c7),
  (0x124cd7cd815e1, 0x96c11caf781665327341f1),
  (0x49a249df05efc8d559d, 0x666126948934236c1665a647530205a0ab2d60439a3011f19a53eaefa2bb46966a2b95d67581d735e9689afcb3cd6a5a446a602359a2b46f0b4737d202f1a6a67bc46cbdeb7e096a52ccf71b35ae9414d734422f6888d14d7f46868392350244928aa6d0af968b593cd64a7c99d8184b329478b6d1de6b8f22f28088d2bd6269623b4d51448da5879bd3c7),
  (0x9248d535b125a35e37e4f3, 0x496c166652492c2bace235a4d1f61ab15a86b92d068d5b091ab0691a1a5a6b32e403597d922b104d2586e68ca5046761aa2ccc54d1589c48d19d),
  (0x126defe6b64f2, 0x132905995e567334049c226f16da38bca0213cb049e69a88d35451),
  (0x69b09277c15bf2354d6c9e624b, 0xb45e358531bd4599ad9ed23506a091a33ad56bff),
  (0x11aa249bdfcd6c96c48fbe0b46637e6b5, 0x94d9e707f08f0b68b9ce4169c1d7346999a738c024d02e2126985677b71d6adad406b2e4ace93c9ae4b04d6a588b3926d),
  (0x8bd89266b717c3601afa73e0b4, 0x1b8f9de82face2201ce1224e697bc51638a23996c0944b86f7d580f16da3),
  (0x49a249df05efc8d517c, 0xdc7cef424d674ca41668bb39c3ae68d15d1b41f85a7135c6bd2d135f9679ae4b408d4c046b345c8de168b459ca6f7d580f1a09a78b6d1c5e50111a57ac46d2c359c93692d4a556b256468ca5046761aa2ccc54d1589c8d0d07246a04892516c9e28b5358c27acda2c56f3839a6a8a24b3294),
  (0x2f7f35b68bc5f49746b5, 0x13c09a0f2e24d30a8ac01681acb92b3a4f2d16dbf),
  (0x24d124ef82f7e46a, 0xbde23996c1cd110016665359c02d8ac29d9af4b44d725a046a602359a2f92e4c197380466d0af99ce694b45b6fe2f68bcd14d7f46868392350244928b64f145a59c936cd6309eb368b04b32944695eb34d51448da5875bce0e),
  (0x12689277c17bf, 0x4bf48d583408b2ec35996d93c516a6b184f59b41f49a626a2cb4dd9ee66269530934e9839a64c0cd265fc68b29d234a301bc186c8dd1d846d2c326760612cca51e2db47179404),
  (0x1268925ef759d, 0x8f71a32fb916586a8cf4485ac0ab02d4b4c16652224c06067b46ccd64a7c99d8184b3294269623b4d51448da5879bd3c7),
  (0x24d124bdf51686b5, 0x16d091a81247888912497d9e6a8e0915882d381f75cd61d13c044d9ec0c024e5091269854e693240d65c86b92c126760612cca51e2db468d2bd669aa28ace49b66b184f59b4627bc276de6b8f22f28099bd3c7),
  (0x24d1249ad173a6bb, 0x44c49c64e4f0c1a13558d91acb41e2db471794042796093cd3511a6a8a20272d4),
  (0x1268925efa46a, 0x609ce2d10e697bc6bd2d123996c11a980816407448c1a89cd0fba352b51a7135c6b94646ac03dae6b0e99ece6c6cec26359a319a3294119d86a8b3315345627234af59aad7fed35451236961ace49b66b184f59b4627bc276de6b8f22f28099bd3c7),
  (0x934492f7d, 0x44c9e183424e50923597e8934c041165d86b32db45969b9a64c0cd1653a4694659ac613d66d189ef09db79ae3c37830d91ba3b08da5864cec0c25994a3c5b68e2f28099bd3c7),
  (0x24d12491aab3b7bf, 0x341d1a288848d4098bd6cf89251577be8c24b3294),
  (0x68ddf09d699fa8b5, 0xc529cd4f52ce20526be6299bd3c7),
  (0x4b434693cf7c275a0ad2340d6a48e, 0x25f606b436245620a2cd1a19f4162249409),
  (0x49a68d68c13cf7c2b5a3ad05691a06b5, 0x3ff346a8fa379a28b9a45a9af98fad7ca4c9685344d04f012698501ad0d916564cd1808f2456b4a34341c49233a48d46925994a466b6949725d19bd3c7),
  (0x12689248d559d, 0x21c6b52d268c04791ab0691a1a5a6b346a4675f71a350cc2b08ee75870c5ac375466b6977bc84f7bd46727819e9b42be49ec640d16b277bca314d64a7c99d8184b329478b6d1de6b8f22f2808d35451236961bded198d1589d9bd3c7),
  (0x12689266b77bf, 0x169a6bf2cf39a5ef11ab0688e65b06b32b9059994567b6249e28b5bdf461)
]
private def learned69 : Array (Nat × Nat) := #[
  (0x9277c26b5ad0134da2f1bf, 0x129a23c5661e7cc8e2b137335ed14),
  (0x12689248d46b5, 0x259879a0369ad67b01e4bdab78cf04b8a3e5ad182b469ffa37a8dad14d7f46868393413c091a812d16d2412497d8934c297352eb59f2b90359721ae4b04d6a5884b329425a94aad64acb7bc84f17a3ee24562093c0cf49ed2f37bd46c7bda333c5b68e2f28088b33159ac613d66d1acd1589d9bd3c7),
  (0x124cd6cd815a1, 0x5ef11ccb60e6969a0b3328),
  (0x93449246a, 0x9e024d29126835e02cccbc8f26240b823a5cd2a0b469ffa37937359f46f8ac29d9b42be5a2c3b079a68d69c4d71afcb3cd725a0d14d7f23560d23434b4d668dc4f033d9cd02f93da5e62f47ddbde427bdea361a3294119d86a8b331559c936cd6309eb368d668ac4e78b6d1c5e50111a57ac4d2c4769aa2891b4b0def68cd9bd3c7),
  (0x934493be0, 0x109ef7a8c2f7b466),
  (0x1249a80d2c8b567eef849e759d, 0x13d539ac529af9912ce053cd6583446b2fd045a0e2561fcc2b08ef9bd3c7),
  (0x49a249, 0x25fa46ac1a0459761accb6e6b184f59b472278a0def7d1c59f55586cec6145969b9a54c24d326066932fe34f94f1a2ca748d28e0cf650d7bda331bc186c8dd1d846d2c326760612cca51e2db47179404),
  (0x9366b446a, 0x4a66bbca7c0b3291cdf2bc89301812f0364cf68d968c6d64d730fdef015115cd9b8cd23f23d8235e29a448f13fd34b3f1933b031e2db4779ae3c8bca02134b11cda1c8c46c0273676131acaaa48d5bd624747325994a3c6306da6a8a39bd3c7),
  (0x56751a624b45b25689a6d1b, 0x125905a0ab12503a16b02699bd3c7),
  (0x125cd7d1815e1, 0x615924c96d2693e00b3299),
  (0x24dacecd7f38268d, 0x94882ccb4c4989e00b4156268a3aad604d1a30ce119a53eaefa3b45718312b172e8bf25745e92aa2d07149156d64d2c4768a6e69b439188d804e6cec2635955491ab7ac48e8e6249409246683a3414b0d186784694744695eb345ac9e6b253ed354518bca0212cca516ba5059bd3c7),
  (0x126d6766bef7a, 0x92e12718d53be64115c53e9af6cf46699c1a305344d04f0126980ad62322bbe4f008b28345a96ea2cb4dcd168ef9be901378653bc5b68ef35c78d14dcd36872311b009cd9d84c6b2aa92356f5891d1cc49281248cd074682961a30cf08d28e88d2bd668b593cd64a7da6a8a317940425994a12d4a596ba5059bd3c7),
  (0x9366b4cf8, 0x186a8cf1b0459a0b091d1cc91d8508f142d234a3a3c6306da6a8a24b3294),
  (0x9377c159d, 0x6885ef109e6ba8f0f7a4ed7bc46cb3dd1e62f4e26d16b279ac94fde6b8f22f2808d3545136872311b009cd9d84c6b2aa92356f5891d1cc9665299bd3c7),
  (0x49b35b8bec569efb7bf, 0x129112603002ccca59edbf159c02d26760612cca509a588ed35451),
  (0x126d670d339c1adfbdf52facf9, 0x4bd57bcd984bc94726a1f04e687ddab4ae024d29169c4789b50e2c1664e64b8adb6ac03dcd6a55d735874d56bff2696239b4b131a6a8a246c0273676131acaaa48d5bd64b3294123a39ace49b66b184f9bd3c7),
  (0x9377c046a, 0x2b44de17cef1abf99cd01d11b9ab1a725600b329137b0ea89301819ee8f897a9ffbdea3dbdeccc2339b38f1847e8cd2b456f2c1f37c12915ac6c8ac6e645ea6b11ec11af14d224789fe9a59f8c99d818f16da38bca02134b11da6a8a26cec2635955491ab7ac48e8e64b329459c936cd6309eb368f59bd3c7),
  (0x9377c11bf8be123416824b, 0x3ae69c478ce70d8897260d9dedc75ce720d672f3127060cd1a8d149a615a341e009264b68bf25745e92aa2e4950da5899358c27acda3d1a30cf08d28fa8d2bd669aa28defab01e2db4717940468b3899b439188d804e6cec2635955491ab7ac48e8e64b3294),
  (0x9377c17bf7be45f097824a, 0x4f6ce47d92f4bd73be64ebdea48ace235b5ea769ab12508d634346c12e12e4c19b34254b9d42f68d468b569edd1a1a0e48d40925a94aad64aca6b184e8d524834619e234af59a6a8a2d782b468c33846695a22b5b715bce0e68a6e6d66d1e8da1c8c46c0273676131acaaa48d5bd62474738de168bc69a995ad8d6af6bc22577225efab01e2db4717940448b0dd1a437bc8d28fa4b3294),
  (0x49bbe0bdfbdf22f868d, 0x23c5a7075c4b93069ce424ae739073bdb8ed1a8d1ace994a341e001668fc8b9254124a3f92ecc117798d0cfe5e046761aa2cca289156d66d2c4c59c936cd6309eb368f468c33c234a3ea34af59a6a8a31bc2d178d3535efab01e2db4717940468b3899b439188d804e6cec2635955491ab7ac48e8e64b3294),
  (0x126c6fe73cd1d, 0x98312e23c5739c82d383ae36962634d51448d804e6cec2635955491ab7ac966528247473),
  (0x24ddf05efdef917c, 0x199849a602d1b4819ce2ee9340b8b3bdb8eb56ddaace93d022cbb116a5ba8b2d37345a403459c4cde056b7beac036872311b009cd9d84c6b2aa92356f5891d1cc966528b3926d25a94aad64aca6b184f59b47a8de168bc69a99e2db47179404),
  (0x68bcd6c8d77bf8bea34c49668d, 0x615924c96d2697980b3329ace016c5611ed17a4aa8b865b2455b5ae7008e739a52b3926d),
  (0x24d9ad892d26f59f, 0x24aa48b24a45e5e622cc9e9e2db471794043795e9bcd3511a6a8a2247473),
  (0x126ef82f7f17d, 0x25d808b30145969b89313c0de1c2e4d079778a6e645600b6b3a908934c4d3491f79a2d20c49281248cd0725c98323414b1738046d16dbf9ce694b453734da1c8c46c0273676131acaaa48d5bd624747359c936cd6309eb368f468c33c234a3e92cca511a57acd35451),
  (0x9377c17bf, 0x14827bd31145ed215e2db47179404),
  (0x9377c068d, 0xc19269856938b0c24992da2f49541640742494099cd0fb92324a1a711e24b8adb6ac03dae6b0e99ecf4e8cec35459945122adacda589846c0273676131acaaa48d5bd624747359c936cd6309eb368f48d524834619e11a51f49665288d2bd669aa28bde909ef7a90d9bd3c7),
  (0x9377c08b5, 0x23c49715b6d381f75cd61d33d818049a60339a243045976133b030da5898d354512360139b3b098d6555246adeb25994a091d1cd6724db358c27acda3d3de909ef7a90d9bd3c7),
  (0x49bbe0, 0x44c49e5784f13da05993992324a2b7960e4b8adb8ad63635601ee6b52aeb9ac3a78a70bb3d9e9cde1a6e8cec35459a441a2d21def484f7bd48634619e23549208d28fb59b47a25994a3c5b68e2f28088d2bd62796093cd3511a6a8a39bd3c7),
  (0x49b35a, 0x503c49281248cd074682961a30cf09e147a46947468b593bc6306eb3584f1794044695eb34d5144da1c8c46c0273676131acaaa48d5bd624747325994a466b6977be9139bd3c7),
  (0x9355b37bf, 0xc2b49a1d6924c96d17e4ae249409246032235a768d1867848b24a2349fe82ccca11665748f09ac6bd2ccd67b6256ad8c117ad9f25994a3c5b68e2f28088d2bd63795e9bcd3511a6a8a2247473defa4492d4a556b256535948a),
  (0x1269a384968ba4ce093ab40d18, 0x498c1704744980bc5cd0ccb468e7a37937315847b26827823414b1a29b9a6d0e462360139b3b098d6555246adeb123a3992cca537be9139bd3c7)
]
private def learned70 : Array (Nat × Nat) := #[
  (0x9362fad19, 0x8f125c56db4e0761735a486d2c4c69aa2891b009cd9d84c6b2aa92356f592cca5048e8e739a05f59c936cd6522b7be9139bd3c7),
  (0x49af7c125a2e91800b4, 0x75a934c2bacfa46124c96c49a5224d2c479aca451a30cf08d27fa8f008d47b3e5891d1cc9665288d2bd669aa28b45d2362f47dd7bd48b56b635abdaf0895dc88f16da38bca022668c877be9139bd3c7),
  (0x126bdf091a24b, 0x665a34e4c4d12905cd11d46f26e449a9180b932facf99402cd23a2b08f699a32145f92ba2e4951a29b9a6d0e462360139b3b098d6555246adebdefa44cd652291a0a58d1748d8bd1f71a30cf08d27fa8f008d47b3e5def522d5ad8d6af6bc22577223c5b68e2f280824747325994a234af59a6a8a39bd3c7),
  (0x935ef84ba, 0x73d1bc9b968d51f4561e5da29b9a6d0e462360139b3b098d6555246adebacf95d2e6803d17263dbdf4892682780934c041165d88b2c41245a478925024919a0e8d052c34619e11a4ff51e011a8f67cb123a39a34af59a6a8a24b329427819e93da5e66b2914d1748d8bd1f75ef522d5ad8d6af6bc22577223c5b68e2f28099bd3c7),
  (0x49af7c, 0x182ad69d01a3473d5bccf68de6af4d6cc7273d0ac99a2f55cf97e0264bcc9729204d04f0126980822cbb116588248b48f124a04923341d1a0a58d1748d34619e11a4ff49e067a8f008d27b4bca3d9f2e2f47dd7bd48b56b635abdaf0895dc88f16da38bca02234af59a6a8a26d0e462360139b3b098d6555246adeb123a3992cca537be912b3926d25a94aad64aca6b29159bd3c7),
  (0x49acf9, 0x15b64b88f15cd61d34e07dcda5898d354512360139b3b098d6555246adeb25994a091d1ce7340beb3926d9aca456f7d225ef69239bd3c7),
  (0x24d, 0x1373158dcc8de3e73c5385cde17cef1abf9acf99411b9ab1a725600b329137b0ea89301819ee92539a05f59c936cd6522b7be9126cec2635955491ab7ac48e8e64d2c4769aa28933b0309665299bd3c7),
  (0x24f, 0x1c3624b493),
  (0xadc, 0x1b4024b493),
  (0xada, 0x1ba024b493),
  (0xad8, 0x1c3c24b493),
  (0xdf01a349688b5, 0x85278b78ec5ed10516a5ba2f0d6b67b030133b03049a92824b493),
  (0x235094116824b, 0x9f6b4d30ca2f1b46f16113278620922816c91a33a24b493),
  (0x135abdf91a8968f18, 0x4da448d5be9788cb23551e1accb133bd72a6b4a9a05a0ab12d04a2bbda9579cdf65ac62cb4d23666b9a20f78890bcd71e13c044e2f50a42f6a3a8bc06ad673465ab254159ac27127284b3d818099d818f14d9d1786b5892d24f37a78e24d494),
  (0x1be09ad3df08d44b4, 0x14320282941474200a4a5351e43b737ae0869b4faa4d9478da4cc2692dd635c1d981282948d804e8f13fd34802891ab7ac9727ea2473fa79b6859b3afacd665888d28509bc6d7ae68f305664d86b4d6a05a70b12d384ef35c4ab5ad9a48b5150ad32456ada4ad34c328bc6d1bc5d26891a812249499459a4c3c5367449ca12290dbc1786b5933b032b3584f7bc427345627092d24f37a78e24d494),
  (0x37c159d23512d56b024b, 0x14528bc16ac5ed106f3592f35d284459a4cb3d81819f16b6cfa53c127284933b4fc92656ab5a1f849a95b9ac99e5168d4646aadf24502d89198beb7941a68ac4e78b69289352504969279bd3c7),
  (0xdf056748d4f1a78c12362f88d1, 0x91251638a39c44b89450fa2f05ab39ac5248b092de6b25d9f4a78cf817d2676b92ce2051f352824732d73ae9801d6238233587eb5a7c61231f09cd4b580d25164753179ae94322d4b74d197dc8b2c35ade5069a2b13b37a78e24d494),
  (0x37c159d246c5f11a08b58bda34e33ccfc, 0x46a58b249a2c1a24ab261eb189c212a94636f182496100628ad1146d3920a309c95b692a24b493),
  (0x6f82b3a46a5ad3c6237e48d8be123def48b5, 0x9264b08032ac9878a310884aa5180292e61455e3a2c107d62db68cfb49e8ce6f60a41e273bd1408d072948b5425e73505a2dad86905a18bc16a9242746f3592e4d066667c144346b62cead9eef9a9415ae1949d6238233587f5dec6e5ad3e311d4c5e6be63135d28645a96ed6f2834d1589c8cf49d78c622892d24c49a9299bd3c7),
  (0x25ac6fd16824935ba34af3b35e, 0x33313414a9a35b167781a35ae4ae1d74c008e9436b361c668c047cde0b7633587e756d3b23b971055b91c49a9299bd3c7),
  (0x25aad696b11bf8be123d168249, 0x10c9a31b584d041b8cd58c11d4c0337da0a75c95caef93bad74a0a6ba940756d3bbcd16ac5e35b1a2ce528d0d3223996b9cd4b14d695886b2be023556f89aae85e3188a2f085278b692893525337a78e24b493),
  (0xace9ad409117b3590a4ce3202b, 0xc0c0552cd2ac50801aabf08e08719bd3c7),
  (0xdf056762f88d03489ad4090b5e8bd9ac852628e, 0x16ba8fa8827de7009c5d2899f44e4028422),
  (0x1be0ace92d62f88d058c9a44d266b50241d696bd17b, 0x303156124c0aa5524b08031296b98a3528c520f128d072948b5421ac0df5a2dad85352685ac09412d49a737a78e24b493),
  (0x37c159d7be11a896b17c, 0xe32cdabde6f05ba556dedbcd16ac5e52916b82135dec6e3ac470011cb1a6ba5126b52c423a03f9acb5248e58ce6900513471e991ab7ac48e942b1646a4586f822cd27def18b248c8a367b0c8233d2745e10a48f09ac29a9343c631156b02511bc2d178d3533c5b494915ad224949c5ab70992d49a6f7884f9bd3c7),
  (0x2354d7d1e6248, 0x6a49acca24d1c7a646adeb),
  (0x59fd7809a79c11249ad5a2f19d, 0x12f923e5bd1f79e9a2b8a7d3ded93),
  (0x56748d4b589afd7804a84d3247c67def579c, 0xb703ef97c9d6236c8f84a6d1808f8cda5391d4c01a29afe75c95c4686991ad2b10d657c047296423556f89aae8448e94c2f0a3a4780468bda24337d2028f60a878b692acf4a056ba50424b493),
  (0xdf04d69ef846a, 0x12c8472d32123a532340e191e07b9178e3cbcda543de31663391f248c8a367b0c8677ae5519d86a4d04f0129953577c9d9166508d16dbf9ae68845ed294492938f16d2578c622ad5b84d6b02504b526929a93412cd26cd1589d59cd19acd613def109f37a78e24d494),
  (0x2b3a5378bd9b4d63226f, 0x1818ab09260552a9258426894b40737a78e24b493),
  (0x56762f85375ad45ecd1c8b4, 0xbda9161ba45a01c1a434d404c5c626d4aa1344839b386b962c8d468adb346761aa2c37c0da0e26d16d6c),
  (0x56762f626b4ad00a48e6719, 0x60602a5d79562840d297899bd3c7)
]
private def learned71 : Array (Nat × Nat) := #[
  (0x2b3b17c29b89222f66d33462568094b19, 0x60602a2691562c380a5a8e4906cd13812f1c5d2b08e04169161ba2360138098b8cd205a06ced46136a5522c00204d18679bd3c7),
  (0x1be0acec5f05e62488bda2d4d1824a, 0x45536763089b3404d254a42532a912a3168151818ab0b3eb783a945b518bef215d6f557ccfadb458ba56de735055f48680492989ae943256207c9286f48aed832495f3122b5a4a6a4d06d071368b6b62d604a096a4d24b2d6b49a95b09a30cf37a78e24b493),
  (0x6f82b3a46b8be0bcc49117b, 0x9cd9d8c246cdab3491ec124cad449295c68b28a49a95b22cd2acd19c8a8d0729368389b45b5b0a6a4d0b5812825a93492cb5af37a78e24b493),
  (0x4b58bd0d602b08d0346b4604dab39, 0x114e6b3378),
  (0x46b8be12d48db17abcea2d0d1ad18, 0x9a81acca244a654c04b2859ae16ecde071966e96026a0101344839a339151a0e525352681ab68f855b91d19d86b9bd3c7),
  (0x11ae37e2f35ac11b6f3a8b43691a3c05335e, 0x2fb69b0aba34abc4d68212d344085ae6c5b4685d8da5a2626cd8f0250a5acd871a6f05bb5dec6e2596b5855b91f37a78e24b493),
  (0x11ae37e2f33482d61e3446dbcea2d0da468f, 0xdac68c364466ac604d9b1f9bed05025942d77c9da6ba9640265fd13468b12cb5af37a78e24b493),
  (0x46b8dfc5f05e64f33799a416b0f1a12445eaf3a8b4, 0x1cbc04c5c604a14b1362ae9b4a49566c38cd344089bc16e8954bca6ba4ed5ded0569b38766fac60ab8ad28b41c58cd6d62d7362da30e64d1a8d1134483a34afe0d1a9666d0a3b46852ab45d2c491914646c02712402d9b380d091588268ad3746761a92d49a4965ad646adeb0ab723955b7b737a78e24b493),
  (0x22f8f1abcea2d4d1848d, 0x8c129b95522e28d44a57b2b9a535167115ac68b3c0589e4b163d00134f922c3518d258c226cd52367224b3e359df352833782dd8cd61facdab0e6ba50c156e472ab6f6a4d4ad84d18679bd3c7),
  (0x8df92d6f3a8b7125b3ecda535e, 0x333346b62c9a042cb5cac54bc1e7257498092978cb36d6768c3384de0b7633587e956dbb24b932055b91c49a9299bd3c7),
  (0xdf056748d6f188dfc5f16b0248, 0x864d18dac26815dc66ac6092a4c19bed054ae978d77c9da6ba96cd1625f3686d591b009cd9d8c2cf8b5b3491ec133b4fc92656a248d69245a5a9a2ca2916a5ba9352b6459a5a255b6eef345ab1794af2785089bc0ad4d1da048f09ac78c622ad604a096a4d24b2d6b178429093525337a78e24b493),
  (0x6f82b3b7bf235bc6237f17c, 0x174d66dace956dbb9bc16ede68b566ba59ccf86b08bca0f9b3b18526989a8b2d373595f009b35359ee66269530934e9839a4cbf8d1653a26aba1123a5bad5b84c96a4d24b2d6b37815a8bc214b37a78e24b493),
  (0x11ad1a06d0237d7800982548cfe704d1a6d3, 0xa7d15cac18cd047b4535fd1a1c8a68c9071343978098b8da3094026cd01),
  (0x135a235bc626bed18bce22d19f24b5, 0x33846694f9a3026915c7074682961a334584d0bfa026d8f1362823453734da297268ed0245a0e2a3c0234d15a6e8f60a8cdf4809bc329e3391f2f78c5978c622e77ae556b02502532a6025942d77c9d896a4d2535268ace68cd66b09d6ba5046cec2635994491aa92c8d84c448c8a312402d922b1049e18324d04f046761a892d24f37a78e24d494),
  (0x9ad3df08d6f189afb462f388b4, 0x4ca89a345922c55e68c52c4686839a437bc96697448c8a312402db3d86409158828cec3527860c93413c049692624d494),
  (0x1be09ad3df1e3117b, 0x141f34e983891809c8d9b566d067068c074466b6792b138735f3204ef92e1274a3c965ad62f0a3a17b44866fa405ef18b26cec6167b0301a48f6099da7e694b0924995a1254980491ad2b588c849e26a2574bc491650c8b52dd49a95b22cd2eef35c78b3d2819ae68813413c1a2db7f17b4b88de168bc69a988d295359ac27bde213892d24c49a9299bd3c7),
  (0x6f334701304dc8b4, 0xe5e0262e31344839b386b8d15a6e8cec35),
  (0xdf04d69ef8f18, 0x259c6b2be034e98389aae8448c04e6cec612366d59a48f60926568248d6949e26a122ca1916697a26cd01129953012ca14a6a4d068ce452596b59b4097d1a070c6f07f217806ac5e52f167a502d16dbf9ae68845ed2e23785a2f1a6a6acd613def109c8d295224b493),
  (0x3562f7e46b78ca3408e226a, 0x34401301589a46c626e77d69b7041bca71a6f43b6f34d204790fd9a3ce5c04c426d34c3205a70b133b4f9e29b08f36d0b9bc6d7de6b894d21bde4b326925a709ad5b49449a9299bd3c7),
  (0x3562f7e46b78cae751a068d, 0x25384dcd1602672f37932c01282966f5c104b93e169b3291a334584d297e46e9093789f3234a14091914624805b2455b5891ca75a698640b4e1625993492d384de6da17378dafbcd712ad5b4944969279bd3c7),
  (0x2f7ed3745b12d816cb9d9bd93d4d18248, 0x4a700998544dcd162721c737932c01282966f5c104b93e169b329234a140e6c09a48c8a345c4cc892016c8dd21248b3cb259934a33b0d5e6da1668ccfd37869ba2ccb744969279bd3c7),
  (0x6f826b4f7c, 0x27b28d33d224613111ba3b0d3a60e69f29e236961891d304d169804f2b2c127284bcdb42d19d86a4ced3e9bc6d7ae68f311665ba0b4e1625a709de6b8956b5b348b4f1d5ab692b4d30c9e29b09178da378ba5f11a52a6f7884ed56dc96ac950566b09c49a9299bd3c7),
  (0x8d44b578d5e7049135f, 0x153e97857959c55fe6f94fa735be515cd9b8cd23f3c53488d665135df276478a5311ab7acd2cfc79bd3c7),
  (0x2b3a5372369a66bc2b1b479a5f637e291, 0x1ef96350046b0a562ae97915618184a975c0552a92580b6094b19737a78e24b493),
  (0x1be0ace91aa2fa8b425ade719f0248, 0x11e46ced791366ad11b158004cc4c028639147a621b41619a35b16b5c1090239631ad4b123785a26b2d494bd4ffbc692b91e08fcb188a5bde688466b0febbd8dd35d4c334b3f191ab7ad161be0268d1634652814d49a1e3188ab5812825a934a3d90c451918868e1392478d8233b0d737a78e24b493),
  (0x6f826b446a8bea2d096b79c, 0x12d535a5621cd4b5c8d55be2474c52396b913381819ed8b2f784ed7bda612d5b8fd6b02504b5269acd613892d24c49a9299bd3c7),
  (0x7bebc611a179d, 0xa72cf6df87bc2b35ef246e2f1c799bd3c7),
  (0x1be09ad11a9e308b4, 0x56f891cda48d54786b32c435a54d02d055896825097836b5ac62c93c044d2f53fef14d9d67b0300939426f7a9342f0d6b26760612cd319ef09db79b4c746761ab564a82b3584f17a6227bda61092d24f37a78e24d494),
  (0xdf04d688d4f18, 0x9730a2b444050c7228c8c447b2188a3d31119d7dc6967e33461f091ab7ac48e5aeb188fc8de16891cb5c92f53fed7a3fb47823f3c63114a6a4d0f1ad712670305ef344233587f5dec6e5ac46412cd261675338cf744139a96b4d74a1116a5ba8b34c88bd3114ef36d6b3584ef7b4c23456272b5d25c49a9299bd3c7),
  (0x6f81efaf19, 0xdf8bde20bb3db0d22f5bc4d16cfc),
  (0x1efaf1823592d56b48d0, 0x153e69690b4bc2bc809b63f37ca7c04b285aef93b2ce2afcd6651135cc3f9cd6f9457366c4d5a9b19a47e78a69109b23c91e1a046ced7934717e11b09884d1a2c8f64312464051a31e9d9ed8b2f784edbcda63bc6311737a78e24b493),
  (0x7bec5f516b7bf, 0x12b51246b4924b4fc91650c4ce0609ae68833db7e126a56c24d494)
]
private def learned72 : Array (Nat × Nat) := #[
  (0x2b3a93734612356366d1, 0x261e55868912a52922c3518d258c2268c33),
  (0x159d7bebc608d64b5, 0x4458344ac5924cab0c0c0552a925835a894b0bc4dd324026b8737b0ea89b23c8d9e99a6f063d58c0e5c66b0fd5ec2460492989ae94322bb60c915ad22492b524969f93381819ed8b2f784ed8bc4a05e6a46ef7a99868b28a49a95b22cb0d49197d28cf4cb78c622ad604a096a4d25352688bd31166f4f1c49692624d494),
  (0x1ab446b34945ec96c68f, 0x78648b4caa350a484d1a2c24b493),
  (0x37c135a, 0x3ac91c45002652247834e9c5a2204dc8c00488af34712d1bc2fe11a8c7c68d4cf46942812350244900b648ac4146761aa2ccb741682ac8b48c825a09434d23656b18b2f78890bcd71e13c044c5ed4751780d578a6ceb3d818049ca12690def1786b589c386099d8184b34ce234a64bc5d329ef6984d592a0acd613892d24f37a78e24d494),
  (0x9ad91a91e6248, 0x6a49accb1cd1c7a646adeb),
  (0x4d6c8d57bf78c46fc96b17c, 0x19989a0836d1ae4123a97fb459ca57383f87592cb3ab6b223434c8d709f46b2be03ce94d91ca5908d55be26aba1123a688bc21491e135847928d246451892526449cc462532a229a93413cb049e69b748cec3545998a9a2b13849a92824b493),
  (0x26b646abdfbc6237e4b5, 0xfe1ae13e8f3a53646aadf123a68a3c3489738046f14dcc9ce694c5600b62f69a559d26b23c94694d49a16724da24b493),
  (0xdf011a9ef8f18, 0xe362484e89acc9e48d55be4d04f0ace016923502448e7fad16dbf8ac6e609252651e033f17a85278a6ce893942451d0802f0d6b26760612cd34e3785a2f1a6a64796903cd36e916662a68ac4e9aca685ef109c49692624d494),
  (0x135b2355efda6e9195cf82d896c2b4cf09ad0da0248, 0xc5e14914a24d1f6009576c028a193494231ae0af09727ea8f13fd3471e991ab7acde57a7378dafbcd628d66ca7c51d0804b32694796903cd36e84969279bd3c7),
  (0x6f808d4f7c, 0x363a3c2af51a857c48f3fb23556f891d354d9d7d66b32c4cef33889246745664d84b4e1335a6b502d3859739abb59cdcf2469f6a45a7c62b1ac22b4c915ab692b4d30c9e29b09178da378ba6a355cab2f7884f79ac51acd94fcd653404969279bd3c7),
  (0x2341efb17d02656784a97bf, 0xc6514731ca3c3488051af4f14dcc14646223d90c62b005acf6df8),
  (0xdf011a896a248, 0x9e069a4ab9b4ae659ed1e426cd8f01333189c8870e688cd35b26712c97856f2c1f3bcce259c3ab236013c56b1b22b1b98b3a2363676130238dfc51c33ef14d22359963a3c5344d2cfc646adeb9de6daa3cb481e69b7497a9ffbdea6b894ca88a6a4d159d26b02595f45e9889e2e994f7b4d646761aa2ccc54d1589d3594d0),
  (0x6f808d44b5, 0xc3a67b0302e6a8e099dae46b84fa3cd44491ca5908d55be2474d812995111e4a34a6a4d13594d07bda6b093525337a78e24b493),
  (0x37c046a, 0xe84924b4a9348b302470111e4a6e6b64e206a9003ce0fe1acb068d709f48f68d723556fd6f2c1d738e6e48d409247614091cff62b58d8b9ac3a124a4c93c044d1e033e02e21978a6ce94d2f5d9ec0c024e5091474200bc35ac4a4b8e4cec0c259a6cbc5d329ef69ac8b331534562723cb4805e57d8f34dba9aca6866f4f1c49692624d494),
  (0x37c117b8df81308df17c1799a426bc68f, 0x9e069a2041b4b44da342ec26cd8f36815980997f5a2ce52268d16468722cd653408d29b424b493),
  (0x37c117b8df81304a8b58237a2d091f17c1799bccd2135e, 0xcd28d08d168b389b469020da1a02d34211136a5ea34afe0d1a9b68b407934569bad64aca6b29a04694da),
  (0x37c117b8df81308df17c1799a4273c68f, 0x2f591a5442d349e069c1d71b4b44da342ec26cd8f36815980997f5a2ce52268d16468722cd653408d29b424b493),
  (0x1be078c46fc96ab58237a2d091f17c, 0x2345a3475c8d066969c3c5b459c4cda58986d0d0169a10889b52f51a57f068d4dd12c9781674a3a6ba9b88b40799ce31b1a2b4df3bdb8e68ed0237815a8bc214af7d5808f09ac59c936ad64ac88d29b51782d5bcd628d66ca7c09657d59d26b12995114d49a26b29a19bd3c7),
  (0x11ac09846f68c457cd2068f, 0x28209b363cda15820265fd68a6bf89a34591a1c8a24b493),
  (0x6f82f7ef188df92d48de8b4, 0x1b9ad1424c368680a3414b04da97a68d4df34768145720ccde1c2e8f0d2278a6e6577c9da2b005ad16dbf9ae68845ed37891914624805b245620a33b0d48d29b404b2be12995114d49a16adc264b526927866856749ae6b29a024b493),
  (0x37c17bf78c46fc96a46f, 0x5764d066668b389b46b9062f5a20956d2e5ce42ccd74c74da1b5699d2652499599254978491ad2938a2d45c98f2564ba89166328b34e059c9369264c9a6b29a024d494),
  (0x4d6c8dc248, 0x6131accb1cd9c04e46adeb),
  (0x1be0bdfbc6237e4b5, 0x12db35933c9a64c0c8d55be2474e2236a70cd653408d29b424b493),
  (0x6f81ef8f18, 0x1a0e48d409468296092016cd1867848ac414695eb22cc9e9a69b9f59c02d68b6dfc5637309e022717a85278a6ce89394245e1ad64cec0c259a71c6f0b45e34d4d3594d0234a6d5ef109c49692624d494),
  (0x6f81ef8248, 0xa355cda609a29cbc04d29c04abb63789f312e24a11a448e48d40945c504892016c9167964f2c129bc6d7de6b146b3653ed58a8f5ce6ae82d385b3bcce3158d618bc6d1d67373da6986426e68b3795e9a35021cd19a2c2693973470fd92cc9a51e5a40f34dba9aca6811a5368969c26b56d2546761aa2ccb75169e3af174e46ab9565ef109c4969279bd3c7),
  (0x37c0f7c, 0x27b28d33d224613111b8f1cd3a60e69f29e34594e91b4b0c48e9ca2b326c15a648b4d30ca2f1b46f174e43795e9bcd36ea6b29a04694da),
  (0x6f8096b7bf, 0x30d519e9ae8b34cc8bd3113c5d329ef69cc04b2beace935894ca88a6a4d13594d0),
  (0x4d6c09846f2479a41a70d37, 0x2fe89a345804db1e68c652136403a348844da53c024b493),
  (0x37c139c4681a411aa68f, 0x218b3d87dd1ec5f8d38a2113468b11a5369ef69cc24b493),
  (0x37c04b536822d0d20d36, 0x5c626c78b0133978964bbcd1482a59a16445c4ccb4e07dd73587426890767b3d39a353a4da58988d2bd602595f12e4ac673557eb3926d46761a922b1049e022624e62312995114d49a09e5824f34dba9aca683c5d329ef69cd9bd3c7),
  (0x37c04b58df9a40da868f, 0x116735b26749a40456f2bb8d24f3715cd9b01710cbc536745e1a2626cd8f47b17e00997f40d1b8a268d161795f63cd36e88d29b4f174ca7bda73012cafa6b29a024b493),
  (0x37c04b5237a2d237e690, 0x1af402865e1460f38a4841c0dc45a26e46049a6269bc2fe0d2529468d4eb12c9779668591735a60d374e84691089b4a781a6a9d46f2bd39bd6bc45e988809657c4b92b13676bc923228c4900b648ac41278089893988c4a65445352682796093cd36ea6b29a0f174ca7bda73233b0d737a78e24b493)
]
private def learned73 : Array (Nat × Nat) := #[
  (0xdf012d4d6826a048e7866b8028, 0x12f02ce1d5896087167446c7344661393319a5a42e779b6a8f2d2079a6dd4d653412f53ff7bd4e7),
  (0x1be025a89211691bf, 0x4abb4d27819ed1e46d2b991366c7809d3b66b64cf9de671ade57745637322b9b3608e37f1470cfbc534884d1a2c8f0d0234612d1a3d3b11e5a40f34dba234a6d3c5d329ef69cc04b2beace9359accb1c8d5bd66ced79236a714d6534119d86a24b493),
  (0x1be025a9a40da868f, 0x116735b26749a40456f2c1cd24f3715ac6c01710cbc536745e1a2626cd8f47b17e00997f40d1b8a268d161795f63cd36e88d29b4f174ca7bda73012cafa6b29a024b493),
  (0x37c04b5237a2d04b4690, 0x1af402865e1460f38a4841c0dc45a26e46049a6269bc2fe0d2529468d4ef4691089b4a781a6a9d46f2bd302595f1b3b5e491914624805b24562093c044c49cc462532a229a93413cb049e69b753594d078ba653ded39919d86a24b493),
  (0xdf012d44908b4, 0x14ed0136c7cd6c99c4d97335bcb07cef3389b4a7822b58d9158dcc69a5eb0238dfc51c33ef14d2246951089a34591e1a0468c25a347a780964bbcb342c8d38bf95cd6e53c68b4637a9dc8cec354796903cd36e88d29b4f174ca7bda73012caf897256359d26b9cd55face49b48da9c46b32c72356f5cd653404969279bd3c7),
  (0x6f8096a8b5, 0x31099ec0c0b3a47926769fa674994924b22248d6924598ccef36d5ef69cc49932612995114d49a26b29a024d494),
  (0x37c04b5, 0x56f91aa92c48e9e248ac41459a7913c044c49cc462532a229a93413cb049e69b753594d0234a6d3c5d329ef69cc24b493),
  (0x6f80df28d6, 0x512472b6539a3a3011b4aa6b5aae68c25069a92411a5368de08c026e68b3795e992e0295735874cf6060267606012abbc05c432f174ca7bda730bcafb1e69b753594d0ade583c56b1b1e29b3a2f0d6b259a79892d24f37a78e24d494),
  (0x37c0248, 0x603811ad941165d84722894599251cd1d189140b735b3da124a0492324a11aa9e86f66ac236a7113c044c49ca12d5807bacd94f91baf9cde08c026e68b3795e992e0295735874cf6060267606012abbc05c432f174ca7bda730bcafb1e69b753594d0ade583c56b1b1e29b3a2f0d6b259a79892d24f37a78e24d494),
  (0x1be0, 0x7ea6b84fa34f94f11aab7c48e9eb9be0948ac6e62e6b0e9e29b3a534bd767b0300bc35ac4a4b8e4cec0c259a79bded3988d29b559b29f9aca68092d24c49a9299bd3c7),
  (0x179d, 0x34c737a78fbdf4f6),
  (0x119d, 0x369737a78fbdf4f6),
  (0xd9d, 0x46e2b6525b37a78fbdf4f6),
  (0x137a, 0x1b5f79b4f7),
  (0xf39, 0x1a173794fa),
  (0x55a78e23cc49046a, 0x14b6cfac527de5a8ce6a7aa379a28b3816a9af965233afb8d65a9268c3e13471e991ab7af37a78fbdf4f6),
  (0x4b5ace91ac8de68f, 0x45a4e6a7a967096d35f2bf359964012b63c4d5a9a26c5043683b900997f5a3011e268d1646872295621502b08eed16d6c8bc16abc5b4956adc7e68ed0247823f3c631156b0dd59bd3c7defa7b466d3e049692779b4f7),
  (0x4b5acea2d04da04d, 0x45a1acc2127353d4b384b69af95f85611df37a78fbdf4f6),
  (0x25ad6744908b4, 0x22d1670bd339a9ea35994e14e4aae6be54a292d7412968089b52f40969fc6d067013500834610244d120e8d052c67d39f1a353f491914646c02712402d9b380d0d15a6e48ac4146761a94d49a02b08ee6f063d27851eb45b5b22f05aaf16d255ab71f9a3b4088d29f8f1ac645ad329d6f283496a4d255885447823f3c631156b0dd59bd3c7defa7b466d3e049692779b4f7),
  (0x15bf2ad0569e3846d235a4dcd186d1, 0x95594e1d344a57b28ba3e2167471aef0a719f58a4fbcb5158d261122b5a67353d51bcd142ad3ad8924ad56702d535e51612a5291248f61161a8c6b2c2634963089a30cf37a78fbdf4f6),
  (0x55a78e11b4da06b5, 0xae967d6293ef2d467353d51bcd1459c0b54d7cb2b37a78fbdf4f6),
  (0xa6f59d45a91bcd69361, 0xdab368a07924964491a33a248d69129952922cc609e147af18c458bc16abc5b4956adc7eb586eadefa7b5e6d3df37a78f19b4f8),
  (0x12d6b3a248, 0xdab368a07924964491a33a248d69129955922a2d4a70bd2b388b49cd4f54d7d408d66a0246c027367a801a2ca2926a56c8b34ff234a7e11ab7aca6a4d05588540ac23bbc6b1916b4ca75bca0d25a934a3c11f89e147af18c458bc16abc5b4956adc7eb586eadefa7b66f4f1ef369ef19b4f8),
  (0xeb44d312491e8d6a8d2, 0x1ffa379a28d1a6bc9af97a1e6aa4cebe6104748db68c047ef7d3db37a78f19b4f8),
  (0x75a128134091c46a, 0x8a3124a4ca33afb91668d068d43334562733e94f37be9ec24d494),
  (0x96b59d, 0x51c9165a6e69530934f94f1a2ca748d2a0a48cd32468a8233e94f099dae44732d739a9629acaf808f25ce26aba1123a8193413c1a2dad91782d512795dbc5b4949e147a6f063d1780a4ad5b8fde3188a1584773ac3862d61bab7be9ec24d494125a49de6d3de3369f19bd3c7),
  (0x25a8921a3068f, 0xa940b0cde59a68635c2a089aaf81a34ffc2f015e8de4dcc562db4da0a0826cd8f0132feb4535fc4d1a2c8d0e4502595f11b5388d6658e46adeb34768111a53451e2876f1adca5cd52f12e4ac6b3e571358c27acda8366f4f1f7be9ec24b493),
  (0x12d44908b4, 0x26412c2af1668d29170332d1a39e8de4dcc560931a29b9a6d0d01136a5e9a2b4dcde17586f6a767bd61d33d9e9c4d120e8d052c346a83b45b4922f47dcf16c3269aa74123228c4900b648ac4146761a812caf89e098824e62312995114d49a09e5824f34dba69b6984deb4d2f79b1246d4e234768111a53451e2876f1adca5cd52f12e4ac6b3e571358c27acda8366f4f1f7be9ec24b493),
  (0x96a248, 0x215256aa91a3473d5bccf68de6af13413c26b663939e6e43686d5b45b4913365b899f25d2492c8c5e8fb892a4bc248d6978b79124e28b52b25d448b31945a96ea2cd4208da9c4b3926d24c993094ca88a6a4d0b9aa5e25c958def3626b3e571358c27acda836f7d3d849a9299bd3c7),
  (0x4b5, 0xffcd1aba646869913413c0919146d16d24124a4ca33b0d62f47dc8b331578b6929a2b1396adb3475a0bd23498191d4bfd6b4cf11bcd14ade67b1a64b6ceb25966b52c49af991cd6cb30d64cf24729643cf94d1e6a2248d55be247509127311def36257354bc4f2c12129951567cae097256247928d79a6dd4d6309eb36a0c535268126a4a6f7d3db37a78e24b493),
  (0x4d1, 0x18184b350a),
  (0x255, 0x171c4969264b350a)
]
private def learned74 : Array (Nat × Nat) := #[
  (0x2f3, 0x35ac4969264b350a),
  (0x251, 0x142449a9284cf50b),
  (0x536, 0x17ae25350c),
  (0xf16, 0x1b3a2f150d),
  (0xf1a, 0x5263369f02f150d),
  (0x4f4, 0x2cb1e6e9f624f50e),
  (0x115b, 0x1b98f15510),
  (0xb3a, 0x1b52f19511),
  (0xb5a, 0x188af19511),
  (0x139d, 0x2fef7d3db37a78eb39514),
  (0x159d, 0x37566f4f1f7be9ecb59515),
  (0x135a, 0x184f59b517),
  (0xf37, 0x1b75359518),
  (0x8f4, 0x1a40f35519),
  (0x6f4, 0x17a6f35519),
  (0x291, 0x420092d24c966a148f351a),
  (0x271, 0x34592cd4284969266f351b),
  (0x49046a, 0x4fc8d712ea0b823a25c52f2e6b729e3687759ee3348b4f8b4d30ca2f1b46f1619f4789fe92cd42851ea3979b4f7defa7b66f4f1db369f3359518),
  (0x11ad1a51bf, 0x17ac8d233c69a7199a32346b3d372d1ad28259a854d654637be9ed159513),
  (0x11ade3a68f, 0x135478226a3605cc4d1a2c68e1fb25c52f2e6b729b369f224b493defa7b66f4f1c966a148f351a),
  (0x49048f, 0x17b027239339a144924832c8e4c94934c4d024124009a5388dd2126929a446c12e1bc2fe0d1aa408d221169a6261b4a3c41704744b8a5e69c5fcae6b729e342bd1bd51f46868391b53888d2a3d359518279a8909bd475b369f39bd3c7defa7b4e6d4585e2a1a4b350a),
  (0x8b5, 0x579e35b951bc9b95cd007d67cae917263c2f150ddefa7b456544f37a78f359518),
  (0x248, 0x2d892502491673848d521125a4992cd429166a446f351b),
  (0x46d, 0x2b7c496926247523),
  (0x6ba, 0x27d4d65460a6aa1e46b524),
  (0xb9d, 0x4baef7d3db37a78e6b9525),
  (0xf1d, 0x1b94b9b526),
  (0x4f2, 0x131049ea1cf1b527),
  (0x11be, 0x5785e2a1af1b527),
  (0x6b4, 0x30688d6a484f1528),
  (0x15a0, 0x4dcc56544f7be9ed1bd529),
  (0x0, 0x95ccd65460d66a5559f52b)
]
private def learned : Array (Array (Nat × Nat)) := #[learned0, learned1, learned2, learned3, learned4, learned5, learned6, learned7, learned8, learned9, learned10, learned11, learned12, learned13, learned14, learned15, learned16, learned17, learned18, learned19, learned20, learned21, learned22, learned23, learned24, learned25, learned26, learned27, learned28, learned29, learned30, learned31, learned32, learned33, learned34, learned35, learned36, learned37, learned38, learned39, learned40, learned41, learned42, learned43, learned44, learned45, learned46, learned47, learned48, learned49, learned50, learned51, learned52, learned53, learned54, learned55, learned56, learned57, learned58, learned59, learned60, learned61, learned62, learned63, learned64, learned65, learned66, learned67, learned68, learned69, learned70, learned71, learned72, learned73, learned74]

private def unpackLiterals : Nat → Nat → Clause
  | 0, _ => (0, 0)
  | fuel + 1, w =>
    if w = 0 then (0, 0) else
    let c := w % 8192
    addLiteral ((c - 2) / 2) (c % 2 == 1) (unpackLiterals fuel (w >>> 13))

private def unpackHints : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, w =>
    if w = 0 then [] else
    (w % 8192 - 1, (w >>> 13) % 4096) :: unpackHints fuel (w >>> 25)

private def premiseWord (i : Nat) : Nat :=
  (premiseWords[i / 32]! >>> (32 * (i % 32))) % 2 ^ 32

private def learnedWords (i : Nat) : Nat × Nat :=
  let k := i - premiseCount
  (learned[k / 32]!)[k % 32]!

private def database (i : Nat) : Clause :=
  if i < premiseCount then ofLiterals (premise (premiseWord i))
  else unpackLiterals 24 (learnedWords i).1

private def hints (i : Nat) : List (Nat × Nat) := unpackHints 79 (learnedWords i).2

private def checkStep (i : Nat) : Bool :=
  let p := database i
  let parents := hints i
  parents.all (fun j => decide (j.1 < i)) && unitPropagate database (p.2, p.1) parents

private def checkWindow (start : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => checkWindow start n && checkStep (start + n)

private theorem window_sound {start count : Nat} (checked : checkWindow start count = true)
    {i : Nat} (lo : start ≤ i) (hi : i < start + count) : checkStep i = true := by
  induction count with
  | zero => omega
  | succ n ih =>
    simp only [checkWindow, Bool.and_eq_true] at checked
    by_cases h : i = start + n
    · exact h.symm ▸ checked.2
    · exact ih checked.1 (by omega)

private theorem derived_sound {h : Coloring} (hp : Packet h) (ha : Anchors h) (hc : ¬ CupCap h)
    (checked : ∀ i, premiseCount ≤ i → i ≤ finalIndex → checkStep i = true) :
    ∀ i ≤ finalIndex, Holds (value h) (database i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hle
    by_cases hinput : i < premiseCount
    · simpa [database, hinput] using premise_sound hp ha hc (premiseWord i)
    · have chk := checked i (by omega) hle
      simp only [checkStep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
      apply rup_sound (hints := hints i) (database := database) ?_ chk.2
      intro j hj
      exact ih j.1 (chk.1 j hj) (by have := chk.1 j hj; omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkWindow 3020 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkWindow 3052 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkWindow 3084 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkWindow 3116 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkWindow 3148 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkWindow 3180 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkWindow 3212 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkWindow 3244 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkWindow 3276 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkWindow 3308 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkWindow 3340 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkWindow 3372 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkWindow 3404 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkWindow 3436 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkWindow 3468 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkWindow 3500 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkWindow 3532 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkWindow 3564 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkWindow 3596 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkWindow 3628 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkWindow 3660 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkWindow 3692 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkWindow 3724 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkWindow 3756 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkWindow 3788 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkWindow 3820 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkWindow 3852 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkWindow 3884 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkWindow 3916 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkWindow 3948 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkWindow 3980 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkWindow 4012 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkWindow 4044 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkWindow 4076 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkWindow 4108 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkWindow 4140 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkWindow 4172 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkWindow 4204 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkWindow 4236 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkWindow 4268 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkWindow 4300 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkWindow 4332 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkWindow 4364 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkWindow 4396 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkWindow 4428 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkWindow 4460 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkWindow 4492 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkWindow 4524 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkWindow 4556 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkWindow 4588 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkWindow 4620 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkWindow 4652 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkWindow 4684 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkWindow 4716 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkWindow 4748 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkWindow 4780 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkWindow 4812 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkWindow 4844 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkWindow 4876 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked59 : checkWindow 4908 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked60 : checkWindow 4940 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked61 : checkWindow 4972 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked62 : checkWindow 5004 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked63 : checkWindow 5036 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkWindow 5068 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked65 : checkWindow 5100 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked66 : checkWindow 5132 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked67 : checkWindow 5164 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked68 : checkWindow 5196 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked69 : checkWindow 5228 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked70 : checkWindow 5260 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked71 : checkWindow 5292 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked72 : checkWindow 5324 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked73 : checkWindow 5356 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked74 : checkWindow 5388 32 = true := by
  decide +kernel

private theorem allChecked : ∀ i, premiseCount ≤ i → i ≤ finalIndex → checkStep i = true := by
  intro i lo hi
  change 3020 ≤ i at lo
  change i ≤ 5419 at hi
  by_cases h0 : i < 3052
  · exact window_sound checked0 (by omega) (by omega)
  by_cases h1 : i < 3084
  · exact window_sound checked1 (by omega) (by omega)
  by_cases h2 : i < 3116
  · exact window_sound checked2 (by omega) (by omega)
  by_cases h3 : i < 3148
  · exact window_sound checked3 (by omega) (by omega)
  by_cases h4 : i < 3180
  · exact window_sound checked4 (by omega) (by omega)
  by_cases h5 : i < 3212
  · exact window_sound checked5 (by omega) (by omega)
  by_cases h6 : i < 3244
  · exact window_sound checked6 (by omega) (by omega)
  by_cases h7 : i < 3276
  · exact window_sound checked7 (by omega) (by omega)
  by_cases h8 : i < 3308
  · exact window_sound checked8 (by omega) (by omega)
  by_cases h9 : i < 3340
  · exact window_sound checked9 (by omega) (by omega)
  by_cases h10 : i < 3372
  · exact window_sound checked10 (by omega) (by omega)
  by_cases h11 : i < 3404
  · exact window_sound checked11 (by omega) (by omega)
  by_cases h12 : i < 3436
  · exact window_sound checked12 (by omega) (by omega)
  by_cases h13 : i < 3468
  · exact window_sound checked13 (by omega) (by omega)
  by_cases h14 : i < 3500
  · exact window_sound checked14 (by omega) (by omega)
  by_cases h15 : i < 3532
  · exact window_sound checked15 (by omega) (by omega)
  by_cases h16 : i < 3564
  · exact window_sound checked16 (by omega) (by omega)
  by_cases h17 : i < 3596
  · exact window_sound checked17 (by omega) (by omega)
  by_cases h18 : i < 3628
  · exact window_sound checked18 (by omega) (by omega)
  by_cases h19 : i < 3660
  · exact window_sound checked19 (by omega) (by omega)
  by_cases h20 : i < 3692
  · exact window_sound checked20 (by omega) (by omega)
  by_cases h21 : i < 3724
  · exact window_sound checked21 (by omega) (by omega)
  by_cases h22 : i < 3756
  · exact window_sound checked22 (by omega) (by omega)
  by_cases h23 : i < 3788
  · exact window_sound checked23 (by omega) (by omega)
  by_cases h24 : i < 3820
  · exact window_sound checked24 (by omega) (by omega)
  by_cases h25 : i < 3852
  · exact window_sound checked25 (by omega) (by omega)
  by_cases h26 : i < 3884
  · exact window_sound checked26 (by omega) (by omega)
  by_cases h27 : i < 3916
  · exact window_sound checked27 (by omega) (by omega)
  by_cases h28 : i < 3948
  · exact window_sound checked28 (by omega) (by omega)
  by_cases h29 : i < 3980
  · exact window_sound checked29 (by omega) (by omega)
  by_cases h30 : i < 4012
  · exact window_sound checked30 (by omega) (by omega)
  by_cases h31 : i < 4044
  · exact window_sound checked31 (by omega) (by omega)
  by_cases h32 : i < 4076
  · exact window_sound checked32 (by omega) (by omega)
  by_cases h33 : i < 4108
  · exact window_sound checked33 (by omega) (by omega)
  by_cases h34 : i < 4140
  · exact window_sound checked34 (by omega) (by omega)
  by_cases h35 : i < 4172
  · exact window_sound checked35 (by omega) (by omega)
  by_cases h36 : i < 4204
  · exact window_sound checked36 (by omega) (by omega)
  by_cases h37 : i < 4236
  · exact window_sound checked37 (by omega) (by omega)
  by_cases h38 : i < 4268
  · exact window_sound checked38 (by omega) (by omega)
  by_cases h39 : i < 4300
  · exact window_sound checked39 (by omega) (by omega)
  by_cases h40 : i < 4332
  · exact window_sound checked40 (by omega) (by omega)
  by_cases h41 : i < 4364
  · exact window_sound checked41 (by omega) (by omega)
  by_cases h42 : i < 4396
  · exact window_sound checked42 (by omega) (by omega)
  by_cases h43 : i < 4428
  · exact window_sound checked43 (by omega) (by omega)
  by_cases h44 : i < 4460
  · exact window_sound checked44 (by omega) (by omega)
  by_cases h45 : i < 4492
  · exact window_sound checked45 (by omega) (by omega)
  by_cases h46 : i < 4524
  · exact window_sound checked46 (by omega) (by omega)
  by_cases h47 : i < 4556
  · exact window_sound checked47 (by omega) (by omega)
  by_cases h48 : i < 4588
  · exact window_sound checked48 (by omega) (by omega)
  by_cases h49 : i < 4620
  · exact window_sound checked49 (by omega) (by omega)
  by_cases h50 : i < 4652
  · exact window_sound checked50 (by omega) (by omega)
  by_cases h51 : i < 4684
  · exact window_sound checked51 (by omega) (by omega)
  by_cases h52 : i < 4716
  · exact window_sound checked52 (by omega) (by omega)
  by_cases h53 : i < 4748
  · exact window_sound checked53 (by omega) (by omega)
  by_cases h54 : i < 4780
  · exact window_sound checked54 (by omega) (by omega)
  by_cases h55 : i < 4812
  · exact window_sound checked55 (by omega) (by omega)
  by_cases h56 : i < 4844
  · exact window_sound checked56 (by omega) (by omega)
  by_cases h57 : i < 4876
  · exact window_sound checked57 (by omega) (by omega)
  by_cases h58 : i < 4908
  · exact window_sound checked58 (by omega) (by omega)
  by_cases h59 : i < 4940
  · exact window_sound checked59 (by omega) (by omega)
  by_cases h60 : i < 4972
  · exact window_sound checked60 (by omega) (by omega)
  by_cases h61 : i < 5004
  · exact window_sound checked61 (by omega) (by omega)
  by_cases h62 : i < 5036
  · exact window_sound checked62 (by omega) (by omega)
  by_cases h63 : i < 5068
  · exact window_sound checked63 (by omega) (by omega)
  by_cases h64 : i < 5100
  · exact window_sound checked64 (by omega) (by omega)
  by_cases h65 : i < 5132
  · exact window_sound checked65 (by omega) (by omega)
  by_cases h66 : i < 5164
  · exact window_sound checked66 (by omega) (by omega)
  by_cases h67 : i < 5196
  · exact window_sound checked67 (by omega) (by omega)
  by_cases h68 : i < 5228
  · exact window_sound checked68 (by omega) (by omega)
  by_cases h69 : i < 5260
  · exact window_sound checked69 (by omega) (by omega)
  by_cases h70 : i < 5292
  · exact window_sound checked70 (by omega) (by omega)
  by_cases h71 : i < 5324
  · exact window_sound checked71 (by omega) (by omega)
  by_cases h72 : i < 5356
  · exact window_sound checked72 (by omega) (by omega)
  by_cases h73 : i < 5388
  · exact window_sound checked73 (by omega) (by omega)
  exact window_sound checked74 (by omega) (by omega)

private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  apply Classical.byContradiction
  intro hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex (Nat.le_refl _)
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

private def rev16 (a : Fin 16) : Fin 16 := ⟨15 - a.val, by omega⟩

private theorem rev16_lt {a b : Fin 16} (h : a < b) : rev16 b < rev16 a := by
  show (rev16 b).val < (rev16 a).val
  simp [rev16]
  omega

end OMA.Erdos107H2Certificate

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h hp h678 h789 hne h456 h91011
  cases e5 : h 5 6 7
  · have e8 : h 8 9 10 = true := by
      cases e : h 8 9 10
      · exfalso; exact hne (e5.trans e.symm)
      · rfl
    exact OMA.Erdos107H2Certificate.anchored hp ⟨h678, h789, e5, e8, h456, h91011⟩
  · have e8 : h 8 9 10 = false := by
      cases e : h 8 9 10
      · rfl
      · exfalso; exact hne (e5.trans e.symm)
    let r := OMA.Erdos107H2Certificate.rev16
    have rl : ∀ {a b : Fin 16}, a < b → r b < r a := OMA.Erdos107H2Certificate.rev16_lt
    let q (a b c : Fin 16) : Bool := h (r c) (r b) (r a)
    have hq : OMA.Erdos107H2Certificate.Packet q := by
      intro a b c d ab bc cd
      rcases hp (r d) (r c) (r b) (r a) (rl cd) (rl bc) (rl ab) with p | p | p
      · exact Or.inr (Or.inr ⟨p.2.symm, p.1.symm⟩)
      · exact Or.inr (Or.inl ⟨p.2.symm, p.1.symm⟩)
      · exact Or.inl ⟨p.2.symm, p.1.symm⟩
    have hqa : OMA.Erdos107H2Certificate.Anchors q := by
      exact ⟨h789, h678, e8, e5, h91011, h456⟩
    rcases OMA.Erdos107H2Certificate.anchored hq hqa with
      ⟨a, b, c, d, e, ab, bc, cd, de, t1, t2, t3⟩ |
      ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, t1, t2, t3, t4⟩ |
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, t1, t2, t3, t4⟩ |
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, t1, t2, t3, t4⟩
    · exact Or.inl ⟨r e, r d, r c, r b, r a, rl de, rl cd, rl bc, rl ab, t3, t2, t1⟩
    · exact Or.inr (Or.inl ⟨r f, r e, r d, r c, r b, r a, rl ef, rl de, rl cd, rl bc, rl ab, t4, t3, t2, t1⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨r b, r a, r y, r x, r v, r u, rl yb, rl xy, rl ax, rl vb, rl uv, rl au, t2, t1, t4, t3⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨r b, r a, r x, r w, r v, r u, rl xb, rl ax, rl wb, rl vw, rl uv, rl au, t1, t4, t3, t2⟩))

