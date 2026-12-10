import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

-- Machine-checked case refutation. The case split (the parent reduction) is by `tharunekam`.
-- The bridge from the Finset statement (mono, chain, joined) to fixed-length chain clauses
-- (Packet, NoMono5, NoMono6, NoJoined44, NoJoined53 and the chain lemmas below) is copied from
-- `paulogeyer`'s merged sibling proofs, whose chain lemmas follow `bajisci`'s PR 177692.
-- The checking framework (CC8: premise codes, mask resolution, trie database, token stream) is
-- copied unchanged from the merged sibling proofs by `fastnormal1`; only the pins, the
-- certificate blocks and the final assembly differ. The certificate was found with CaDiCaL
-- (LRAT output) and re-encoded as linear resolution chains. To keep kernel memory low the
-- proof splits into seven cases on six table values; each case has its own copy of the
-- framework (namespaces CC8a to CC8g) with the case values added as pins.


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/


namespace CC8a

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,false)],[(1657,true)],[(1673,true)],[(837,false)],[(2748,true)],[(1946,false)],[(3567,true)],[(291,true)],[(1383,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8a

namespace CC8a

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x43d85c0021d8801160179078102b24ea18a811c02ea1841006d879c5ad950c82410b9320804596e7610e810a7007ac6c46e06bc59c5f06c81c04845c81c41b41b81bc4e45e45a01b35d798ac1174cb8fe6b045c82a401791e01e71ec1a917d1af17a17c1e80fedba8042f84842fc3803fb6e6015d81c2f05905959529cec10cba658043fc3fb6e20194a753a043b801d4c9c1123104f801a61e01b813c1710e90ea0ee00d7635043b83b03c03bc01e217f16f1a513a1721be1a11730b40f80f9006321004018c8481dba621907b5d8c641943a62b043fc3944f83e84f57218760a044a58b94d63b0560cb9418042d652a0868100cba84072e358ac100ba82304017717e1b51721661b01631781a91621751651b117f12d1740eb0a90aa0cb954806e75d96810a512d12e0754524c3fb60e010760fed8580403b6a14107500da83204036a108100da852061529cec10985418043bc2982db6e58ca410b40098636043bc49c4c039839c4886439762a044a44a1485d82c1b85d62b0426148601005985b45903f06804c459c3f432e59601db9643904026191810cb9438042c83a848c4a81b2e75d528106e125124004dc3d85f84ec4bc5804b84ac5e85c85844f44b01c03e03e428c21d90a010b37c2d02d42d82dc2e01cc2c82c5b0670064321041d819c2988087631804e0f407c07a07d078ed6310906a1758ec11840ca8548072bfb62810048c5a84985c84d43b84e44bc5d84cc49c4902a82b02b42bc1b02c02c54070a9d854a05f0600ad5c19c3bc3c080ee074072ed85329041d40250c4815b72a61e4100fca94043f250e010fc931804e005a83984c43ec1801b82e03c43e2a7610e81a9d754a0430e00f193a752a043c4012d13e0f8138e65432904189854ecb8fd7b043d7fe65a04013a0b6fe62109042db61398ac1004983c058c4803d02ec3cc4fc1e43115597601e81d43902bc19c1c828438c2f000fb0ef1251361620ff0f30f00ba0f213e0780cba918041d6a74c8681482e81e41e81ed35150fcba98041d81dc3fb72a010fed848072ffb62813403f2a101ca8d65b0430843218041ac2e819dd0b90770b2003984e03c43943dc4d02c03eca071381d00150c8c1411da94329051493542bc28038032e10e01102a42e82a24f214a81db852190401260a20b20a3b84d62b0400ed0e01300e90bd1240be0f30ef12c0a80e106406500ed765042a41a01a41ab6e9cca410640cba958065529cec1063064dc987290419de3c02550c4170254c860100543250550e1cac10cb8548041af6e14ca4109853180430098436041f01b41a41c41e81b01ac00af0f60e50f80aded762190550d886c10943108054c5882c1002fc3e42a83c41d7b5d90e41087641806a535cec194a763a07b5cc8241ed7632905518c8681416320a0425504201001ac0358c9c1843d62b0725358ec109432180400a70ee0ab0e207c07e0b10ae0ad07f0ea0660feda98043fb6a201066dba98790432ea52010cba938043fb72601dc987390421cc86010fedc88076e9d8241dba7629076e9d8e416c01d8c801008763005521d8e8100986340426150a010fc854804260c8601328760a0510cba83806ea3596c1190e1d8a810943208057a94d63b05500d63250400a7743f210e0115950842414426108601c84d62b040181c424c842014a4ea14a81dc8521904007e68299b000008f041b16087621807b5950e41ba7d65b076ea0ca41a83d62b060e9d4a810cba84807b58842410432108076a10ca41543762b048a8d754a050d484281ed752190401c1b9d84a763a060e9d8a81098430807b5d88241543620b0401c1d000001fc198fed7a040281c4000017c198cba7a040060383e61960101e303a61960101c283661960101a2032619601018182e619601016102a619601014000003f0402619501015000004f0401950c4101718325d9601015102e5d9601013000002f04025d948101044321d960100e3c2e1d960100c34021d950100a2c021d94810082421d952010061c21d94e010041421d94a0100000027c1000000f0421d946010000001bc1000001f0402a61c41 (cond (Nat.blt j 2) 0x4a84a884a02845fc6802804a86db7fe6b076ff99681604bd52dd8e81c9db54a043cc9e82c83d49acf1f413b2002ba2f23362f332532c2f02ff2fb36233033d33e2251f107b1252a427b12216327c27d12307c17a17b0f50eb12b127238506307cb8fe7b043dc8f3276d96810c4a84ad512c5c4bc5ac4fff6d8824112c07100be4beccc8bb8cf8bdcca0ce4bbcbb0ad8ce8bacc849dc1dc3fb712012201f263f9ec10f20f027e0fc13d289d89dc3f41d85d05d47ac3bc3944943e89d09cc2a82ac9c01a42b003aea1410ac1e41049c4a8ad3ae98824106223126c1eb2322a42bdc9d754a042b4b8c7bc5b0afc7d4af802c2c098002af2f032b3213372f42fa2e83321e60700fa0f72712720f80fc1840e706f0e900eb76106eb9d96810ff0a400bbcbc4b90cd0bb4bd0ab0cc0b88ca0b94bdc9b89d49dc9e89d83d04d402e9d4c126e0f40f80feb6580403b6d9c106b16916a1e00e40ba0fa0efc98da7b0489b7261c64100ba761040369d8c10f8edb7619043e01ac21d842010087610043e4a8c4d7b6d842410faa62b61b06a0ed8ac164f1fe2391261ff2712aa23f0750762b109843180402a10c010ca7548048e01d1950c42410cba438041ceeb9d52810751b700e752507f9d486412a427ffe721090729f58ac1c93d62b064e9c86810c931080402bc2aa2f527127223b08763280402610c8113b0e4a84b73b049dc19402a150011b1ba8e65b042980398c94194a853a06e9798ec10e30a532180402b22a02b92af2ac2ef2672eb2ae268202c88c432a50a010ee225442f90a5d82813d0e618681242e83290c601489b091e35069c2f45953167b85e62b043a1617300a909e4af49e8ab0acca88a98ba4b90b94aa4984aa088c8a88b08bd525d8e810ab22a0a80e92230a900ba733043fc4801e81c02c02946f77261c24195a763a046f52eba9879042b83fae92010ae0af00db76504021d80012280b023a0ec0e00b30b21e9439860a050e618a8100ca944042b8010c80010a4321804310c860123c0ca42080692e14e81175a4b752a042cc4cb136e0e81133b83e62b042d32bfae28113e009d8ac09949888b0aa09dc7d961ec1eb00dba90043faea6011ba1e600eba830403b6a1c10d35165c8f0efe7620904023b2a227126d08c2391ad23a1ab504ec4009c0a848949b0aa46fc2f07c4d22100c943407276152811381a81aa2241f5166c9d843a0402372a926226922126c27d27b2681bbf654329042dc7847887a47ac7b802e19501db8f65b0616dd8e811a2186920edd8a8193a762a07276e0e810c9320804022e2621f82742630076435045886e3275d9281c9d763a072a35dac10c9430804324c86012260a6eb862090402281f026c23b22907cdbafe7b07b6e98e41dbae76b076ebf9ac10a6321807f9d8ca4106854a763a076eb996c10cba5480402291e626e23122726926c1fe1ff386a06a4f30d4112f275d968100db763043f2552010c95408054c9fdb8a046801c2e35d9681070edba709041b032ea1601854a70b0402641ff1f12241fd23f1bc26022e23822723c223262edb9879043f6e5601c98db7b045ec5f3b6dcca41954b73b0432a55201009854605952dcec10fdb658043f6e520100ed763041d85e85ec5f05fdc060c9dba8a06a6dd9681edb760907b6dd8a4152a52dcec1a95b73b0421d882010ab0fca948044a7b6d882411b1538762a04865d828194b853a0432a486011bf9950e41e6521090403f9d9410a5ca8fe7b0460b1007988db8e65b06a6dd4a81cafdb8a041f82b4282a16d8ac1005e87d879432a50e011330b9db7e65b06a6dd52811a2007f06b86bc6edba769045945f069001ad1fa0f7a9b854a041903f6ea601edba8790401e11b11a61ba1b51f81b81a91f31a51ec1a81701b71f41bb1311321330ee07648f381dc4b83ac1e04c03b02e900ed441941983a85c85cc1ec191513a13c343bc1e44a83c2e76152810a40f4 0x576773ae96817db437a52b61b050c404ab46442347f46b46e43c3ffedc9879043f724e01750a8d8772f996c193cb52a071950ca410fdc658064f2e8a81b6543290400c840810fdc92807b710ca4100c543104310c42010fdc53804dfb73ad9681edc621907fad8864100c96210402e98841543b62b064f2d8a8100986260773ad5281edcb6190426084201feb521906a0ad86c13f53ef3fa843a62b04043742b42946e3fe42e4273fc4693ff3e64304624310fdcba804bac3fb70e011300fedc5804e90cb8698d84e948acbe8e989d08a48b0694280a8ca907f8bac03f72d810b61f32330e90b707e00a76350401d8c9c10eb0ca7658043ac2e41a8df8cec6d4cf0deca907ec7f83e832550a0100c954404dc07d02b9b2ee00a8542047a47d883e50be0872108042fb729c8641507a00190c0c1543610b04f9401d8c1410076101042e82dc03b54204313683ad0c9421805e0086321043ab72a0ca4133b0b094a863a05f241a772dc86410076203058e1c8681541620b05518c4281071318720a0652a0c68100fd1094f84ea4cc829ccf002e9c8c13250e9cac1175c4da53a04ca53b72b041ac1aa529c8681344bcb00ffcfb8e8ccd8c95520c8681548720a055061c2c10bf542870b045b4ea1706412a0c942080698edcac1a83b72b0713698e817769b9cac1da8e76b065298868194a862a042b803e73be3f93763e13ac3bb3fe0a20a00a31e80a50ca9538047802946b0bd029c2a36f9d96811e92f60a9632870b0432a5060116037b0098412042a0c0a50a200dba50043fb69601eda987907176a5281c4da93a0431504201418720a0772dc8241419320a06a4edcac100ec4d98ba0dbc2941fc1f01f803af3b63ad37d3e137e3aa3ed3a63b03e83e93653b73ac37b1ad27c1a065a06a1ee3273281ae1272252261761b626b964b73b049b0cb849571af239146daa56d8ec11b61b712a0a62e31ba3641ea0ad1bd1b82641bb13136cc4d853a04a986f46fc7989909987a361798ac127227300e8cde0ef0e94eace9cfa0e84ea0de4dd8ec8d80f90c88ca4caccb8ca88f83c46a09dc5ed4541947a4c8c6a44888808845c46c4698c80bfc4d8bf1220f1b30bd1b417d12732f1b73610aa0e21c9844b8da7136a0e812a322cda8e65b0758f98ac1283d0bd88b46dc32504201415320a0403a137033a3b63a53be33b00fed6404cecc94ae0bccae4cacd90dac2f2a2dd52810be0ca84380436a10e012a522f132333528761a04d889e49e088b6a398ac113393a821a0438803773ba36a37337c3b636b3ae3b533237d2fc13c17a2f42f517b0f41f21f326916d1631a30ac0f50ad3256dd8e811692e126238ac45ac8a84b04f44f04f85804fcf1371e53652ba444ac1a12dae765a05233d4d400d9ceccdc0edcdc8d94ec8da0eaccbcde85d4494bacbb8bbc5dcbc4bc85e002dd8c012f800fdb730403faddc1443b87b07b44f45f45e42942983bc03fad94106e06f00edb630769fadac1daeb65a041b6a2dd968106dc9db63a044f8ad83f6952010da8548044cc4f84c83250c601da8fe6b046d8cd8aad8a1c428163b6dc42410c3210804cb30f694a81a52b71b04037f37836700e7652045e45ec033b3323a233f33036c3763652fa37d3332bb2652311351622bc2bd1630bc1ba1bb066082edc16517823a74ad01d45b0aa8ae4036a36333a33137533233e3a137c3613642f91612bb2bc1620bb1b91ba13412aa64b73b0432a596012750baedb76390432dd96013c2eaa5adcec11660feba5804258c860113d00ca95406952dcec100985400552618e810ca5418049bcc008632504bd72dc84241621870b06a5adcac1549621a04032836f36336a3203322e71382a92aa2652630be2641ac1231250c954180532790fdba8e76b05900a8646043f81e1528c8681265548721a042c0baf136e8e8106cba3e72b0402bf2f733b3242f533132a2f83623203672a022a1f60fa127)) (cond (Nat.blt j 4) 0x55fd49c290010c84010671a10680c6421805152f47a102d41d41c46fa171d9281ba764390405ff5f35e05f55f15b15fc5795e45e15b252c087541806e9d50e4100a7650050dd1d0218c860107632180459c4fd3c071b64fb729ce41864a72b0429cc86014ee46e098641805494ecd492a1adcec107b0169bae9d8e412e83641805f25e65f05a75ef5b65f45ad5b456c5e85b75a55a44f516b0e70e856d072585c17611d0bbc4fc4dc18002a188c1edca629046993301a080785244f412242b10b97ae9d8a41feb762904cfc05e15b25eb5ed5ea5ae5e513a5314781321a985a763a07b729c2414ea862a70b053bc05b95e95bd57b5e657c56313612e7c1801b5d26f1a5062edca72906a1adcac1064568065843a72b053e805a75775e25782458c4845ec1dd500c863105684ca63a042618c201066589a0029d9481edcb70904fee98edc2c1016f15cd6897815e568168d6d16b16ed5c13844dc2cc2d14e5e00c7652044efb7190e4100c9641050f4ae01b8e2c5dcd3c05a556f57556d5775bc5b857c57957f57b5b053456c5b70fecba807b2e61e4116d00edcb7042a44c04c42a82ac2b50dc1ec02ea59c14f307b654c73b041ec3fb1960137a7d4bc261886014b64cac0807f0fdc858043f72120107c854c73b06131d8e810704270e3392f372badec1ba76329045a4057c53f5a057156756157a56b5ae5a95a25260a2304942801c13a41c41c858bb72e1e410cb8658041fddedc86290480a906aedcb729042a55060100a9544052cc2a50c601863b72b0653218e810158559d4f56914dd6895fd5996815e13f01e3b71d8a410fa0750654be066067341d82d4032a54810ed36ceb7643907add882414a617add8ca4100b7635052a7adcc82414aa4a9015e14fd3d15c94ed2fa531d8e8195c763a0508d1f11c91f6ea14ca41476014a54ad4c54e14ed4dd5b14d55e15d95913c15d03bc1a81b1a4b36dc33c6402ea614106a12b3b8226ba621090488c0298c9414b84bb542a4c860139b0076325052d6a6dd8e814b606f4e20704e30a407a0bd203f720e01dc8eb7b0403add9c17402d8c941a84b62b06a52d8ec11ae47e4b6015a42d8032a0c8183ca62a0498f72badac158052a52456200ec761041842dd53218e8154ca63a04cdcae76b04d07532a71d9681013c92e53d14913e95854f13faea61c2411ef0b7494ba98739051ebb71cca41954c73b042d43c64f218a811edd884241e76210904c937239dac10fa954806a7f72281013cd4d9793c762a052dc7eb6b052eb6210905aa93b62b0404fa4e24ea4a94f14f04f452552c4f34ee4e45310e40a80a900cb932043f7256010fdc9480663f71e810e13ab4ae053210805280f91bdc7e65b04eae4f1d4a816100e8424edc7219041dd50f1cac1953c72b041d81e3739d9681e764329045edcb76906a632dec15486e63fade81013f12f94864edd8a812eafe76219043ea54e01a98fe7b0404fc4b94744bb4f04f84bf47dba9872904fd41a41a82e51bc032a4c8100ca942044aea6dd9281edb721907add886414604794a00db7548051ebadd48641013cd2b11ad2d52f12cd3c52c939d2912d8dc51d2e590ca41372a65432904ca8ea51942901a01a4032ea4010fdca9805a6191c8f8546e2aa71d7bae988641543a62b041fc9fd1dfae948641471012fd3a52b8e8faea1ca411f73e4373011e92f52a539d3a52891852b10f41801854541a018c84201469063064edc63290403258c4133e0983108041e5b0fdc40804c19554ca83a0550f2cac1a83b21b07b72c8641012c50dd2892cd1fd0ccb0ca8658050fdcedc543904188031500812eea1886410620098624041941a41a01ac04b74b947243146a4784ad47947c42d41143a371dcae65b064f294a81edca879064f2a0a81411493541a50d09c2a150ca410985408055188428161a543c62b05d0fdc54805f5402a084c15bfae88641 (cond (Nat.blt j 5) 0x4290c420167b5e5a98dc7b052c07f559bb2e14a410fda94804eef6bf2e28101c99d81c91af1ce1c9dcf1cc1c8c2816947c848cf401dc4c192326a6120114e8f854ec7dc8fe7b056fe172d8a810fb01bc9cd5cbdc8dc85d85bf9cc5c81cfdae5cf5c91cb43f438c1f56887bc480c341d08f88fc2b04b5622f1f46a36a56b16b21eb1a71a92ba1821d486015bc53e5e92ab187d59c94fdaa9b8c9b2dd798ac15fbdcbfe6b05184cb62a04e34073c6f97346b423a57d12822a1ef47918566e1f10dca948054feb7609044a56d032dd4a0101bddcb1ac1be9be1cc1cd1bedc93d94842415780f6648762a04026191011e36776796a56a667f6b862112300eb7550448fad48424184cb52a0437210e01dc8fb7b0773fae281b7fe65a06e1398ac15e901af5a91bd9c81bbdca1badba5b8dcb11a43a02b85c9ab5a801c97912956959d9abdad8bb5ac7add8424136f09852080472272280f80a40f9eb752090773faea8198dca7a04372a4e01ca7e65b056ec06b56bb7246e10dcba38066372de81a3b852a072df996c12548880da94380406af6b96bd6fe6bb6766e86fa6e153f1ac6606624370ba0a01641654e106e1e71771fc2221fbecb760907b2dd86413794f40dcb9280520dcb94806a772e281cb8e65b0402e15081061119e19ad5c24ee14a810a9430804ce59e806e86f06645b0069cb5e62b0652e14a8100b9521054a1d82810a952080406ad6b16b86a96e96ab6ee67f6bc6ea6666e213413542753b6306320aa95b762a052dc5f032a54a01179247b4e0feca4804372e4e01a4cb93a04032e8c814d0b68edd8a81631356cd8de12dd8a81637018f5b81a89b95a95aa1b8dadd49828419c7c0da5e16f1a64af17b2a61e414a70dca95804db88baea18ca41225019d1a999c98e5a919f9b85af1abdacc49c2981cc1f418c1901941986e40325c8c10661a30730feca38043fb29601a54c73b0402a55181298f428c84201543972b056d150edcac11a22c6f46ef2f9d96810700dcb548041c3f72e1e4106417e12b862b71b068f218a81019999b19f19cdacd9c1a9d985ab99d98ac1bd40634f45565d80781ab06452b5f906617a06a3620fe765804cfced4cf5a0da9548045e82a550a016caeea7fb22815ff703fb69201066c83e72b042a50860194c862a07723ddac1063a4dc83a0568cfb806636616a863b6386396a366b62006c0e64e106428b30d385ac988f32c4e9243b83bd5f06e5157d0feca9804399544f586a772f9dac1472b9d96814850dca548046e16d9896532d8e81621b70b044d4063e66a6616316346a163a67f5f966463267c77f7261e4100fedc00663fb1e81ec7621904371d9601627321a044f9f23500ca733055b95bc372552012fd0dcba980772ff9ec1179c9e765a043fb24e010fec948042c92b7b72dc641a62b71b04372596014b2585a658f1cac14e85b60b6ecb7219049aea61c86411b912c93ca62a0449653298e815e00fec838055f7dd884241c8e765a0558c5f4372152014f13fa2babaf765a0773eea281018818b97e17f99958cd8dd89d8bd8956f58e58a17d59817d82ac2b138c7e44e47e06f02b42e44e02e84d42a95f05d85dc18129ae5884241b862109040190c9c1009632504025909412ed0097636052dd2fcba825cc86011210a80a9405ba762190401d884c112307aeb72109043d51d08dc06385fd5f962e5b263647b1a50e857c57e5aa5ab13b729da4184a762a055809e95a968806325af62b6335fa5e700cba7104ae803add941123325329ce815664ec3ad57e5b72760cb754804cc039fadfd96c1ba7e65b043faea2010169d7898bd7ed8a96fd88d7c95d448c4b83802803add96010be07c83ca72a043ce0f1d8a81ba72109043e03e49e69ced8ac14e684ca73a0771f98ac132383c721a04c9458c06265b96225e95fa57e5e55f26215b65e80fa 0x11f42322dbcde95ef9a3b47e512b0eb754804feffad84241752b61b0447ac3f66eea72b61b044ce4f29ca8101eb5fe01829280150c9c17a47a50f8123edcb60905486d82c101ea418297e27637b2008432005ce2532a0e811fc62652912b0aa7ae84a752a05aa007f67f97e47bb7e07ea7e6060b5fb418297a54c014c84811af07106a32a1a606b06cc98eb7b046e04a879c6b4af0ca99b06b06ed262b321a04ec4dafb72cca41963cb2b0661f2cec167f76276d28ad57e437214e0115ce1e9cab3fac842412f2c73eb2b065371ce810018227b57f67e51be1a41a53a07a5c7eb65a0723ad96810dc7548046d4bb07d007ae7f97767f27e11f11e21e32e43b877f26f1cdf150e9cac1caeb65a045e407b47e47bd7e77b27ae7fb7b87f97bb7ab7f67737be06017e64be45d4a1ee2c3e86dc5f4ab0be98f06e85f06ac900b621304e84cee5932cac1679106f46f8afcecdde9df89abb29c86417a20dca848048c007b57ad7f676e7b97f26726372a47381af67f4329fadac10ef2ae85ca62a049fddd5de5cf9df807b57bf7e17e57aa7ee7a67b07f17e37b27ae7f37b37a376b7b67ef66f0b4605d912f116dca8eb7b0479402e9d9c10f000eb875043ae196011ab1712a06301ae2a2863b62b06192d8ac1763b62b0402dd88c100ba6230419261ed8ec172c0b572b72472f1a26721e085ca82a0429e169d8a8100a85230402a0c8410a809a85d99da9cbddbc077b7727777e47a17a716700ecb7104b844f7663adec10fed948045f458f28f98ac1069ca5e62b05009d88bcd2f04f069c07366a66f01b694dca3a0469407b876d7b77b077f7347b477b5fd1780f826a6fe74594243a5b267426e73d2aa5b3418e0077d77b76c7337b776b77e70591bcd7f05e83dc29829c5dcb62190402dd888100cb76504690a98cfdce5cb149dc89cec6a1d886999b9cf4b9407797777a576872f7ab7b377a76717360580489bb9bbd7e03cc99436f21760a20a31391ae5ef5f05cad0273872b53072173a7611a573c1a62e452666d1a701e81dbded9dc5de5ea9e91de1dd9d9ddd5cb9ec9d985c84e1713f0f25f72641750a10a26ee6ed121008763405bc06b17b57b952b25ccb9bddac07ec7f0b984bd8e1d8a816f76fa1354ed13c4d9f1b99af0b07c258b98c08670b73e62b053aa572dce8184cb73a05aa43fb212015a2652fc5a56b828b73aea281feba7690407790705a506c06b16601cf01cfae9d82414fa01cedde9e89ce84cdb84206b5e60745e517917a4f901c85db1ce5e97add50e415e923ba75b62b041a529178998fb29d8241753b62b041a1bb0254c820195cb63a0407707617766fa76476277e76577276e5e316106d06e2306e46e66f26f30ed6ec72506b17006306463e06557a06606007201d91d81be5dd5df5b8db951d13fdaa5bd5acdbc5badbc99b42f0073b76276076377473173777c7a076a6f873d73f5e10bc22e6e26e413f06b06c1e61e722a0b300eb763045ac2881d1bbc9b48c8ed59dd5c5c0dcba48040372e90107c0a40a15e23c1f8e0630f20ba0b31d7d95c538829a93214e810a45c394b752a057dd7d405783ef5b6bfb22813f21798ac163401dddcc9cd1dadce86f82b81e47c43ea50e0100a9434041f51cea7f996810a93108058be4ee08681cb8e62b0406e87332255726a26f301c81d8dcc9d9dd95b9dcb9cb1dbc032dd8c166b1f812a1b4564e65431905895593994c4241cb7fe6b0771ff9ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x12fb5ccfd62282290018e1063c018bf063a418f7063b819220639c192e063e8192906480192a063c41924063b43cc182f3743757ac5637ae62937a2ea2b02b116c1243bf32154cb73a045f4ae8180ec03fb1520117d070061bb17adce81ec8620904182c2e300c853304182c060980062e418e1063c419240648c18e5062e018b6063a818e8062fc18bb064a01926063e818eb0639c18a0063f02c43b4182937406284b90aa4ae0db8aa8dc01a5ba594265ac0a51202a2138060f15ba6543905e9d88932210dca65804d30b425da8eb7b044d036a1960112e0dca85804cc418ab778eca62090729bacac146f777470060b13b43f7b298ca41098410805d8ec86c184a631a040063dc18bf062cc18fc062e418be063e018f0061d0295d3fa276207dbb29cca412397f00e0061d3b29d8a4157e68deccacde8b98df8182008df018250609818270018ed0639c18f5062f01871063bc18b82b527b0ae0a20742640be7fa77f060ed8d418217f47f17fb7fceb6310905fd6172d8e81eb8532904abc7a00063c418f0061b418b7062b818be062d418b8063a418f30639c18b2063d418a5062982e9fd8ac49d8a949dc1f860ed964cb3b05dd17bcbc025908601515dccfc186c43e4360cc907b18c0c8faea18a412f2061c4dd0187a0018ef0629018aa063c418bd0638c18ec062cc18b1062c018ed062d018a10639418692ad2730b633d43c4342ff32007a495d448402dcc8c10e87f1061a4fbc398e84d849f43fb256010dc8658052a25532cec1864cb3b06e9d882412f41ca80ae2e9cc8241090e0182c33c7f57f67f70018e9061f018bd061e418e50ae061889b10e1518c828133a76e36ea63b21b071dbacac10e20018a7060f418bb061d418a40638418a8009643105f995adf9ccd9f85da81826ba63109049f217298e81001872061f8187a063841a89f5fe17f84dcb732904ef8698fa06e49b7fadcca410b500186f062c818a1061ec1877062f9fd57ec28defcce019c9e9a8c4489a0ef2532dce811a326a1b60b300feb75040061f4186c062a418a5061ec1833062d818ad062e41878062ec187e27723d0640a032722633000b862505fc6a62dcec17ff00b8321042c0032dcc01864b73b04afcef002a611c1060d002a6114153e5ed53f7ae33700b863504af418345373f62f232a3fe832b70b06086dc2c1a98b72b04cac5d9ef1526086811ec0a54108047c47c80062a4183e061a818a8060ec1864062b5f917a89a48bc1896201c818260c7f4036a5081676283b05c83ac694af400629c186b061e4187d062a8186e060f01866061d01864062ac18390608c1868061fc18a60628499c8b08cc8b542f12f272906000b9627041bdeaca987fc02e50841edcb42904bc1effb6ea5e413211f22fcedcb62904bc9ffc0372a4014b0a98db7b044f4784e8aa72d96811f666f3211b92e22fa4cbecdb0036e9081862b70b04fc1eb07cd1b4bf018c500cb940048b48ad8bcc9e92dd8e810a95318044d9e8407f5943b72b0652dc86815e057ea4c863a0721b9cac1001833061d01838060a4182f061cc183b061b1fc01835061e0d75de4b91fc4af8afc8845dc5fd137e33aecb762905ec802dd9481660ecb732904372d9601636ecb6209072db9cac10a9540804ba4784ce8ba90f4f81df05e4dd4bad3ecb632907b2e18a4157294b863a0652d8c681438001827060941868060b0183a7fd7e4060f8182f060a4186c06180186745db4ae1f948a07b47b8ac8acc02e188c100b762104afcafbb2e1ce411f21700dcb95805e8ea6e1968194b621a0656d8868100b732504372506010da9518043ea546016230fa3652b92ba2bf54b621a04ae82a5042011a92e5541630b0469ff9d8c24101ff8182a7ef7f5060a01837060b9fcdfe4183a7f7060f1ff01838060c1ffded1fb07e06f86fd9f47ec2841b41e8ced22ed22f06e13b33a1e91e81b636436306b06240bbc1bc1c261ed8ac107007107377e12777d7767a1 (cond (Nat.blt j 8) 0x5988bc2a63b1ec106585bb58bd4e8ea52d167391f8b9c765a06d8f1cac133ba4db63a047bb6db9cac1001a23068bc2fc19fa067b01a2c068b419e2067b819f1067d019bf067a01a310e1066a41a3060ee93c94dc192b066c9b81ddaea61c641543871b0419714b27f90dcba5805adcdcd2a002150cc1984b73b041a15bd5dd506189fa836e596010a46b67ed1e400db952041e81bc03fb1d41fec732906e5b1cec1b94c73b05ab436e506017b462b62d0c5e06634ba972090400b36b46bab96c72b07fb1c86410019fb066b82c036950601172668419720a058bcdc7fb1c8241b93c72b06936e4e810019f8066ac19b5067d819f50a6067b019e8066f02a019fa066dc19a8065c819ba066f4193c47d67e854b73b05553c56400dcba004182e7b607136300fdcb5050d91b8e851b3f6e18a411c6b0584036e148100db8540418ee16f3fd06190192673921d897fea76e168113b3665fd064e6936e0e815fb16167b091a85959f418fe46d0019bf066d019e5065a402e1c8c1063a81971735063eda9d1adbce93618e81d86e72b040066fc19eb07d066c019af066b4197b066d819e1065944e0fd9ec94c3fb2a1e410e90648036a5960114cec5a43b2a52015b2138465063d418f7063d84e42bc2a0c8601da8e73b040066a419a7066a81978064fc4ca56a19281671062e91859ad9b40065d41cc19a8065d900de80372ea201060e41e5bf80066fc19a50668c1c41974064ec19a0066f81cc197a0678c197106698e71d06496ea190e413fa3eb43936b4e8062f01963670679280372dc4113e0db765804d9518f2dd8ca41fec7629072dcc8241063a7663b1ec1063a4cba9543904036a54810019b50659c19c196a066e41976066d01979065f043f14303624bfdba862905fb9149e91de7b6dc82417a13e15af1676620019b2065ac1973066065b419b6066881964066a01841978065e419b1065d8190f4018f82b598ecb7a052cd8e403fb2d4113000b7625050d83d418e700b7321047c518c6a83fb656010e400dc95204394390ee46060955a15a90842baa1b2cec1a86cb2b04fafb72c8241763b20b04006698193b065fc19230e2eda732904369d96013fb062d018b5062d80065e0196b066901965065d01961066a019365819a6064e019a3065e8193906480196706688021d888100875420401d50cc1a9874390418bf590dcc8681465da9873907b721ce4117b37d32a062d42d3b72cc2411780874218054eda8739061b2e8a8100ba3210556200795dcdd885a321a0402dd91416026144201742b30b0545908281004065d8192f4ed0050648c03fb71810030648403fb710100cb4200193206484196b065a819620648018e8065b8192f065901970064a4192d064c0196c2f2135063a4ef03e50062acde02dcc86010076321072a61ce41167edcb7390418772e6edcb3190458d7bdf87b2a1ce4100b3210069daccac11784aba65b21b05486a1accac136c72106185a764a07b2990e41764b32b061a990a8100192f063c4192306484193c064cc18f2064fc1924064d418b91263ad2fd0ea2ac3b60a82e30a1699ec2b1de4da8d3e45e53b82eb00dcb750402e1c84142215ed018396fa061c4dddcb2a531cec14a1526060c8ae12a4ee4183365bb01869ca6e73b04186afe732090418680018f4063f4193b063d81924063ac18fe063b01929064b418fa064bc18b3063ec19362f70e42a63b01203a72bd5073be5bf37a0bb2e53b26757737743a13a27b95707bb72007b0f00b6060f0af12a5ec579418364aa06198b8ced0ed94ddba82e42618c6012e52b42e711488bbcae0da18edc8681ca6e72b058ec0063e818af064b418f6060b81839060bc183a853b72b0418330018f50648c1927063941929063981931063e01930063d0192b399bddb5db81d4bc42f8a80ea83e818363a12b7061dc1830096e58a1ac4dd0183d060c82d41837060e00064c018f60639418ef063f418fe063dc19280639018eb064d01d0bc0ad83a42f42bcd0f9060d4de8dedec95a4025d918109743180402dd0d416b300b764006a72d92812a96683a80818a83b0360 0x15e2068656f818ed57dec7fe6b054067d81a77066e81978063c13dc197a0619ae171cac1001aad1a706aa81afc06ae41aa91ac1aa073060068c0ed419c3d09e17e82811bc2842917e51dc9f818ab001ab61a606aa01aac06bec1dc1aa906aec1a7306ae01aba1a91ab06bdc1e97901954567064ec1a41a2f17a068d81fc49019312783b40660f3778063f11b828028c1860a4b753a041936276517e16f418c1a2c0639c18b80e3301a6000feda405084a0ad4be00752130692dc86810aa065cc2843fa906012c031d8c01a4ec63a04afec6209041a3ab85c62b06e5718ac1060e4fe018e327772f2b3001a7d06aac1b01af017b06ac01aa106ab41a7e1a0067069a05f81aec06f06890fe0183507446307507877d07953c26c297b85bc1a2b3a95b3641a22062f41a710f90649818ae0b9a98c73b041a356839ddb03bdfc81ec3f818ea07adb8e72b0418365b5763e72b0418bfa4c763a0419e4edc760906e571cec1068c4192f3f172894b821a04aac0069d41aa3064069801ae8069d85cc1a7906b901ae317606a945e01ab60697c19c19fc26400cba92057945981a223a05aa4019f9062d01a68060b0b06b0f0063f418a50b0482fd0e81b01bc9901b4585dd818b35652690b3061d9bb16462a4db53a0693614e813ed3ecfecb87906e171cec10db854804fb3b6e18a410ecb548041a5b9830adb53c72b042b5bf4a849e89942b9f88016e06ac9d0e20be6a82646aa2a0001a6a16d16806af41aa016906aac5ad906abc1a6b069e94069f41ab1741a35067c48e56ec4f019f83765a01818a2202d41850c01889a88ed0a11ad4d16994c875381a4150a58b020608910ef1a50f07e0001a6d069dd806aa85a01aae068d01a6a16706af01a7916a06ac01a7f06ac819f02385ba13b067dcdd55fc5062849a51a909d4c44428066f53ec8f14cc8e818039418f2061e82950bc18419019a6a43b72b0654edcac137223d066f40069a81a6616906a9c595a16706ae41aad164541a760699c1a31069e41a7c06ad019ed2355b7138067d0dc95f0032dccc1061f48d9686a7fb6281264422066c94c11953d8c8003b71c410ae683fb68e0100dca3204fb509d90986208045068d0fe5fd4fb4efc1825068e3639d9681852b71b068f614a81001aa334613a0689c1a6f4fb067fd0b909158a532d8a81a4cb63a0437250e017f17ee007136433009068881a7e066d40201aa30065411040201a660098544040181a640098542040101a620679c00c1a61063e00081a605ef001a7c068b41a600698c19f812b12e068f41aa0069ec1a31068b84c190678818d3b114818e006385181f941a215818e34d4b9cb418f8566567437c76210905372a06795c8d1c83b1d960107e46442655858e3f1066c803b7294100dca42076a61c241a9d765a0428c032e90816418afa4b863a042a548601db8e76b04296e0f1cac10ecb85807fb2dc241ecbf76b04fc4f003f01a61068841a34069b41a31067a41a2e069c41a6c068883fc4841a3f067fd44bd062c802618881430063a019b6066c93f950e18ac1067c14d518818af00763150401d884414330e846f470062993e13e615298ec10609d9a4010c84816f86f6095421806152dcac10085435040214c9c13ef6eb3fe52e065e59c8edc1831065f8fc03b2ea60162e4a53e10b3061cd99802e1c0c13e495cb62a07ae3ddac194da83a054861c2c10d9521804a8367ae1681001a21068e81a300ec067bc19fb068f81a39067b01a3c0ee066802dc1e96844ed6a419c187419ffc6ec1fc197213ada8ec7b045fd0a7fb1d8e410a900ecb6204032dd841001a35068ac1a37067d019ea067f01a2d066c419f6068e419e70e70e9068d01d55f1690188186f7f70b3065edff92f0180c3e21e66e24fa53f0608cdf8193377e066e9ba090db954804ea03aa552014af520)) (cond (Nat.blt j 10) 0x4012c23906ea41a34062e9bd91c4012106e981b2223a06ea81b6706da41b7823606ce84a44901b3b12b23806ea01a08d4c4f506a941a2600b852505f51a9d306aec1a716373f506b901b221f6324377edcb639051ad5fc02dd80c1821b60b041a62541760b04a9c206c9019a3068b9fe9bc0a85fa91acb9c19ed2e9363001b3406cec8c81b3212506206cb2a12d8ec13f6d9eba8a04fd0f894ee5369ce8185cb72a050389003d81b3f06bdc8bc1b7b06dbc1b3e06cd81b7f06dac1b7d06cb5c06cb08ac4801b2f06cc08b5d0fe0f9067ed1801af83af62a506a4192854a241ab13ec06b881ae562d1ec56dfeb75290402dd49413bc62e2793bd5367f22f294dba3a044ee535d8e813a83b500a83230419622cfb8fd01978439068d8c066d41af936828fd88a32b60b06129c86817b627a001b650ee06cdc3d41b730f106dac1b3a22706d8c1b7506d9c1b2722522306ca1506b9c1ae83e406ae81af006598d1e44e26a76f5068bc18f006be81ae1066c1bc018720698d88818754b26ab6b3fecb7690419285645656272724667b984cb72a0613298a8153d210d453ee43862818d890dc1abc721b60b041a2f83a721a0769f98ac100e1fe06c9c1b7037763e6b17e06290da7548051a69d72cac1007e41afb0eb06d847ec39c1b2406db41abd06afb73fb6e8100edcb306e9484241b75210904cd613294a8133b2f6064e72b6d9681a7cb65a051800083852d40081b6406c85dbc01ee06bd01b2006bc01af11f306bf81b6306c987bc1b311f106cd41b2306aec1b370e10af069dc39c2c0afcff05b11f19842b8197913b06485f8029db692ac44ae6604be6bc2be5b8a9cb54a04be02c018a4062d0947c94b762a0529d2d81ab1007ac1afb06bc41aed1f006bb81b6006bf41b3b1ee06ca82e81b3406ae01b2306cf17601a743f90ab1387bd6360e4169065d8af41961063f8af18f86fc1a7b6230a907a468157fc192a5be076edc76190402dd8dc106b841aa8066dcfbc406ba0183914fa86060f075eb064e4fb11d51a64edc86817a106b881860066881c0fb0006ba47b07a81aed06cf01af70b806be41aea06ad01b260b606cc01aff06ce01a704640e0165065c818fa125501a264c28cfd429c4d1ee58c8ae4d5e9301ab506afc1aa6066d6e31d528106b9418360db94380436e10e01060dee71d5281064ccf991bd18e4ee1468163806488182cdb7e76b05461d8281779064b42a54420106ae419f0065e76e398ac195b821a04006af87841aee06b881abf06cc41aec0ad0b206c941b2c1bf06aa41af40b513a0659c18ef0fa2419fb201e002a54d015bd5a947847a069910e0fa41ec4a02d81f16b83f0c46743706f2b543c5aa6f106af01a3100762050418a16f27340baedc7109064ee18a817bc47306aca8f6d4a81b52c71b0401b506a881abb06ae01b2a06b941ae71b806ba81b2506bb42a42982ac1afe0aa0ae1330658018e80f3068f8a986a41a653e35ed701a706280642a70c5d046345a16e8432253bc18f65a86f4576063d03d8606ad9bd968d0c41a50d8bb01a8720af5be1bd5bdc01b406ae81ab706ca41ae40a506a841ae61b706ba41b240a80aa06bf42a42b44c8193f0639c3c81a3d2a51a806990f897b1b069bd89c1c818d1f02b82c4a9b6a61ca41068e8186d06aa418f5350c0a385cb6df98ac1db721090454eb5a46f05720f2b8c765a05bc50b0190b9c197b6e0ca4194b831a042b1bc5bb9bc0006c881abf06abc6c81afe3bb06d0fa27f00edb71041a7ab7e762a0419bc063e001aa06ab01ab006bfc1abc06ab41afa1af069dc1afb1ad06af81a3306190442717e068e828c4a0193527c3b806a0f777c064811c829029c6064ec1aa027b5fd (cond (Nat.blt j 11) 0x4aadd631b20b05a006b01c311b52e30f31b11ad070a46d06bc1c0ba0dbce06aec18222a92ab00b620305cc6c82c17ff84a731a04cd00070c41be806efcaf01bf407094afc1c2c070b41be11a862446132b4704710a632c5e66a236b7eb06adda8c02e0070c01be706ef81bf3070901bf0070b81c222be06ef43b81be01a7070acaf0cb0cb41ad88dbd99f18f9180ca91bd1c03989f5dc50b05182d876a22097ea28cac02bf070bc1be606ef41bef070b41c2106fc81c231ae1a92bd06e9c1bbc0ed06efc6981c2a2bb06a6226f506cc0192a32b32c67b63d43f32946e46f0e527c45feccc4aa84b21b06ea10ca4176e42906cff5dbacac1da6eb2b042c653698e8167cfb763290698f2cac17e2dcafb7b04c88006ed869c1c2606ef4ac4ad01c21070903901bf817d06f981bb406df86941bfa2b63223235652ed0615f96ec67263443c3a146546607b061ed0d82f09cc1a7906ba8706ce253618e81d86eb2b05081952c86c133d696e03b2a1201feca6290402ac17706ef46841c2006edc1bae2ab06fec1be006ff82f81bf206fd01be306efc1bf62ae06ec0bf0bf5b5f36e666cba86209041b2043537a43e43f074061d0acaa61cca410b306ba1df1a99506bed0a01b2166f0873108041aff5ea943db2b069cec86c1edb210904006dc45e41bed06ea41bf417806ef05cc1baa06e982dc1bf72a717a501b7a7687775be5bd06be5ecc9c4d1c0150844106df42508420106e858c01b76103dcbcd9a0036dd981061ad0800372d8c13002a406f88a801be60b006fbca881ba51750b23c453f6690aa26133915bd81878066f818665a206cac18695607f67f4001be127f17406e8c5cc2c41ba42a306dac1bb606f9c1ba106fcc1baa06fb8a841b74065b02a4980e7625b85b726b1cfdc19a5ebaf65b0401d8854106d954f01aec0ce430070feb7619041862061d01b6557e160001b7f16f06f8c1bb206d9c1ba027d27b0ad06fa81b7029cf96d16cc99c33f3066841b6308187357d579061adbc45060e0027e06df81be916e06d981bec0ac16f27c16806f881bb106dbc973d5b35b2266eda721904fc5e9ddac1b610a323a4236f8762b61b050cddccba18f4183d061855a64f694a81a8cb65a0694b2c6c13f3edcb1090588402d840c106dc5ea0006ed09c89d01b3e06f881bb006ddc5801bba06ea49d81b7d06f981b740a306dcc2901b7607c233531008762404906d981b397a36f5763069f4193e06da01b2f068f819fe06dbd39de981b6a201c16cd6d10903fb64e0114196210eb11060d24f5d4a81075ba7521904007e06dc41fc036a4c813aa3a993da72a041a7520013507a06ee44e01b6f66c066a10f81af6004d01b3506db41e41bb806db99ac19c1aef0c02e9d8c1066981ae406bcc026913206dec9ac1b7806ccc1bb306edc1e41b6b06dc81bbb06da41e01941aed42806bf81b2166942706bd81b340712280666b934ec019b2066b517f619d896c823fa3fb3300c1ae3001bb24a45a94a14a2068d0013706eb44cc1bb107706da819b006ca41b2a1786418b3da7e65b07b69d824106cd8ea81a31004b41b7606eb81b2e06ec81b6306db41bb607307406d901b663ab066a2d948424142206be01afb66342106bc16875fad96813f33f432994d853a06535d4e8106aeb63ad9681067b41821068802ea0f69ca815a6004981b2706cfc1bab23f06db01b6e06dec1bad06cf44c08f41b41b6606ebc195a6ad06ca0efd8e9906b858f4fec1aea1fc068ac60ced99f5bc15ecfb9980aacfbd5a018243bc3e96687ff4a93e9cf2cac10049048c1b2523806ea41b3b06cf41b6466042b52b06a9403725081065f8fb023e6066a8ffcb 0x40103581c78d76ec2b04010d06e16f004060378fec210904011006fa00141981a2d8f086c1003064066cb6310904006b10306a07280b072dc9a85b63b05dd41bbd06f881be300317c43400323f064cc00c1c6b4fd003072e85e8a800081cbb071c8c80015c36a2fd0047c1832dd88241003071e81cab06ee00081cb2070bc035822c785c81c63071b01cb53655ca76825da90a93d4be83fec76090406d516f070ad9072bde5c1c72072adc588a81c61072cc1c6a363071f45c0b21d9877684284f32f8d9ecb8a05de018e806ea81aa406cac19f7067e80188414100ec765046f86fc1b2c57a315d81aa30da9218041b29a9c752a0404d01435c1c2516a072841c70072a56505ac1cab33dcb6210905d81dc81bbe5ae068941c2f06fd81aae063bc6270200088941bfc002228071f81bfa001c21229071f4f072941c73223071b10071801ca9070dc5995481c36339070a81bfd7f8060901a22cb76219041c2b06fc81b21070c96a81c2d06aa8032dd4c1cb7521907b1fd96c12ea0e20e693dcb2a04389dcc032d8841d7ec65a07fb188641005071f01b26005194c801054e700310cb44a00087cc32be004071d84dc1a65006071e81c31579005070a93f40101c29621003070a0ad00081c274f9001c691f5070984c84c41c700708c1c2c071d42c027e407d06eb42d81a3f0b27a04b400c901c62320071984c01c37322070907ac7d41c6f070941c34071a07cc1c2b1ee070884c82bcc9d6fdba44a8b8533b63b96a5066b818f80b9068f81aac6b36eb06eac1aad0619418706ef24183c06df01a23061d018e9063981bf30db81a88fd3fae98a41060fc3c8dd52cc3f01a81976061c80070d41c66070e41c3b070c81bea070881c602fe071907a44b81c231301f3071b4c881c29320070802b44a0afd16a3068f01ba95bd6e7063d9ba5bb47060e8edc2dc1b7a0688418720639c18e45ededcb979041aef963b72b041ae806ed8c8cec819aa06aa01aa96af6275efebaf76b060f2d8a810ed4e04ae94dc83a040070e8be01c3e1ea2fc06ff01be4071801c2f06ff41c671ed2fa071a84a829c488ae4b67d063c1b8c183d6ab06ef16ddb841b7e067951c019fe07b11ccd79c18b5240369510106fa836908601062f01af3062fded4186a0c0070ec7a81c29070f41c2c06d91af9ad41b6a3e93330189979d0ea18a81a4cb62a0437290e01007881bf42f21be070e01c27060d41bb406ed6a12dcac167c4b5064f94cc1b645275e2001c2e0718078c1c34070881c36070946f01bf306ee8bc81bf707188bc04801c3d07d0f82af6f363533e5fb72833f6ae06d8d9c0193d501be11c1b7406d919ec30621097a343e3369facac12b9001c2c0708c1c342ee070ec1bf063347033a6f133b6b17fa37637c001bef2ef06fd01c3f070ec1bff07a47546f7c60c1ae53266e200a863304a001bed070ccbac1bfc0784733b836006f94dcc706d80ac41b3a20d9c01b306fe41be92e706fcc1bea0f9070dc1c3a070b81bed2ec06fc41c3c06ff03e8ba81bec381bbb06e90ce0ce41dd8bdc89aa19a91c8edd1ed1f0ec42c51b04f0bbdf94db73a056e4c2db98eca7a04600a863104c80cf01b61eda7629069db2cac10b7))))

theorem ok : empty (outer blk 12 700 13 0 start).last = true := by decide +kernel

end CC8a

namespace CC8b

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,false)],[(1657,true)],[(1673,true)],[(837,false)],[(2748,true)],[(1946,false)],[(3567,true)],[(291,true)],[(1383,false)],[(564,true)],[(854,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8b

namespace CC8b

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1ca8fe7b046b419c19402a027e2a126326a27c2262a2274269266401e5e0e8559165ba973290576504560ea481dc1d832e152010085321061525cec12a592dcec100db960043f6e5a010fed96807b6e61e41a6b985a0692e60e81786eb2b661a81008e09a48d89c49bc9849cc7e499c8f01ac32e14e010fedc98041a83f6e9201a4b653a076db9d6c10fdb648042d402ea1c41edb87090419c3f6e9a0100db87507b6e1ce4112dedb732906992dcec11fb648752a05b07c1ff22200fdba4043f6ea601a94b73b043f6a5201edb872905b0ab00b964204e245ac2594c201a9cb86a054e1c82810fca948048cafdb6a06996dcac10ca6538040065965b72b0432590201edb720905921c8281006944e329b5d6c1a96d75b06e5b9d6c10fca6480432a59201cafeb9a0401fb17f6832e14a01db8e75b0402280601ed2241eb1ad704f42e032e1da011fb6e19641edb8759076e3a9ec10b21be0a4ea7532907b6e9ce4107e0088888479c7bc88c7dc7987907c469951360cba84807b6ea5e410b5583f6e1a014402619081009864404394261086010e5c9fdb8a07b6e9c241edba75907b6e9ca410fc9648042fa129d4a81865a72b046c725b5d6c10f9e752109054869c2c1dbae75b0432e94a01007b85cc7a86c7b6ea1e41122864a53b04f00a5323054007ac6c0000003c11eb16f1e51e70fed7680403b6dd41606800361d80100d876204036e1dc10f9861805717900db86204021d8481008764206a636dec1864ba3b043fb6a601340369d881ba7643905da8c86810fdba7807b6e8ca41006e46dc4f45f44f06cc3fb72a010fedc48042c44f42c04f04e41a05af72a61e4116700cba96041a41ac3faea6010ec24800eda750663fb5e81ba8ed7b043fb6a2010f986480438b6a190e41005c46b45c05f45b85e45d06a45ec6844c069c3952070b98da7b076e61ca41db9870904288e00da75306e1b5d6c10a31650cba7580401d4c9410e00e1eba73290448a5929cec10b30660af0a00a10a30c2a03fc4f85902982e02dd2864a73b04f005c0495485c82c10f3dba72090428c2d02cce863a72b0432e18e01005e45dc5f4f16b13e1611711200b5db9873905fdb98759044d803b5d541132060061062063064065066218750a0419819c1a01a81ac1b2e5354ec1b86d52b0432e506010cb86480652a0868100cba84072e354ac100ba82304013716f0f413c16a0f3170000009f0458c4f44c04cc5ac4fc3d01a03d41a713594e811250730cba9480432ea56010cba9680432ea620100cba9406a7fb5681fa9643907ea61d641fa9872907ea61ce41a98fe7b07ea61c24100fa98506a7fb628106f09642180421cc86015403b5d4410f800fe755043d2529d4e810c9864806632e9e81dba7659076e9d4241dba752906529d8e8108752180401d8c9c1ed5210907f9484241621750b040354c941098621806e5b54ec1d86e52b04b318e1d4a81002b83ac3b44983c43e82b43f83e252994e810ae0fedb98043fb6da01c4d753a0510e306d09653180402594d0179fd86e75b04258c860107fc4d863a07ea18ca414d494a853a0592a14a810be0700b80965218041e000fb0fc07f0bd0e00e30f60ea0ad06606406100ba973042c0d00a98640419418c18002e61c41db86439042c0b0a96538042c8bb96d75b04f0b30b51f2e3f9ec1cb9fe7b04032e19012c32e5920106f2592614e810650b10630ab06206c003a81cc3bc3c02c42e02d01d0285800a98620432ea1a014d40a30a60a9ba8d75b046654476e150e410a9854806e635d6c10600cb986804188006b0e20af0a906c0cba64804032e990164a853a0592a60e8106100853230614e5cac1db9832906db6616810cb985807b660ca415c00bc0bd0a10b70a40600ab07e061dba9759040261d4c106c070073fe75329041d76ea5ca410098723076ea5c241009870306eb661a810630720745032e9060100a641205921c868106cfe7210904b0a65218054861c2c1521970b042a614a010095325076639d6c100b98510432e54e01cbfed9a04006e2ed975cac1d65e72b0432d94e01cbfed6a040074063070ba4d53b04e7c0354c8c148181a00000017c107a07c07e06a062000007f041f01dc1ade06f0640fedba8043fb6e2010fcba18043f2e92010fcba68043f2ea2010fcba9806eb4c8681ba4d73b076e990e41dba8729076ea1d641dba987904035cc9c10a64218043ea61a010a98648076e190a41a9fed7a05921d4e810fcb86807b5c84241ed75329072e35d6c1ba6d75b0692e14e810a65318054e1c868100770194c8601005000003f0426194e010000002fc1000004f0401950d410124c010c850101044010c848100e3c10c8420100c34310c860100a2c290c860100824250c86010061c210c8601004141d0c86010000002bc1000008f04190c86010000001bc1000001f0402a61c41 0x772a5ca41dca97590772a50e41171379374621870b04f94325886013e7ca9d75b04300eba97047f41907ec78c04294233ea3722c606464a953a04d97ae54ca4137c2002e6154100985220469c04203f23fe423648321a05925c8681b83e72b07ae60ca4137033d17a1f100fb4ff82a59060132d00a964004db2e5b9cac11ed36c17600fac8c4dfcf88efcdf8fecfd4ef0fa46a436e1da010710ef381f098f2b6e1a810feb868043fadce0100edb77049817c4db83a044fc1d41a49c143b04c02d4c8c100b832707ae0842412c5325270789b07b818c1f01f42845d8a7003ae1541864a21b06d4fa8ac106200ef8fa8dc8ed4fb8dc4fb0ebcfa0ef142a417c0e3c9db86a041bcd237384dc02ea1d41611eba8709042afae14ca4112a267c6db85a04cecbe02d86c403ac3e23e80680feba68048d0680298588580329906011b81b2649821a046c2a62dcac100d9cefcea8e9ce90eccf84d98ef402dd4d4123d0620640b73218048af136dce8122900b853107136d4e8124280bc4284322ba98b75b044e0bb46bc03bc33f3b03aa3b6eba9879049bc9c4af6ea39d6c1eba8529048d4799921486812350c964180403b03393773a42312341e900ba733077294ca4122e00cba56046bc18c32d486010cb5318076ffa9e81db5ea2b04183fa88424100eb4e9ceaccc0d9402dd4c01402c002e94cc11f81be40af8032e3a63a932d36b36e3aa1f320588036dccc126c097321804288035d4d01dca973904036dd5c11f107c2bd987b53b0403273a23a332636736a1ec1310edca9db7b0429c7b832a61a0100c986404ae032594e0108037832133f37c37e10cd828a61ee96c11eaeba87590452af1af00dd4bf8deccf002190d41074381c07e06b43faea201eba5329047d07c85d2e63a9ec10feb968045331b6e96810721a60feb7680402e1d9c100cccce4d807b69d48424125e753a21b06596e8ac1eba21090402f132e2f033433b36d36b06700b7325046b06b89fcdc6db75a043fadd6010c653180403194d01eb721090401d4c4c1eb7310904318c4201638721a06ea61ca41eba8729046b802e332132e33e36000a87670432e9da01ba75329046e1ab7521090403ae9d4166a63adec100feba40469910fea968076bfade81ba96529071b69d6810c6521804032d3322f42f73313332b717b0e112a503b81944d003f6e08100b98620403ee614100fdb96043f661a0136192d4ec1864b73b06ea190e41edb5329043f6a1a01987db5b04b8001d4c8c10bf0fdb75806a7f6de81eb7532904ae36a3adec116316500a98bb8c88bf86d0bd8be0b94bc0b983f6e12010af0f80bc0bd0fdba88045a448cad479c4932a76e2c1ba9873906ea61d641c98db7b046ffb6dd96410b384b762a042dea12dcec10bd0fda848072bf6e28136a1add6c1a86db5b07b6dd4241edb75290479021d482011e5edb520906a1ad4ac1009ccad8ac8b84accbbcbb4ac0bacb8c1f44dc3981f81fc4d42882ac2904e03a02943a429819292e18e811b10a60ab283c0a8c2e61920100b8642045e032a1920113607307d00cb875042b82f03f6e520107a067a96b73b048bc79e52dd4e811bddcb75290402ac2e12e32b92690fb2b72b32e42a62e52bf07312d0bc0a00a112b07807b07c1a807d0a20a307a07edb8e97b0428c1e02f81cc1d03e44b448c9f3b5d90e4127ecb6d75b05527e2a00085325048cc92280720c2bda0ad0acba97209042987fc1a41a01981902b402a02a32ad2a62b92bf0711fd0f40a627e23006a0a427f0a3279ca9d76b0660f5cac1cb8d72b0479992e60e81965b82b04188180023d23c2b727d27a2a02b927f2a700cba86044843fb71a0100fe9750478940fe98680403f2d9010a5078e985329043f194e010a00fd1e80a6541804889521c8681c65d72b049a402a42712a22aa27a2322ac26f2722ae2a82ad702943d01841902a099b6dd4ca410e226806206417006506626006706906a0a600ba861041ac183b6e10e4100ba971043cc3f2e120107d207c06d878513cd141dc1e832990201ca9fe7b041cc1e41caa5add6c106c1aa00a8c9b01b07d8032a190106c) (cond (Nat.blt j 3) 0x47f005395263794e752a53553d5375625315335243ac07f4fb4aa33c0a21f016e4fe2603a22a12b93ad12b07517d3b02f35212fc3204a12a34114b55ccc4032991012bb17d33332e641870b052c0cb0a88329042014b0411fe92d48681a4b831a04f1a1403fad52014002e150017c18c04bf4fe37152253a5234be53953552f52952b4fc33407a1e81663a40774f34f62383b637a2793a5333469db8fa7b076e3f9ec12ef2ed2f81b04b6fa76439051fccb07eccb82e1486012ae1a32e42b800cb85404ae002e5ccc13b3532870b0468fb6e0ca412b64660cb831804d90b283e81905b0dfcbacbbc63202ab16d3232fe4a12fd4a2a53b72b076d79cac1173b53e72b072bfad681455013c53ed3fd4b53d0bd02994c2014eb47d2b72ef4ec2f74e647c27028adb2bfada812b32efcadb96a049b4bcd0d005234ac5274f94ad4f04f73733a743c33bc4dba3a04dc4ad803b6e9c12c03aea4c100eda9704400eba65043a938d1d5392d979cac1473014892953f138c5a10f032e9960143e39190328c8201334cad985a0403294d01013913c53dd2813acec4eccfd4de838d0df276e9a812e616664a320a051a8a46b013853d93893d12ec328c86012e018b13328c2b20a93208040254c8412c4c8032a4d41649521a04b2e72e02702bb3f9013d13cd1dd3893b84ebaea5ca410b9ba3e72b050b11890be0e5c8681011d12e13c12f93813a8ce4ce83fae9601129a54b73b04a9c9dc329502010ca5418049d1521c828123cc4db93a04ad50e8ac2a4edcac1b93e72b07136a4e811722b4964b83b0404e34682fbdca875904af88b4af004672f94a74b34664e34bf4b532b00b8760045bc3b4cac9c0cb0b911dc7d8ea47dcdb8cb402e61cc106d3a91e6dc9872905c0feb64804db4facac4e8802ea18c127606c3f81cee44cc03b5d4c13a208dc448c7d8294ef07c133b31eb012c12a92e11f6a52d4ec170e84ca3ae9d4a413a73b03aa0607ee9b94ec1011e50ed1fd2b11ccffd1d0236c3253b007e012dd2cd1f92a529d296a5ae16c10fc1ef3b207e3b5266474267476c4db63a05096d8f9cac1010dd28d1dd2ccd9529529d2bd2c51d91d0684becbf0984bf42fc1c0021951c14673790db86480436e152011b2706d4c3731b62682c4e01e0bf692dd8e8126ca98b73b04df09c8260c8601083b06e078c722b0643f4011f11f91c11e8e9e92dd4e811271b81b9db7fe5b04dec6e4ddcdf7f6d482413791bab83e52b046fb2bfae281011a90a92991b50a51a51e928919d1d0be0bd48d0db77261d6411aa43a2ee0eb33937d40effb6e9964106aba6ed5b05400eba8507aea196410b894a863a046d8e8bae18ca41b86e53b072a35d6c100e53250440a63218050d89b329b54ec110db06a0da4d9c047743a4671f7ca8fe5b04efcda21add4e813641a5010e91d91c11c91a90dd0e4fe50f9190cf45ef7261ce4133822d33d2770986418048b402a1908164a321a0402ea19c1c9dba8a07f6e9d6412b6275277dbafe7b04cd2532e8e8127864a721a04ecc3fb252013bbb86e75b049e4039cc941c9feb8a049e032e95201a54e73b049bc9d325ba96c1369009e90d0fa118d0a1190f9d0f90950ad0c8ab81c01ac4c8ab0ab47c86b83fb2ea010ba06d13806e06c06b07722a0fec96804e37a0db986804036e60012f82ac00dba9106a7661a8136438f4002a6180136a3a63a33703f53f83a4cb9d75b043ba6e75b04288dd4ddc1c8de41cdb0f33ab3fb010b10d0fed0a04bc18c3fae9201073a4b953a047c54ca5c2c11b0072648320a04e9563a601094ee49ad0d10a50d508cfd90bc9d1c0ac7c1805cc78c4a81a49f9d0db862805d27e060ecb987905900eca91049f772a5c241 (cond (Nat.blt j 4) 0x5ba9ac42e83ad4d15f54cd1e10d02e03b118138c89b6e3b5ec11b147f47dedb87190529d1fd38f6e3adec10b65aafeb73290459803b6e8c1dbeba7a076faea28100dba86050e4cb889402ea10c10ad5206793ff3be67c6284b71690a747e482dc3fb69a015220b500dba62059f51e17f4ffc3f46b58c4c00d98530434a51b367d62f4a167e4a967862e42263a468cafed6a051952846d108129979c06aa6a467d6ac6bc4aa4654352f74ad4644a862ba6db95a052999d58ae552e0ec10664a00645be4351149432a552014aba95d72b04790067b63b33700a9856072bfb66816dd019e19ed9d4036e604100db986050f7b6e5ca414785f043a018d1aa98cdac1a819dd9d02c419455ec0b65ea1eaa6b853a0429930f50a985380769b9d6c1623474438018c19b59f19e82b4fb05e43ad7f9b38798036a618198da94a071b6a5681c6da94a0436a5060100984120450c64108057d18fc3fcfdea56dcac15a81b03ff0da9648040419320a05061c82811b846b019fd9f99819e59996f41db6a7a16c100eda9507b6a5ca410a95218056e84dd6f96e025ea63b2b663a469019857f59a19b19a98ed9e97f96d14b58d03d17a8fb08cb6579cac15eada4e73b0713654e8142000da6400654edcac1feb9879042935bae5681018e59b18f99819897d9494e32a64c653a04cf8f6310c6421804f5e0a53b71b057ac3b01fc48c3b993698a8100a65210405ef63363c66c66b62d63a0cba5180432e94e0100ba95504bd402a5448100a65300402a14c810c6530804bf4bf80254c441538710a0588c2f3b6dc42415b22ffa93b71b076a39cac163a821a045e56eda9709054ea60a81821970b0405be62f6355bf5fc6296224a43e93a54ef4f14f3354cd4f52e15a91f50a4ded6b431002e995412e613f3272bc422018cc9d0a8cfc84f805bc6265f962c3e64a20f85a75f20b200d73250449f2535cec10ae0b20ad017e17e58d56e16e4036e9d815403b6e0c100feb85045b9400fedb6046f86810cd7993e06fcd9c02a1500147b56a1ea4220d390036ea481060471017d57c57c98a98817f96c98b90c1080f4274ba5e341384684d9c6894b5906118d86a6e18e8100dba42045983fb69201eda98790405ad5f75ec281a93fc7f4cdc9b4e90900865230426148601009652407b5d4864100962120578032a48601a9b852a0405a55ef00fedb40403b6e141edb8529076179cac1d85eb2b06a6e14e8156bfeb21090432a4c6012b7a96b21b040258c401016dd6f55e97932e14ca41008653004cd04ffb618ca415654ef00d8642053d96c83fb5920156d561017b97816f96c57917b0032a1d411702b13614e814f000ed855045c56a12cf729d4a41eda7509052e13851cd2e92f72a354ac1c94d53b0726354ec147513c064328750a05d016e969d6d16d96b52f802e994c10087530054882c7b614ca41fe85329055f772a0ca410086327072db616c1c9d854a0769ba16c11b10cb62180713698e8100ba6270520653108040194c4814b43e40c9631804a1bf6dc8241318720a04de252a0c681416530a04f0002e9c841a63b72b06529c868114b015f15bf69c842411e58e9cac107c416320a065294c68118057757356a5792e94fb569531870b076dc842414f70043102041d832504201c4da53a0652948681da5e72b04057f52457b00feba507faea1e41fea7329052c50b0ff10a805215603b357757b56d52057153e3e632b3e70fdcba804f909a803f72d810e93740ba2281a60b90b75335360614292e453700ba873046bceb002ea14c1dca8709072a36dec1dca872905e1ed1e206f4bd50242a07a478063013e55bcead5954f14e55c55d558c1bced3f9d90e413be4273bd06f00eba9506ea79dac106e47cd96e75b04d8713658e811ccdc36994e0152e00a653404be419403b699410f34e32f5639852a042e614e014bd52b4bc4bb4e7013b95a95a53b55914ad4e14c41901941981e2ea79d6c1eba9709046b8ec4ac8cd84b8032e99814a14e41604a44a34bc1314a54a64ba4aa0a9851805ec6d985a040214c441 0x418397ec6a96ab0e656706f7304670a44aa5634fe00b7323053a53a802e8c9c10a81c02dc84c100ba213041d5ed25b6dd681a98720905488bd04c5be658e886c14ff00182d060f5f94182f060c50fcb06726226876a0facac12cc34e7afba7210904029cc941864a72b071369ce815340fea8680403f69cc100fea7704006090183406081ef018287f906099e436073006421405ac88e01fd3b53f0f0674a007823e4e1936cac10fed8680763ae9e81239d87eb2b053dc999e893fe14e9cac12a60018307f57f87f97b47f77ff7f2060c5ed43f9d52010fc98680727f9d6816774ad67a766528492b99b99c12bdbd55e13983254c601c6fe75a05388692ea54ca41953a32b05d52e8ec16bf0782001950481066754b21b06e614ca41edb210904b8654f6cac106e0fed9580407a67fc7e34fc0fedc88055ad1ac3f19060167d64c873a041b534eb4e301e89ff1fb9ff5fe1fb1f89ff9f95fe9efdb95ed93e2e61cca41a975329041e53eb136a0e814e247c1eb00e87520403a5d48100e87570403add401753eb2b079d4c824156000eb85005d4ee8ac11fa53f987b21b05d4ec86c14a90642c320c82013ee00c8734050e47112cdd4e8cac1c8dba7a05c01f992e003a9d4816403fa9d416674b301f95eb5db1f8defdac0f9cc34594e418320a0407ab7ae7a87e776a7e17bd47f22f4e14686ae00a832306ea60ca4167b32a614ca41648531a050b598114af4a798eba7a07fae88241feba32905d4e882c164cba3a06612e8ec11390c98418050614c28101df9e85ee1e89cf9ee92e31b6a168143a43b1a92755032614601d98eb7b061529cec1854ba3b04f0087510054efb69cca41fdba32904a96da75a06636e9e81a75b31b04077577e76f7761f6c4d983a043260c60100b8313040214c481feb3109076614ca41854eb3b043261520101ca5e91e95da46997b94cc300feb750419d08d2a4842501c99dcdda9c9dd91df5e8d8d5de5d99dfddc5d9d7b0eac1954b8d917b58d93b40372984100da65704194eb45c46894bc2b1500a8651055bb29b6d6c12fc73a2e36264766644733fc964b53b05ccd99598528128cbe8cbd4d95c0032a59814a34a500ba761040329d9012844b14a6a86b73b0529d2a002618d014a82ed2f10aa4aa66a66c01bf1beddd1da02ac462c2eb4b12ec67708c8019d9e0062976776573b47d0a800e7523059b02b19d928d9ad99d9a4073876973677118bd98ecbf46ab54f94ac166ac96d53b059c806f673576676076e5bb5200fca848054d772a196412f16361a563d66666066fd73e52b0725b5cec101cf5cc1dadda57fdd9dcd5cc5cedbc5d84dd523c02e595c13784f732d00b983704036e61c116b07300a875704036a15014e500da754041c47c58a8a46d0a243c954b73b05bed1a002a614c10feca98042b01b019803adc9c116a101d803b6a1415265a44ff00dba900406e373c72373e6e473a72472172700b9860045801a12f07a403b6dcc10686210794e253000cba620402e194c100ba6570419c4acc1a6db7e52b044853b21b045ddbe329b616c101be9cd5cadae9ccdc9c1812d078878402a1d54163830d5ea635dca63290446353f362b0a63108051894c5c82c12bd01bd5c818c3b6194a415f66215fe63543f4ac01789ad1bc5c91acdcb1c81bd1bcdbf84c50d9c865b72b060edc868193b721a047f5b13500a8536058b82a14c60196a853a0500a83108056f54edc868162766a6dd8e8136a64e00edb53042618c6016255f800feb55058c5d42c1316520a058817dd0bff9d482415f10b752180406e26e06fb6f36ef6a36e3211f0b2b700eb723072a39cec1ca6e73b04a0a8321804a857f4c352fc01d884c15fa357b4e01bdd6adae9bb5bd59f5ba5af1af5b9c02a195414751a23fedca8739056e803fb5d0100b8655045a5abc5bd99654e9cac10be853b72b0402614d81ca6d73b057cc9949dd2d60edd8a81863b72b072bfb62815ee5ecd86e72b04039d49415bf83b752a056f0fe006ba6e06ad6e66e95206be6e46ab6b86bc66e))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x5de81964064a01934064c8192e0639c193e5153e83344f1164dc86439043fb72e017ab6f06ac63c0064210041834dca8629054901872864a83b05ec9ef5dc8032a18416a700ca965042e45e1eb86ac65aa7357a90f02075ab274061d56f95a569d53640c3817e05b418032dd52017b60ed0e82b817f00193b062fc1922063f1ba58d46a462cc3bf33c6a53a35f35ab5736320c3ca14ee8ac11af1b10018fd064e418bc063e81933062f58cc69da8d8957f5e8b729cca4100cba7605b9726369ec11873ba4e314029cc4c1731a20b07b68c4241173344803fc0062d818f3063e8192c062d403fb710100fedc204ed0c80cc44c19e98a832dcc6010c8731805b985881e1791dd4036e9541fdba20904187312416f4e60e7541804a9d506882c10018ed0648c18ad063cc1929063e418ea063c188c5dd2d87a73eb2b0619368ec11870f32a36ae3a2d98ea7b045e82f403ae89410f25e90ab5f15e05bd0018e80648818e5063c818a8063b81924063d018a7063f818eb62212a13f5a556e5e65e75e818caf68facac1c64da3b0659368ec127d6a837c16b17513d0627b7da7eb2b05df57b02996e16ec0063f418e00628818f90639978578978c18325f92c5d04eded5df05b69cec86c15ea5b95b601ccc18e10628418e9063e418fd063b418f7062f818a0063ec18e4063ac03fb5d8173c73e53d57d57e7e373b2fd0e64fa0681202370af5fa00fd8710448418018b36b50618803add5812481c182d72c00ba8550569432a14e010ca8528056bd0008531304bf6a0ec86c10018e0061e018e20be5250b81c80e05a70b00e12fb0b60e20618c0062d018e3061dc18f31210aa0b016767a13d0018f2062f818ee062d9ca018e2061d818e05337b97317969c02dd484122c0bb73173300ba5270403ae9541454e045200b3eda2109042aa19368ac12f40b90bb0ba060f02bc0062cc18b2063a018b0722063a818ec061c0186f062e818bc72c72e52d7b372b6089d7a93a83955b55b9ffc52f308f1cda40062c418ac0e400b8757043ea152c86c11272480018af0639018ac06398186b062d818a9062e0186c063a040b45aa5ab7fb7af4e656956a0b62ed060dcbec2a87265b6a168113b66e1310018690639018ad061a818e60629c18b6062d1c99ca1790036a18810b15a75a87f857b0a2d8eb75a055f19acbde94ec86c112dba8532904ba44d832a152010af983a72b058c42880062b418a0062bd690ddaeb75a040294c94133a01bc818a8062e018bc062a81860060fd2e8299bec756087fed5a0487aa2619354ac128299fb54a83b52b07fad4864101bb418b6061ec183b0628c18b30629418a7062dc183a062d5c814d94ddbddbe5c8dfbdc853e1df9bd94e02dd8844d16d55b987529054e870a0647321a0591d486810b8569ba521090419a61e94ac1864a52b0418207e406c3330710018a8060cc18aa061c41874060d018a0062c16d1d9aa61d0e414f9964a53b07b694ca41523ba532090661f696c1c87da5b04a00d986204321d0601074d87eb5b05ac6d874a06a61cca41221417320a040061cc18260628818270619c18a306191cd4186d061f5bb148948c4815a9b8db95bbdeedbb5391491da81d49cca9028d7b4183b57d00b75310429bfad4ca410a400e7655041cc1c403f9d90106f0054310054e504e80fe641804d276ebadec1107e0bdee9cc42416f864ea73a0558c2c407fd060fc18737fc6bb5e300c65440593254e8106c1efba95319041d5cb007f8061bc32e9c6016ee00a7311044fdba319047b82981d00061adfd050b46eb1eda754109040060cc186d060c0186b060d818377f27f3060f4186f060fd5a41cf1361ce816ae6b00eb56c4af4ef4f073523e46c5d49c600ba73704d98195b9c03f6e8c1253f57cfee8842410b5983ba2b042f80060c0182a06194182d0619dfb41869 0x100a654404398196931fedbe0036e5d41a9db75a069b6dd6816fa6393a13e5066a43e1525c86817b00db9548041974cb9532904197cdaecb9a04ccbb2dcca41a8cb75a040068e019bc066f419fd068cc19fa065d82f0193f0da98680567f10dcba68041d41b56dcbe75b04ddc196e64cb53a076a79d6c1983b72b0402d4c94162b7b400b852204ef402e615c1001865068ac19fb0689419b2067c019f3068b81a295837190601334065b01adca01e01ec9801f01a96ed7edc84390403721d4100dc855077239d6c171ddc8ec7b0432108601dc75329055065b9c91b00fec75057c8db75a05ba178d2a9df003b72dc169ef0193c67064cb73a05a06287b72dca41064d6a12dcac11294f119a859edca979048e43f729a010a641080699314ec10019bd067e0197f067e819f6570064e81b556605c18b2585bc1dc25904201234001830067d819bd066ec19f9067d019be065f419f0067e0193806706800c8651055b41a9bcc18c8ad55a6087641807b7190e4100dc6550771b9d6c100c864304dc3b714ca41064e87fc0372190100c753307723f9ec1229dc8eb7b07723a9ec14736ebea764390403b72d416a26af7a4763638edcb9790418690648c18fe984b73b05bc82a610601064a98c75b07b72a1e410fdca980400678419a9067901968066ec19bf065a419a66bf57272f1e5060b82902d82d51a428cf99a2eb4019233d100a853404bec18c9801901d57fc1941984664063d96d198c1e81a418f777c065fc985bb1df56e95a0192b7c036e98015bc3245ad06a1fcc6da84a04cf80066f419bb066c419a5066881964066dc1965067855b87841fd6063fce3d00a00b10b24656bb2cc34be07ccec4182a76f72b060adb8c182d063e4a6226e6060859dcbf0326186016610608add4c82416291f7618320a043258420110187300da96206ea610e417622202251f460cdc0066d019b6065edad0183796a321a0489c8a1a947b59f40065fc19b4065f0193b064f019b2065e418210770a80a943c6b234021cc8c10b832180402e1cd012ec6b70608418ed5621b5073063cc320c860100c8534040321958152600986360418ae009853404ec5cf9be9fa1c91da0196b5f47bc22a635d6c1061957e5fc4182c1fd00ba731059e879a9d4c8241001930064bc19aa065cc19ac065d019a6065b41f01f50c0eb41adfd5ce9bd9fd9a981a418bf4337be2e322828fb019dc0fca8680598d78c40646b07e376306598dce152dcec1c98d75b043a418b90e80019a6065b019a20669c192c066a0197e07807942c06742f2bf2245e33783a97f16f2628063955e589cbd018f17603f3063adac032a102010ca841806125c8281326c6d984a04c8000649819a1065cc19670668819a30649c1971065f419640730744273a45301a30610627ed060062d90a8ae80372e0c100cb8660432d90601edb6439047ed6e907b17e86e96791a51c2ea61a015fe0629418bb56edca9719055b97f13ca9eb7b055fc18e700987130418e4733064d87e1bfdcd15c418e27202bd5747222bc063c018beda8e75b0418ed062d8cbcca418b943600193a065a41979063f419777e317f06906a3fd673096e9ee4ad1eed9dc0065d8196e063ec18fc065e0196c065c81968064e6612a0ec17e05819c1a0fedf854062a8ff8ab99e47cd6c968ffae0ca413777a87246e06706ea72e33e72f964a83b04adc182b2b6634ba98709056e1cc76a7ae2c10628c32a506012eb4ac43f2ed2ee2f10018f4065bc18f5064d41971064fc184188fd503818a43f82a81ed5ac0feca6804d80dc5bf8b157c09675dc98329076dfacac13b937523c07a0983108040063c0196b064b4196671d3f036d7b553d5ebca9ed7b07b6dc8641064954e5c868153f562001929063ac1966063b0196806589864fb0714187b3ef27f1e45a336977a66208aa5ea8aa9ea1c85c800063ac18ea064ac19355e85b110187aa83b72b0565cfa9ac018c1a003adc94136c001930063a01925) (cond (Nat.blt j 8) 0x41b3306d841b3006bc81b65069d9dc82e418f30fe5ea1ab7ef1700ff06bd02e87c81a75061a42f01abd06af01cc1d02c10c81c8c06ad8decfb1fe885f40b5dc9fe7b043ac572e063e1b485a4199cb01a003b2e541984c73b043e02e6106013a4001b6a06bb5ce2e63b1ec1727164001b6806cc81b6206d9c1b2906ce81b2c14dd01aaf0b21a47e816906ad81b01b5bd4183d0f75e31eb069b81a70185f81d459c490032e1881a4cb83a041a7e183f721a013c4dc4cc006d901ae806cb81ae706cac1b6306cd81b2806cf81b3a06c9570670ae1a07e416506ac81a01a41a81ab1063d02c41a7e069add9c18e86f1060e43cd6fc3d01ae91e7069a81a6c170063d44dc1c06edcb879045e41c05884b9932e0e81069ea0c6dc2c112d1782d4cadc2c117812e379001b2306cf81ae206b8c1b3f06c81efc5803bc1ae41e2069941a67069c41a72060e41bc2947db8ec7b041934ec75329057942e14c6015129d60a9531806e571cec14a0063892a818e3069e4006ce01b2306af41b2b06c841abc06be81afd4ad52f5b47b913a0e906af86f01a3f066d01833501a86c32e39d6c106c069b9bd82a60c6011f1d4c824113fb1d4a416f5db9ec7b04006ca45ab2e60ca4116a36b001b2306ad41af506c9c1b2b06bc8c53d4a5527062241e8b6f135045284e06f3776fb539720a04da7b71c8241062001b2e06ac41af506cb41b2006be01ab206ca01b2406ca81af206bbc3e990601429bfb56810bb5a7076068cdcbc18b0079069e85a1eb04b50441b52069e418bc06999ae418210bc06ac46bc1a32068d03d4182600643170509df9924cfe54ed53109069b71d681135062e818f4864d53b07b71cca410fa4cbcdfa6db85a050d01a3621606c56e131cec106e42b0db841805b9002a18c4133cdb9e75b07b6e5c2416eba6b953a04006be4c0ea343ac006bf81ae806a841ae206bf41af006b841ae506be81aa206be01a04e9df83fc1a6c0dca41806932dce81a4c653a041a68062ac1a01a226fe061fdaa1fc02a95d82ac1aa017e068841a2306abc1ab20e437c06ae81c5edb1d4c4241e75310904f9fdd4c42413eded731090448c18a83fd864d73b043a436d906012e1344edcb709042fd4c6dc2c10bf001a7506b90372e1a015cba4db83a07b2e0ca41b83c72b072e0c42416ab1f8fec72090693614e81d8ec75a04006b8c187d062fd58992e14e81001ae606b84c06306d4aaec73109054c65c2c1b64c73b0592e54e81dafcb6a072e7dd6c1001ab206a901aa706afc1abe067c8036a19016fe162067942a2936dce8107d07f00dcb73043b69060167c5b1069ec372e5a01061eda870907b1d4c241b98c75b054c50ac0068e81aa106ac41a7806ad81a7e069ec1aad068ec1a7f06adc1aa90665320f37370b8067068f0032a5cc100c98710419e7066066f1ae019bf07e7af061b49b970da6418041a22501a41a9d25ec43dadd4c4241383941b41a724003725881a6dc85a0529e6132cec1060de1532cec10e72f906794ba0d985cb3b04d2f41dd4ec82c1001a73068c01aa806aac1aac069c01a7e301848ac1b49a41cc1a6b00a6532041832766531b20b04dffedcc4241765edcb20904ebb6a7edec1dc9eb7b04bc03f6906010dc98680693660e81983cb2b040069881a68572dcc424106173b068fc00698c1a65069e41a60068881a23069f848819a56ff0a03c1a24779060dde63f066c500ea98680419dc066ec548190032dccc1798ecefbfb1cca41da9ec7b040067f81a79069d01a3b7742333ea7b2de813e5932cec13c037298810793b844ff1dd0ec9e00fecb50419b2635066d019b5ec98329059d837261601dcfeb9a040068d819f5068e01a33069c419f6069b02b9bc81cc0372e801067d819a30dca86805976a065410804fac1c82d9042010780f02489c7cb7532905daaa772de811bb72cca413aca64cb3b0403729801001a2c068b81a67067b01820191149da9eb7b04ea00068a81a650698019e90689db9819c191ffce32a4019ad068dcbfe7b040068a01a2a068c81a3e067a01a63069901a25 (cond (Nat.blt j 9) 0x106dd65b2dd6813b22ba3b74b14bea83cb2b047ac7c001e43a123d0da8538040070d41c3b064e0196e4e23fa4e4064bc1b70001c390719c1c37070d01bf6070ec1c6d071a41c3606fdc1c73065b42e10b0fc8488fbcabc1911edc943904032a508106094032590411ed310a81b3806ac819342c1b26741bfb06bb419c8992f81aec754cb3b047e07812fe1b69d68106aed6067d50e96a52e0190036611010d9841804182b0c3729d6010670651e4101a85001c6a06fb41c64070ac1c3406ccbf729ce4107c06de41ba706b0d9410805b8d061cc2813ed06606f1e007c1e6001c2a071801bea0709c1c6600dca900478818ab0740e62aa00ca9620419eb30f3e457f0714ae001be60709c1c2906f9c1c63070901c3d501aaf06dec193d0f23bf0a80a127f7f0441bf1eba6439041be7067e860ae07a07110193f57d06298192a063941b72064ac8d41ba0ea983290593260e81001c20070fc3b89ec1939064981db73aa5a81231001a73301c2106f801be1070dc1bfe070f44cc21d8c60100b76310419353f400b63270486a128ee43a49d9f9c98ce1b70790fdc968042ae5b72528186dc94a04c06bfc8a819be423069ec18fb0c1982e373faea813b65714a0063001bb8070d41c2f06fd81afd063e4192f3b106ba41aeb0dcba98041bbf06a841ab12d5bcc47e29fcce067341b64581b72001a6906fe41bb7000002f041bf6070c81bb5070b01bf300c9645041b802595101069f01b68064a8fa4ebc2fceb09b08e47e81bb926506c22300dc86004037258014304713fa066d4fa01a018683ae5694780650dc9768046a81fc0325d1c106bd3263adec1069bc18ef7ea601abf06b841aa896a754a04031d51410dc0dca768041b38281b66001c2706fb41be806484e8c0329ccc1a73cb2b046a85fbb72c864113b00ba203069cec82c13253401d4c0c11b30d8530804943d10006fec1ba206fe41be606fb41bff06b9e528c868148f80f441b2e0d985480443a3320665fcb2109041bbc987cb2b04006f80021cc481548731a04d1aa983ca2b06506882c1edca20904006ddc1bf406fc81bee06f881bb506eec1abc00ba9850418b2ba96439041cc8b372bad6c1dcaeb7b041901999329ce8198ca75a041a2200a7327041afd3af06cac1bad4296350d9831806ea0c4241001be906f9373aea681164065a59325ce81001be106da81ba806eac1be706384182d069f41a6400a7323041a62427068b41a6006ab8fe819e21630a2061c05d00067ec1be406f941ba906da01b6906e981bab06efc18bf2211af1fa065f40326180107336000b873204d88fa1dc07b07c8900dc9640418655b23624fddc6eb5b044f07cc18a7dceb76a04319506010c9754804ac4da9d92e8ec1001b7d06eec1ba006e981b3f06ec01bb606ef018b606b3381f8065d41af71a623d541e941bd068a01af43d4e06bd8dc78f73ae9a81060841a6f069c4894cb73a04ab04068dc193eea731090773ae5a8106188006dec1bb70608402590481060dc8edc987904006de01bae06cdc1bb206ea07b85f87a5d84032e9d0127d1b27ffedca709041a30068be5069c2c106b91fec19e326c6b694ca83a0437250601001b7206eb01ba406ea81b3106ea01b6f1ea1e875cecfc46b1932a0e812201ac068ac1ae0062d49a08a1c84192f720066881a6300ba857041a2967c1b264ca53a04f9372b9d6c13b6001b2d06db41ba906cb01b7f06ddc1ba306dcc1b7006da981e51731be06b908a88ac79d3a968018a332564b873a041991b1cd4187d00dca960581a900dcb950448c5e41a6e1a406564cb93a05fc42c86900372dd41160068885f81f81aeb06adc4d6a131cec116e16f7b01720647b1521b70b06086dc2c118372a5a01067f5fa86997ec2881801a7c96cb85a052b51d489836a0c6010da8418048e0ed8006df01b7606de01b2006cf41b6300cba9004193d1b4a98c73b05f81edd3e06fc1aaa6ee7b4064852a089767ae1681a9cb85a04365486010da953805a814e6086816ad5bd0da9318064c6dc2c1001b3606dc41b6c06bd46b9fc85cc4882f04064ad0d8036e990100dca64044ac58c006db81af306ce41b69 0x40372908106fc01bf2072c81826065f53f81a7316932d4e812a30622ae0f1d48424106ea83d4c4cac0ab81b3106dcc1cef074ec1abd001d7a074801d64074f41cff075b81d6a072075801d76069c0ab01821772a4db53a053e9dc1af1af41d20072881bec06fb81cae0608819e46b6d7b0ac138fc5e9bb2e14a4177cb85c72b041cae5b6064d8aa402614941fec210906e0f086c1753c21b04031c84c1dbec75a041ce12a70098721058fdb85920c4281064c02a590201cb98529057c4ad00075a41d34075b01d6d063062074b81d31074ec1d3f060f819ed2b82b9071d01c77065ac1d2b00db854048bc1b2b072ec3881cbcec7210904183337c3661fe864c72b0614f1cac1b5dc82a043fb21a012e42b7ec821090660f1cac1072d82a60860106bb81b2dedb9829041ae9001d26074a41d61074d01d23075881af23e500b652306a5ed4ac1a85b52b044072c1aa81cfd6e5071f802e548c106b9da901ae6001d2b4c1c07ecca0182806da802e148c106694006dc41d37072f81cff074e81d35072fc1d3b074e51074b41d2906eb01bae071b9f88193906de9cc6ea1d4e41072812a87db5b06a1f716c1da87529041ce7a87b75b0591d4c681066d52881cbaedb531904192627f4b7148424106cb41a2706df0b909fea1f14ac1263481ca1b83c52b0693720e81260062065721b50b060f2dca81003073cd4980081cf84f6001b61072b81d2a074a41cec073bc1d210749c1caf074ac1d25073f4cd018b806a0738c1c7154036a5d41da9875906a5f716c1a97db5b07b6a5d641da7643904ea019a5070b1bed99819e8071a81c2ba97b75b0418f626fa97cb5b04192606ad81ca866506db09bfb6e5d64106bf019f9edc875904cbc18e1067d4197ea64b53b06612d4ec15a2864c53b072e61d641eb9875904036e190106ef8bf8ccc1aa01641b726106a88bbbf72dd64130ded9875904bdc9dd0983b52b054c40073d43981cf1071e81cbb073dc1c7b072e01ceb073b41cf3062916072bc1c3d06ce4b83b6a1d6413c19fa06d881bac0e30cb9768041c2d00b9753041b7a06fb4c06c9e61e94ec1466070981bb6071064f4be44f81e41974c9da86a07f661d641067a8d069fc3f6506010679fb72d4241edcb529041caa12d4ec14351710618549bb72dd64198cb73a05ccad42c1001c6c0738c1caa073a41cad071b41876201ca12b2ca98759041b3407080196c067b03b2ea60106ca41970064f41b34ecb53290661f2d6c1262065983f41b2f068bd3950d80072fbb6990e41225500072981c65072d01ce2071981ca9072d81ce00728c186f066f0bf85c56063f5322f070c01a3f2242fc2721e60719c41e7781a7a00dca9204372a520106c881bb8066f8a8419bd001ca3072f41ca6071881c6307280bec186c4d0063e81a3c2f926f22c3c1c7e0c032ea4810ab6b02f906c809e98c81c25001ca4072841cbb071801cbd072dc1c61072bc1c7e2f9061a913818f8068e8bdc9b41c62066dc9c48a8d071f09f81a7506ee45b0f06af002ea604106991d8c02a610c12be065e8da018ff068d82614c60100da9640418bc7a6a98dc7b05abc1a3c1b26aea4db93a0431fd2b61755e5a6cb85a040072a6e531cec10db9418058b98cd8d2e4f1cac11a4001c7b070d41c75072bc1ca3071e01c72070d01cb1072941cab265141bff2ed060f802a190c1063ac1a2d2ea1b41b6260070d41bfd0698002a1904106ab9cd8ac9ca84f8196a1b72302bb0698019a42a21bb1b11e707c33c069b018f372806efc18b20faa9db86a058a00071ec1c30072b41c31071b81c77071d01ca70669c4f10a4ba41b280f2065888261edcb739049c88c32dc8424107800dcba204186822f0075213041968063b41c2e6a3069841a2b4e5088a9c91bc4abc1c6906ee40071bc1ca8070b02c019630bd06e93663b1ec1464068b80071a81c70071e81c29072981c2a0719c1c6d066803ad0fc4d5088b881833a98cb7b05300986410436590601063b4aa43b40326110121bf5194c873a041b6921d23706b8ce08197e064f4a064f01b7d001c640708c1c7e072801c24071d01c7a060b41afe06ece1932cec114aec197d4e92b10fed94804ab6536a0e81270082bc8b82b80071801c7c071981c720718c1c3d6f70b200d9864066372de81a84cb3b043f44)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x44f81d7506c9418e906ee44a01dfa06ff1e741ca21ab076c50f18062f02e9c0e33f23f31a20e40779c032a60411bd47aa98c72b04ab1410bf8db4bec1c2200b8325041d692bf2e1069ec37259201001e24078c41e3b078bc1de1077f81e2b132071cc1de0078f01e3d133078e41e37134071f04e41b2006ed048c1df506fdd9da98709041832582f4fb01831072b41caf075bc18e317c0be077846950d91d50077e81b7c076b86841be41a6063f16a17076ad200c732506a531cec10a94108041be9071e418b306bb850d924c868106ef069cdf800db964804602a5b1d6c1a9dcb6a041d37b65c72b040076d41df8078c41dff0788ddc81827074ecab96c75b041cee0dcb948058075fe52d486810b4063fc0078a41e2d122076c41dee0789c48c1dff077ec8075f05d803b71d41077981fd7e01c6c0629829371c84241068a5ce41d3b3610ea772e2810b333d069cccec1c37070800077ec1dea078a41df70ff1a52e70ed33606fac2b03ea592013f707398a9c1d78069c4182c001e250fd077d41c3d076a81e260fc0789c1dab077b81e21077a03f81c6612306ba81b7e0ed076fc1be10c1c67da98729041d75062801f81b7a071dc1c79074e418ad767071bd3953dd3d818aa071c4182773d0da885e5fe01bed06fe01a6a321074d9cd00070ec1e21076a01e23078901e25077fc1dec0fa077b41de6076a41df70fb077cc1de9071d81c78074e018ac071915c41a237667fb06a94b071b93913d93d418a9067d419f606a9018267f573c075c01d6e6e806ef403b6e9413356a0063901d7306af9a841af976606fac01c840c1a64b72b041d69075c81c3f2fd7e1063841bf35ee4797300638ddbb60f9cac1074dccde9360c681075d8182437e069a660edc6c1f752109041d71066fb6e7dd6c183b952a040070c41df7077d41df9077e81dbf077881d7e076f03c41ded077a41dfb075fc1d22074941a7b366071b01c6e074b818a2070e959c19f973c7f107c3ab07d07681cf5fc01ec1ac1a645018a3076e5d99e841925441d6a541ab0320241ba33e9165a4c983a04de099a93724e811021680af2bc17307506e800076e41de630cfad4f1cac106f802b41d682ba2f2001dba076f41d7a077901cfd07480ad0c8e4f2e0a812772751bd3640b23b106df36639cac1075900077c81db4076e81d76077941db7077841db1a972109041d31074a819b206df01b7b53b982a0509cbc4af81db0061d8372e16017b50a632353b821a042acc836e39cac136b074f8a840333a6dcb5a041bb5074f40077a41db9076bc1db2075bc1deb076f41c3c72c7e1074d01baa3dcecb9819d79c19ab076a81b724f6ed987290660ec86c1367001de4075ac1d6c0be077a01de6076d81dac0bc076a41a4de01d6d067981c3919bd82074dc1d3131ce179019a85205e3073f80076b81de6077941db5076a01dab075ac1de7076e41a67332333073b81cf1070e1ef44f56881aa12372c842413f8361853cb2b065b72168136106dacd8d8b8d880077881dbd076901d66076d41de10b90b80759c1da7076c4190dcc1d6806ae8036e1541067bdee01901c33070d4dcc1d76075e5881cd4be18edc852904aa8dcb7a043074bc1d7a1364d8296b01be106681f936e7f9ec1074bc0076f01dac0b4a87db2b06a1f70ac15b8edc210906192c86c1b53c21b04ba4e001db7076c81d3c0ae076d81d7c062068e0c8c1d6c3ee36e073c04ea616dcac13e61a93b65a37bc141d26067a87cb2b07b725ca411b23325e598cb75a040076841db256e069b5eeaa7fade81001dad0a7076c01d75075e01d35075c81d7f0768c298e801cb8072ec1d65075a019af069d84a7ad484241cb52109048b81d69864d72b055e87b85210904032e154106bb0b8a93214e814e8dc8eb5b041a6407b864b72b041f0ae4ad80075a41d6c074b01d76076a01d7a53b852a041cf90085213041cf106ce8a9a5b6e1681065941b2cb98210907b661c241009832504c800075f41dc1d7f074901d25075ec1d6f075cc1d6277700edca504cc1dd41d25 0x41a8bb49dd51610f72cfe81ea52601a23fc4a43a70e7072a0c7019e5069d03ac1dee6c19e400edb57049079c41dee070fc1ebd190c01cf8073d41c32074b01960077d41d7a06bcc1dfe069d6931d4e81070dc19f71ff96c10ba072bc1ded00b9623076db94ac1010b47a80371c94100dc521040076a41eeb07bb41ebb07bcc1e7a079ec1eba07ba41eb807b841ebe1ed07bdc1a89b81e7c0b607ab02b41dba2600623f10ee3f31ef0f2074dc2f0c2370be37e069afb71d9641063b05e2931d8e810778d00feb848057073d81c28071f02fcb85e068d13077841c22201b385018ee069901c27063dc19e207ac819e16461c2f03ea50601065b81961076c58c61c2c1072d418fd0a96318041cbc963b72b040079c81e7307bbc1eb307ac81eb63c1a3f073c41c23266079d01c770ba2bc068bc3841c270e0066dc1df9063e8007ad41eee07ac41eb2079c81ee0079c41eea061609941e730ad07a8c39592371e6076efb71d4a41341a3d2ba074b41bfb06cc418e7063c01eab00dcba4048b02881daf3e63730698019ba070801c74071f018e2a4dcb3a041d3d074e89068ac3981ced94b321a05000cb32504300cb721042d02c90001eb507ab8ee45f4193307a9c192f001e6907b981eaa07af01e6a07aa41eb807a9c1eb41bc07ab4f8802e190010dcb648041ce606fe08ec1e69071b02bce071d0ac4f074d81d3300edc71041981a23079e018b9a4d653a0418b273f2c1a384bc078a6e1b1d6c1071c83ae19201068c2936d8e8100edb87055a41cb4079f01bfe066ac1e300ed8f1cac1063a0ebc5cc1de7072801e7d0ae064ac19250af0a5064a43001eba079801eae078fc1eb81b207aa81ea3181e7a0a7074b43f51808cc1e612a9076ec193206fd4d0a40ae94b831a042064d41ca6079ec19270648c0078f41e3e231078fc29252dc8681001e3b078f01e7c07a981eaa07ad06b88bc1e3d0dcba48043b72ea0106f8c1be400db753041a2c074f41da6063bc1be4076880371d5c10769fb71482410768c68ee1b14ac13e306f976e394ac10769c1db00649ee5b1cec10780a294b821a040079f01e7207a881ea407ab81eaa078c81e7e079d41b41e63073b81d20073f51064075c41be2067b82a46981cb000feda405fb8f0649ce00b762405ecc1d7f302a41c64071dddcdfb8187ea9dba8a041c6806ecc3faa1201201cf4073cd5ed5e81cf5064b81c7c071b9f85c9c1be3726076a4506f81ef5de41daa06da01da00963108043298c60106eda9add4e81775070881da3001e6906ec6a1bad6c106ed81bb3feb5209041bb3001e6707a8c5062078e049128878c7fc0078995cc1926001e254b6062881ce9001d3206e9864b5073a00079fc1d31078881e79079cc1e71079ec1e6f0798c1e6d0788c1e62781e34072fc1cf1073b803b6dc41501d6106ec819be072801cef7bf061d01b33386f81c700ffdcfedaa04037291c156c06480187d7b36f9feb7659041e0eb0036ea0016f61ed7bc061b0186f064d01c33070dc19eda96b72b041bb2067ac1938071a94a019ed075e01d677ab775075e44077a42075b01d6a06e99ebc1ba406ebdeb1eb81d77001dfca86b72b05eac1bad7aa001e6677da4b721a058edc8681062e419350678106588281edb6209040078d01e35079c41df5079b41e38078c81e3f0798d0078987074d01b2606e949066c419e00619cbdc1cbc1ed0788819e4072e83cc698df8186606794cbc1ab50708419e732c06fcbb72d9641073ac02e0c8c177da4cb63a048d46d4e90391886dc2c108795d9818670f01321a0001e2d077c01e6c078bc1e30079a01e3a074fc1ba0066b01e21072dc1cb532a073e1cf81ce7da98739041d2e1b436500c75350772e61e412ef1e517e06ab4dd81cbb072e01e23060cc55aa5b5cec1075b01d67071d4b9dde90cd0fe1b2d4a810dc8638040078a41e65077a41e26078cc1c67074b0ac48077e82a588601741d22074941dab076d10bc186896cb52a04183d2e2001c78078f81e60079841e3c0788c4dc1de5077981e62078d01e29078c04e01cb3060e04e41ca1069801cb5) (cond (Nat.blt j 13) 0x41a24001fa5068d8007ea0994007e9c19e0001fa67b4001fa5ecb210904007e8c7c0007e881c67001fa107c8c007e801f6c001f7f267001f7e071a8007df41a29001f7c324001f7bea7210904007de5db4007de06a0007ddfad884241001f75079dc007dd01e75001f73ec5210904007dc49c4007dc07cc007dbc7cc007db9bb8007db4688007db01dab001f6b221001f6a07184007da41c2b001f7607dd01e2c07bf41f7827007de41f7a26f07cf81f3b07da01f6107bf81f6a06ce9f07b065c41f2f534063fc1ee307ba41c341f2271065070f41d2d27507b801f3207a841ea406de018fe34c07b841eea068a81b7a00db9660436d94e01081de266966806e9019fc062bc0078a41efa07dd41f6526c07cec1f7326d07dd81f6907dc41f7707cf81e0196e07cb01b75531063f01ee007b981c311ef28907b9c1b776dc0f700edcb1049b41841c39074a41e7d07a801bf657743443143564507b9c1d3f069d110648d48773fada810fec648055c65e72b04007ccc1f6c078901ef507dc01f6407db89a01f7107dc81f3607d8099c1cc196906fc95cc1f2706dc14b018f707aec1ee1070b07a85101ee206dc97269741c35074950c10b5526d07ae01d2c23607ca81eb9064d41ebd181b66079e44bc1ee417507b981d672fae3dd6c106e84c4ff1e2964b52b044cc4b80078841ef207db49941f3326407cd81f6b07dbc1f6e07cf53068881af5070065981f24529063d01eb807af81c291e7daeb86a041b6c53c4c9959070c41d2126907ad01d28064c41eb90a98628041b61079d04a81bed4b84f3da9e87b0403fa1d417e8566b98fe7b043a55ac8b8707aec1ebc075dc1ebe0fe852806e639d6c100eb857076bae5a811b70771240dc96380473f8008e81f3207d8c1f6407ca01f2b065064ec1be44fe7e14ea53f0e3565241ef9063a41ead07acc1bfe1fa079ac1e6e074b65971cac1153ff73ee5a8165cb72a0437194e01001f3107cfc3f7292013261653aa008c81def07b801f3b07c841f3907cdc1f3d07cac8cc1f3c07bf9e064d01ef206ced3dc18e207a981eac06fdd4ac1e7a088d08070801cf023807a8c1cf707bd41bbd4e3062c41d6a07a901ba6072ddee94e069c1d2e0bc062c0fec186b2a8001f2307cd81f2a07c801ebf23107b808c81f2e07cf01efd07cedd064cc1ef14f6063841ea507aac1bf61b44e21f206ef129d2a08dc1ea207bd01e630799819e10a65262b346c13b07b85c06e947941efa1f40c1ce43864a207a8c1d25da9fe7b055b01eac312ac007cd88bc8c01f3a07af41efb07ce41f2c07c841efe07ca1b062fc291380193107bbc1ea307aa47c13d01bf41b246a681ba31e307be01e79524066fc1b3806ee92941ce40738c7d819ec4b7dae986a04fb260f9cac107aa0007bf81de907cd41eba22d07cdc1efb07c941f3622c5d84f1064b81eec062f01ea007a981bf15211361af46722eeda7659041bf9073a41e3d079800372e5811d1ed3ea592dcac1073f7fb2e1e410f607a9325b9d6c10629b6bfb26810fda64804007cac8941efd07cb81ef307ac81f2907c841f2f22407acc1ef007bd90064981ee44e9062d01e78079f81be91a743f06bbc032e6041381e60079841b2c5e90630dca838052cc78c1b76a85c72b041877062c93d81d802a60d810a93218048941e7007b88fb81e31078d01af80fb279b95c72b041ae70f464db93a041af1fec9879065931cac1064da54f1cac1daec96a075bb25681066d435948601073a0007bec7dc1f2007c847d81ea407a941eef07b881ef307b949e01ea60818f807ad92ec18a6079a81e7006eec5e50c41ad29c7f01e6707ae4f941cbb063901e6c079cc1e74074b81c61079d41e7607afc1aea3ea4204e606b851a8007b901ea307bf81db207a901ef607bd01f2007b8c1ee107bf01ef207bb818f6075c42fc1a6f074881eb5070d07e03ec2d81d602690e50778c1cc1ac19a5 (cond (Nat.blt j 14) 0x1013e41fbe0029e4538752a0404f764a821a0404f5076d004f464a521a0404f2078e004f10749c00a7d93c0f8c04ef648731a0404ed068d404ec0a59404eb078f800a7c13a81df2013a419600029ee4e8064f800a6fc865942810029bd0a1dc04e40a6d41c3c0138d05948281013841c6100296e062e800a5b418ba00296c06ee000a5ac18a600296a0a0bc00a5a4296a0029670768800a59803b2e8010029642f600296353700296307db400a58828200029600a5a000a4fd3d800a4f96a000a4f4282600293c4fc00293b0dcba880400a4e41eff0029b44ac0029b37b50029b200ba9750400a6c028b70029af07c9c00a6b5fa400a6b01be00029ab070bc00a6a81fbe0029a90778000a6a01f3d0029a900d98730400a69ca8400a6997c800a69403261cc10029a306cc000a6881f2a0029a1075bc00a68028a800297f06dd800a5fbb2a61e4100297c0778800a3fc1ee50028fd7640028fd07c8000a3ec282e0028fb0658c00a3e428a90029394fb0029380ec98680400a4d9bbc00a4d41df20029345ad002933074bc00a4c828a6002931736002930077b000a4bdfb800a4b8287c0028ed07e8000a3ac1e2b014d91cc007df01f3e0029630789c00a39c1ff90028e607ef400a5850f400a4fd1b000a4f81de500293f46700293e072e800a4f41e6100293c00987570400a4e80261d5410029380a1f800a3ebfae196410028f807cb800a3dfb2e19641001fe4fec765904007f88ad8007f841e35001fe0ecb765904007ef802dd9541001fbc00b765104007ee87cc007ee7ae9d96410028a907dbc00a29c3b2e92010028a526c0028a54a40028a307ed000a28c3fb612010028a007bf000a2801b2c00287e0a0d400a2f81f6c0028bd0d986480400a2ec1fbe0028ba078a800a2e428aa0028b807bdc00a2dc1ef5001f2807cc400a2dc371952010028b50d965480400a2c01c3c00286f0cba9380400a1b432ea0e010028e7eda97390400a3981c720028e500987350400a29dccc00a298196a002864069e000a29c68400a2981d780028a50a0ec00a2901b6f0028a307a8c00a28836594e010028a0074ec00a1fc1fb50028b13f50028b04e50028af074f000a2b81b610028ad07bdc00a2c41a370028afeda87290400a2b41d6f0028aeec987290400a2b01bed0028ab075a800a2a81ff300286d0d986280400a1ac4ec00a0a41eb60028a5a9875290400a19bb2194a41002864eb865290400a18b2e194a41002860ba865290400a0f80219494100283c069c8007caae9d94a41001f28007652504007c9801d948c100d9c021909410028707ec00283006fd000a0bc1f6000282e7ed00282d63b00282c00b53210400a0abfa94ca410028287bb002827073bc00a099ea400a0941c7b002824ca853290400a089e8000a084183b002820061f0007ffc1d7e001ffe07dec007ff41fa3001ffc07fd8007fefedd4ca41001ff9074d4007fe01dab001ff75ea001ff6fa7532904007fd01e2f001ff3073d8007fc82831987532904007fc01eaa001fef007532104007fcc0194c98100c800259044100bfaea190641001fea064880078ecfa8007fac1cbc001fea07bfc007fa41a6b001fe507bd00078d821d88601001fea0da421804007fa032908601001fe60d9421804007f9032508601001fe2077e8007fc4364c8601001fef0c9321804007fb41b65001fec071a4007fac1eb2001fea0c6321804007fa01b72001fe707ba8007f98018c8481001fe7066ac007f954b8007f901bfc001fe5263001fe4671001fe307cb8007ea41da3001fe177f001fa17ec001fa062100acadd504241001fa3 0x48c8cbccb01f752e8069f41e3e06e12f13a3eb3b807ebd28029330abc800cae0008998026e5232a4060650ecdc4b84becae0cb8ae4de4bacaec9c88bcab48b47d09e51c51ccfa02c81abd2ac4e75a24ad18a84ad41a38fdcb979041fe6fecb97904bf0a981ea4165074dc1c7d071f0588f951b8d958960ee60a81077801d731221211ff17122b325079c01e230a6a10cb1b614e810ec013893f8cd90b9b27f32936c37422846e0a2c8af0b987bcf989a4bd8ad89d07e88a90d90ecddc484ac8abc19eb1be4a43610da6218045269062e9b8037299201766a6cb52a069b2dd68107f064982b2f0f0663225013e49e8c90adcb847a8895636736f2234692aa067986e51fd3a463bd2fe4bd2642f12b126f075f0bd09f88c08bc5a84fc1e7c079a42b6e074bd0ac1d6b33a0bb0a0c006ed06bec06ec06c8c06eb06ce806ea06ed000afc92e400afc36a3f9ec1002beeba8fe7b0400afbb663f9ec1002beaea8fb7b0400afa76a7b5ec1002be6da8ec7b0400af99d8000af96a63b1ec1002be2065f400af8028e0002bbfca8eb7b0400aefc1c29002bbe7b4002bbd0a29000aeeaea3a9ec1002bba06ad400aee42863002bb80a2f400aedc1aa2002bb6732002b78c86eb5b0400addb21b9d6c1002b7407da000aec01b26002baf6eb002b71a86cb5b0400adbd3b000aeac282f002b6d0a2d400adf41de1002ba2064c400adbc18f9002b6e738002b7f964c73b0400adf61931cec1002b69954c73b0400adcc293c002b740a29800addc2872002b64070dc00ad8c19f2002b6e07b8000adcc286d002b720689000adc429f4002b700a7d000add5a8c00adaa61294ec1002b6c0a69406665e4002b70776002b32865cb2b0400acba94f2cac1002b2c5a7002b6a987ba2b04063d864ba2b0400ac9e94ee8ac1002b25068ac00ac901b71002b25070d0063642e018d56e000ac801e2f002aff071b000ac82196d4ac1018c25929cac1018b81afd002b3806a9c062c964a52b0400acd61ce5cac1002af40a9c80628579018941a69018901b2a018941f60002af1865b70b0400abb5fb400abe5eac00abe1ea400aca661ed42c1002af5821b50b0400abcd7dc00abc9886d42c1017e19069c2c1002aee0a4b800abb41ce4002aec0a9c400abac1ef1002aea0a9b800aba429ec002ae80a5e800a9f727fb6281002af70a9ec2966002af698fdc7a0400abd263fade81002af298ecb7a0400abc19dc00abbe63729e81002aed0a9c029b5002a7098fed5a0400a9b65b2e9681002aab86cb75a0400aaa61b29d681002ab4077f800aaf5936a4e81002ab594dc83a0400aabc1eeb002ab294db83a0400aab01ae2002aaf63f002aaa06cb800aacd93660e81002aa707be000aaaa536dce81002aae64db73a0400aa9a5369ce81002aa00698c00a9fc1cf5002aa294da63a0400aa8253714e81002a7e94db53a0400aa89936d4e81002a7a94da53a0400a9d01cb7002a730a5f800a9da535d4e81002a700a99c2933002a790a8881ae2002a726ef002a776f1002a7663d002a6f6e2002a74061e000a9b65329ce81002a6d84ca73a0400a9a6532d8e81002a6794ca63a0400a98d3d000a992532d4e81002a6484cb53a0400a98253294e81002a3e94c853a0400a8f2531d4e81002a3a0a8b653194e81002a3607ddc00a8d42a21002a34076e000a8cc2a2807fc400a8e8297d002a330778000a8c8292a002a310a4fc00a8c02922002a3184a753a0400a8cd929d4e81002a2b0a7f8292f002a300a59800a8d61e5d4e810029fa0a8ce1e594e81002a270a7e212594e81002a290a79c00a6c61f2e8a810029af65cba2a0404ff0a6b5932e8a81013f592614a81013ed925d4a81))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x10a0e82a6112c1549148d0f10ef69394ac107b8769b94ec100da840052d92ecea01d300029028caf0af41f292bf2e70a12ec33f326076f01d213ea0c1df96250ee075a01d2246a3680efeda652905fb02b710aea01f829b22690a7fce9400a20a12ba2bb07c9caf4b941fcba8cf4c901dba073fd88cdfc7d5530ec4eb41ff307884ef8fe0d983b12d53d42a3b00db725042a6d075a53aca0a0cc49470a0c802a1900106d0a6dc1b880a9cb276992811033a12644640b1802a63eda832905390ac81eeb07bec1eec0029b74b45f60add029ac0a0a029f9075b11f0007b06c9028250002ea19410748a98ec86c1475001e0dd47acb2bb08e8c3893ac6b4ac0ac41efd2b30752e03332fa076c01cf53be5f907fd82aa137f27b001dc1d41d8dd07a8a2b22af2b007bf0ae81d0afccc8be41daf32b5f83a72a52a74291e90849c28c4cc4bc4c43b8a8c28ac26a4e906cbcf801ba6001d81d01d4e98a990a09fcdcc7a07a492b90732be32a2ae2af07beccccc88036a180132f2ea32000ed8730432a04b53eb3e50718cfa852fe1ba7a44bd32243606de01ba1189fc3fc03fa1c410a8f81adc941d62001c81c41c0dbce88a89090790ad41bcae8cb4bd0c98aa8aac1ef72ad5f300edca604be138c1c2d06ca42c42c82ec1fc1f0006f2a82a907bd4accbdcdb4f841c3f3e61b64b9241cba06df50c41f2e072e51b8006f36c2aa2a72a807bd0ac81b0adcca8bc41da71b25f0073b41d330b306ee8006e06d2a92a62a707bccac41acad8ca4bc01da63225ef36b1ac00b87230402e5c8c148cd0c4601c4e429221be1b7074c02aa5073a8627a12e27823f068ec28a14bb4334321b43b50a09433292f83262e206ca29cedcac11b14a606bcc1e3207e9029e72730a8f8006a0692a52a22a307bbcab419cac8c94bb01da20f60760a2dc03a9ccc117e0b10c9853804bc4499b94006706627f2a007bb0a897a0d90743b0a3f46c81d2b073942aa000b752504c2a90632ae3212e8075f81ce33ac2a237b37537107edc1fb817b12612a00ba723069d6dcac11e20c2f0da41ff622b07f882a6b42a36b0a9d099cf80e952cc598ffc1e3f0ada725b696c1079a02a6d16c00188dc41de10a5e50075d41fed479429074e81fe700184180732732933e27c27927a07b98a91e2a92fc2e3075e46917890d02b2f0087522048fc923e23c1bf22d0c98528043e614a0106ac01faf076f51c42a05a51bc28f407488cc42ae607e8c1d75072f01d704ba0ac90296c3f24b9165271079e42dd0fc1ff548b301cfe34ed83e52b04e474274c96d83b041aa10a5d81eb938cf8f01b69933827627327407b809f982a32f62bd075cc5f81cb82ef2755bc277073e1a99737846c46e1ad0a3c46981cff32e00fdb73041cb8075b003ee1c414d242c075c002dd48010a59b6df9d6c1db7ed5b07adff96c113c4b14b04363e90ae07fb0d36436007e981db42f9268079c090da864804296b07f8c02a18c81da8e52b04a982a24863b52b065aa08681072e919c99c1a750a5a81ead618750a04cc652a18681005896e21a9d4a81c9eba8a07fae9d641009209b062712bd26126207ab8c987f0ba9616f0061c98d6a4c94436543b0a2f85cc2a61439073949ad2bc1e257a14ac2e706a851fc1ab03330f116e2b406b900189896a02a6026a2343320722eb06a802af53eeeda75290429351ef5a132d00526023d23e07aa89a00372a44126c2bf2a6074f0ae1694d9019f3 (cond (Nat.blt j 17) 0x418e6004e82c44e53894c510622704e53b33b85b22241c1dff17b06db81879071e1900da760051f0fcc1ad6a8196c00db726041aeb0d6b469419bb07f4a03e617c26b43a00dcb23049fc18e30003adc8811000ab709a96b07f8f852891952f14acb3ad3b10a58569d6941e6806fc479924775f60d6902067d01a6306bc8c588b0ae4f3a80abe01b71004d04cd3814a830a7a8ef0dec2afb1b74790abcc1872164004cc4c94a52801e664bf00763210429e81fb3be5e11d0c8ee8de41a630abe46d51dc2af100da94204036a5981061bb6bfb1a814301695fefec72190767b2da816fd2ee002884ad6ed7b52cd4880218c84106f9c19ea068e5972e0a81221142af143132b07bb04ba8e72b041bd0f09c367ae9a814290049c494ec41ea60a594cb4007c12646c46b2f1dcaec6b04186e0619c2ae8004901e88e4df0e80e84f00dc8660403725981edc6529041b672bd0fdc948041b3246e56f0b1f44066ff72f9dac10ab8918c1ffe5ac374065982ae64652eadcae76b04186000ff40372d9812bd00db6530400fa0f80f93aa4253ab6bb06c065d50a8ca118c1d7f36636233b32a4603b63ae541a3f40da419294713bf3a0074dd3d0c98bb4a815c4f327985a72b042c818d2e819420639429340690a5f429bb0a49029b056b0a79c2ae0001b83d8d9d5bcdf9637710193f09e0aafc18bc56a13d001b403b719415f60a790807ecd3804e400f50f336456c065c10dc194037190813fa117d35baa1681152f52ec4e04a773faa6810019d9729ca815b10648958800ef079fb5badd681078a95805d01e6c0da95480400ea3f73b12ea572061003a4184674cccdfdab0cdce9cfd8fecbecdf10d0be4dec90649052be2e910ddc5dc6f82b685393aa2e30728c6946a92e92e15c84d04ccbe08d0a3f10a41a90cbdceb86a04b42c5ea2e0002975069e029796429a001e0e63f33780648422e62bb3f82f837933f5240a4b8c1ee4ac00395932f37b3f213e3a94a337317700391c60cb8de8fc4fd8bd8dd82a7f0d2dceac4f4293b063fffae94e4133a17537100389a0e33ef3f42f40a9f5632c3786a53303a037542d2f237400edc9504ad8b852b972f03018fc1cdbc5bc5cc6d81d320a4c01b3753107ac4e889981c7b985ba2b042aba4b14af07b12b12a0a4d06808ad1ecfa0442448ae01a715e2eb8fa7b075bae1681015dc6ea5b0419280a5b800bb4cdb418f63673cc94dc4cf59f8ca4de4fa0fb4bb4db9098baccd0ccfaea0ca4142f0a0f029221220a9e4984598ba11e94c5aa25969cac10a6a422c1ae80a3d12841fa401036a063cccbcdad08f73eea681069a03ac2aaa47f002d82e0f8cfa0ba02a712b62ab4a3301d7c28c80db0ce0da019330639d0bccf828fd0a0b0b900326150123d00c9834054b94a0325486014e4079d428f3078cc1fee0c98218041dfd1f3a82b71b044e4ee445b30a6841e62c6db95a04cc43f719201061f400ae18032a60c1360074d0fd59c02a7665ca82a0418f53bf0030ab3b83bd2bd33e33d53436c0a3e84e4ce42063993a428f31b3471002a93a828f11b206e002ac2a8ea0bb8b98b90b8c2a01f302f336632d0778c1d281ee3f128346008ed8ae44d01b3753f002a82a02a4e9c8b09074ad1944dd2f4b88b8c1f2f2e52ed0a72f236532c077881d273f507da92c18acfc0ec42828da6eb5b041da7da6ed5b041dfd1eb36c0f2 0x56e49e02bc5f0de070b8202d59ad0e59a2e98c4241ed7520906e9d482410075203042bd7f0e83b69c82410b2899890d80174068c01a2f33a3b45ee0a037e074f44667007f05cea12c86c1061669665d75eb2b07697acac137a3765ea2af33696dca5a041a2b007d92f42ce60650a4007dc7d53e439d2f11f53e02ce506523a0a3007d87d14941f754ff06b0b3ec24f80e64bb0adc93dc2ce40acc88e4194016b52a0fc06a0b59c2cfa0065212057d540eb854805cd51bd489edccad4842d9486013272437a4065a0192806fc8706c80627586b752a0490a207db42c3f426281a64079bc1ef25ed06ef41f243a34282e7007c07b93e0bed3fc1f6f4f94377d2d42b6c27823300ecb73042cbd0625bb4f042d07136f060e35d7b0ac16360058c7b13d819630648c1beddcbeb7b049bcd1a82af2b00b0e8ec8ec41e6a5b2071d06e5ddd3c767aea2814094ec63a3670a1ac01e81604662ff4700a5a96990c53bddf0192006fa81af82c69802e9c0c13af101efc5e5081e8e1c6218e0dfc1ba60ea018bc1a39631b70b041a3a374016897f65b294e81081d8b94ff13b189c29ac007884e91a90ad08d1a0984a721a046ba5e72b058c41bfe06dfc013743d4f07a52f94ef2f643921006a802c6e2324ac3938d0a82c2f57d1c18f706f8402e9d4c13a65a662206df43841bfc376433edca65907b7294a410abd4db4f89da539538fae98ca4184a521a04fcc1b401b91314374ea77f2f32f043300eb875049069e42c674a51c2c285762675ed4bc4b537e4e806591690e8029220b2a0fa51f08b432dd92014be063b418ec00b763507add8ca4176b521a0418ee3ed84a761a0419801b41b212a0d406d8138c1f334bc4bd47943a0acc02ca257e0abc08801e7208de9d2e706680b802d5ba4db80063d41964065fc2d001b21b04e107cc52ecfe4b911dd0e02b2e0b2815fbb2dd4a41b75ec2b04032dd4c16c032dd54140fb02a775f6069edfdc7ac8d83faa5201006b06a86ac2cd4d41b12ec1f2b212b0fd8fccdb54c548c2a781795ab1e6094b428fd0ab881fb06ea36b77c0b5b57f401aa1ab3f5530178079ad2d0af4fc94dd6841e803b6e0416ec00dcb86054b09a5fdaecb8a07fb2dca4152606dbb6bfb22812290ad9400fb4214b476952c57b07b52e5332ba3fd422069902c3226552606e944238237965cb2b05a5a37e506edd7d81c610b594cf0295e5ed43fadc8241198006803e0688684adcfe81a610b0bc9881ba21ee267062d948c03b72cc14aa52d57707053352f4fe52807752a3fd065fc1afb074f402dc80c13821d4c6010cb75380480a7d01af60873108041ca1081eb91e047e06d2ed363178005e83c94a15c81ad4b81fba52552a06ca01e3a093ed27bd58cd01f4000eca8504700ca84204c90d83b29d4a4101281494cacca4037250810774771b9feb752904f06c84b0fec848053cc01720e94a12a8563214f429b3265076901ae81b30da754804329d52015b75713a513e0778019a3595b426104201ca8632906129cc6810dca84804016a0e21b83e847b7302a13e92a6063d8372192015ab56a4b5edc832907b721ca417aa0acb41e386e20c8310804c802a27069dcfeb8a04347f1bf0a9f8cab72bae2c1062a000bb071ca0e9c8681dceba8a07fae9ca41004fc5802dd3b54dd04f34ef4be0682763b93bd3be33436a1cdb56892e12c83d4cd47ccffcfacea01b61064fc1abb231071941cfe1ed1ec3ed7254b40aebffae1ca41116981d71953a21b05eb418e94a6d9eb86a041e6e43f06fcca941c6b01cc6c82c1078ac297c53b)) (cond (Nat.blt j 19) 0x10b1b13dd5ed687fb2dd6410dcb838041fbd3b26ac0aef49e0aec4982d71c86e52b05c9402a72a92024f06e70b0942aee3af0a0a128c01fe2a62a81c6bcef548019fe06ed82af500b8703042fcdfceb4ea588c20b08c2aec0a09928401fc2a514eb19a98f04986b4eec39d4896a14c11ad1b0cc59e4186a72a729776071c81d2e061950e04c42a3d5a7070c82937ebaf75b04365886013a95fd0da8628042e4bec02a01f80f71a93b74fa4f44fe7a20b69c1a96c92bd2c92c57fd1d4b66e288122072e41b61067e01ca206ec01b205360abbc1b7d32e52ea85b72b0425a352b46632c365061941b2400a809f82bfc07ffc5e92a129cbf4ddc29b907ff8efc036a55011b35a50da521804c92972e0a810a0b35bb296814fb520063009ec9e56ad2ad39538819e15f20afdd29c1ffa6ed4a34a233c0a6d01ff906f88ee86bd3f16852e75baa56814f52b777907080bec01ef2770615a94a85f646c0999529c3b82d7e77907cf42b86b01e374e057f52207ad8af0f8802762771ee17f3ad0605a84a75f546b6684a862a4a15e74a54a60ed0b5f42b667784f52e4701f3c0acfcae019b613f53163f00db7560436d4860162d608c58f8cd5096ca75a041aa7292f01c2c2ef082ce3018f0ea53b01dac6645a44a44f11d48403659081579d6ea75a0446bb6bf075b26172cac12fd0d98538041c223272b1201f2e2c026d07a80d811e81a74632009b4cb4ab939cac49e95bd3dc1c20076a41d802a148c162c065478079f8026b26a2ac2b847a069ed78c1ea9219991e01bfe078a0ab41f2a1c237e2af6b956d067dcecc03b4069c15c75ba61681d6ec85a04de4b93fb2cca41006f4994aad38d3901bb7060ac2a274f0ec8fb7b04aa45069d41ea3ba98529056c4eb90c43b2a5a0156a62500eca87045c401b82604be06ec93aca952fc1c754f400dc862053b0372586016382a40a88018243756305624ea4a74a52eb068e01bf70698caf01a3a068ec023d1b52ab4bb3740dcb7580419e81710abd41dfc0608959139c5aceb0ee0a8419fa3a74e806ef8ba41a3c0758801b323b3724b50add4032e60012a856c46b5b942f46c4b862600ecb720419e57ff069ed18824ba07ddc2aa83e32e61684e55615b216d467006c08e12d81a237fe36f06f9829fa5ae4666b13214e406af13801a26006bc8dc2b81998e82d3e0b6ac5812d4db95a159d589ff4dc41e4190a94dac19e30635066233ff08f803914e93f02d270a6843942ca7008d86b8db447660b2994cd7d029a03fc2e50b49919d9acaac283adcc8241065ac28612d4868146d0e7001f7152746507d008cc6a88c84ed2c14f5f2a05637f80a90b4e419be7818cd99f98db14f0cfd5881858d58d8da52c41ef82740719c9dcd888843a94d42fce80f8450b48918ca98a9c1f17bc19680659cb841fd8ed486810ad969dad4ac166562f537065a9d8ed4ac107d4680e2008b88bc6989cd2e54c58916b402dd48c15e10658cf84a8d79123625c38c55ffda7eb5b04029d48c1a75cb2b042b8df0406e981d3006e902c0022a1a13f1079f01e7a102f01c02f83078f19c61294c6810ef2bf06e9002286766722be40e94017e66b66f43c43f06ddc1b7d62806e8989218f2cac1008905f08944b52894bd12725357ea07b0b4ac19b040ce14c9299fc8cf94b8cc54d02d7833b4a3068d53ac02ea59c12ad0b3cfb72d4e41349901c372673321f10ba5254ad (cond (Nat.blt j 20) 0x4e6610b794decdb02ac03add5410b7f5eddecadcf94ac196cb73a05db003658d013247614f71c473543beba750907fadd42410b6800b86e52b042c62d9feb8a04594c980664508d518c32dd8a0193a762a057f989c2d7a00ca4a848c969c2a918111832dd4a0100ba75705ead6ccfd018ed5705b20cfcdae549d4d50b8df02981a3c96cb72a05094032527d088b90f15fcd0b0fc3b1081d95d915b98c01a3a52537a009f0c90c0a522d5a243b069fdeb1df41974099b41ab0063a9480fb50b16c1d90032527b115e08b168472262927296266f943a0a4069f9df01ee97ab5fb7a87a957d5b225d89ddd0ac2bbb501e3008ea8ec47a16c5ed82b6d06bc4027a0d5dc8ad680622525894a0a37aa43e7a77a843957c0b0f02c3b0b6c46e8df0dd46f84e8283fae9c24167f425009e0c80772a6236f62294370a1069edde41ee621ea10f0db95f81a6406e90eb418e606ab19a56bdcfd0a252a14a81073a41cb300dca8404eb06d802fd27511c9d881bcc8990d01f81a7877607b8de957d4536b57b4a894cb72a05dc01b30d9eb76a041b7f6643a806a9c18e100bec9c9bc088d0c41ec1a7577307b8027a24360bf4245785791a74a34a50aec9db85f4cf01d2f06cb81c764631b252a3a806a9c1cae00bec9c41e88895dd0c018c4f01cd3a9cb9f0738821eb1a637e4e15626ee070a5dfcfcc1ce76b14ad00be89c1222142f0620724e972d781ce10ad9d3adc9998569c4ec1e55c95d97edc8877376fe4206be24637d4bf6558d585df9df41fb806ee41c280739b2a39d6c11313f194cb52a06132d4a813f96ad1f81a4673366082da41ba3a37a85a30b5942b3f00dfcd9c2c2d1ac36e1b012c07200bd49ac7f10a95b4036a51816f8073701b18ed6857d5cc4fe835d7d854a92dd4a814f1357cd4901bb2070842da03e7009a02ce8a4b852a041bb05f100bc0bb89981bddcddd185f206bfcda02caf201a12fdc8d4072dd8dd8e47dd5b01bba0da99dc0fa02b2106ff86cc0372e1013742bc1a516a33c00bb89902cad0c032e1581072e41ce506ff8dd8ae868c5a0cf002ea2625ee57247d47e0feca48042aa256f139068b5df14fb27ae1a810b084dcc02e923f441852e1bf0d072c18cdc818c15d87c0ff84a81a159458c1c75ecbfe7b04a1203e03ea67e66424dc41ffb3bc5b34f90da92180475e86ef11da818c3f4cfc2bfe4aa1a2068a7b2fdd6c1a9cb52a040a9b752a06529d4a815e400b848dc6c45b0d9129d1cd4a1a9c1cad008d879cfd54e047af7ffb2dc24164f942cb53b7675071ac75d89802e1d4c153a0b5ac1bef4bc0668dd851c1dbc5a46856fc02bb2bd1554ac6f062456a713ed6ed48dda51f5bedac0f8dd881a367617606a173147c0adcc2cb43601351ad0dc8528056f7b23dd6c12f72767b21a8107180cc0ce42a2b008bcadcae582819ef12b12c5b952073a57e66f4b73615e85e21a90a0e16e8b2f56f00b6c11dd6984ecb750907fb1d42414f500ad88b0ad07067b13f55ed2d04b85b16d84a5cdd9b1794283521bb42dad4741285bf33e1a65b72f200ec75505cc93a036e08601113cb67b2e2815a30608ee31d8a816b33b900ac4abc89c19e75b1cb75219053dd5d448dcc59992b96fc282fa96b53b05b982da646d5b833717f5b02f200eb75306a62d4ec16be 0x1003097a400c19270025e200e88be8aad2e588048c2a81fc1ec1f018267614317b70686314b622471e95206e0609133da9599d68835f70b2ecde42cb6406e94b54bcdeca941d30231088e8193f0fb45ffc03a12f92aa5ff4b81220a907e07a07b06095d810c1ed9106d0608d209b7a406763039a919996857d82cba3783d4b0a902cb51b937a5fb0b2ec2e300f6620076d48f42e690747fe00e80be01f41998bcd6a36655a01210a8079401b0182273869e8caa57f81cf23ee076f81ae4301bf594a621a04696cb53a04193b3a87b72363a70dca638042e760a00acb802a18dc1a8c863a04037a2f237b0fb2a34b10a20770730747fe73942a5f83e8076e0606fbc28f806af9477d5f40b2d01818a4767d63f57a0b8a402e1894124195fed2b41aae211d9fd82e2936a00dca8604d9c8c02cac86cb72a059f86bdfac6dee9f94ac100dd43d81f41c81b850617f772d6d8912a49f92b01bdfe5cd1091ea93f94a418847f200dd0dd8bb09f52ac3d41f01c41b41b9fe1ccd08dea440607f615cb1a6234a87693e25f226622153c4fd5284ff061edca75905fc01db1dcbfe5b0403713732e93722ddd01e576204a50f227a4a806e06a06b7f57304207a642143d5eb5ef0a0dc28ae0b0e8ecced99d098c7f92dd2fc1f2d0b0a41d2a0ae889729a73b52b04032d4c014e93f95234e14fa4e70a1b42dbf06a901ba37f00a1bc1aa946c46e7ec0da8218055f369f94ac100a862104ced5c769b94ac10b1fcdd13859ca98f14ac11aa5a31fd00da4dacb84da83a89c92801c419818818dfb5ca179c7d9485cf88ed4c4f5f847d1eb3f877e00b521305fa9ed41b7b13d47d4ba06d9c03673692bf36806f064060661357d91ec18fb1e9076bc3a09c11f8185fadc98fd9df1cf1795799e8658e94ac16a7779141d7b3ab6692381f34a952e4fe83cb62a0519402d884c1069e5ec60f2d4a817e506dd84e11e12d41b6200d8838c9ad1e41a9f6dc7e67213f177773739f90708286c46b7b60afe93addb865ea499994a802b9361183881a5e68d7e377b63b1d7c11d418f526a478007632505600eb76505ee802d8c9414ed76a097998ed98949002b533d0653ab2665bb0b6b46b45001919558c0d4919402b333b33d0636143a90bc2645b95e61588978d4ed9b199828bc00d964404dfdd9067bca94b52b06a5ad4ac11a80b762c24e46100abccdd7882e09811b9f51045eedbd8f99db1cb16c42c715b563b5e34ff424063f43f659201)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8b

namespace CC8c

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,false)],[(1657,true)],[(1673,true)],[(837,false)],[(2748,true)],[(1946,false)],[(3567,true)],[(291,true)],[(1383,false)],[(564,true)],[(854,false)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8c

namespace CC8c

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10802262292682272672a22a02a1582b1012b1701ed3cb98cba7a07b6e9c241edba739042f21969cec1854a73b044d85c8261502015d9529c2c1dbae76b0432e99601009d87f07f49d07fc8f461e325200c986404a2320c96548048965ba3b0402721f82741f9270edba879046fb7261ce41987ba3b0432618601edba329061a8c8681009a49b49b07c9b0c8887aeea61ce410776c01f023726b23f1f223165db987329041a170986528044f8026195010c98658044b39d950e4112cc98db7b0419aa52dcec17c32a502010ca9418043f2a52017802550081121a9b865a05951c42c1654720b076e39dac1edb710907b6dc8241cafdb8a043f6e1601854b71b06a16dcac10ca85480401b92302341f91fa1ba2320fdba980432a61a01ba987290403f6e9010fdba8806ea194e411e80fda868043b07383f6dda01a98db7b07add94e410feda98076a3adec1006ba552dcec1a95b73b0432a552010088c8886a06a87a1dca9db7b046e802a61901edb7329046ee596dcec10a965480401a31a11fc1fd1ef1e21a41a21f951500edb9507b6e61e410710b98638042e6196010a4504a402ea5cc1edba9790772a5ce4100cb975043f6e92010fdba68045c05c772dcca41a4b983a06996dcec11ab1ae0ca6548072b661a81ed98539044b82e615201548321a04017016f1ea1e61b016e1e41af1710fedca8043fb6e20113513106817edca9879045e8032ea58106d06e06f711745ede06c0a0964a73b065969cec1954a73b0420059c5a46a07885a070fed7680663fb5e81d7654390403e619010f965480401a21a11601bc1b81a81b716317e1621b61610ad0750744871714d406207625513f404f85e05e482c2f42f82fc5dc2e038401d8c4c10e114d0cb8658076e190e41db8632904384388013c1b71b31b2376e61ce4116b1720043204076e61c2413429003b61941005e04dc4e05dc29829c2a36e194e4116b0a91710aa0ab0ac1700ad0cb8648042bb2ffb62810b94108042942ac01ad1771a91721321731791a113107f07e09542180432e61a01b98da7b0769d94e413f6e61ca410630640660a706706806906b16206d07d0ad06e07cba721090459218f5cac1b85d72b041b41c01cc032ea101854a72b0432e15201006804a05ec49c6845c45f459849859c5b45d45bc4943a83b83fb6d2010fedc68043fb7120100fa975044dbe9d94e4106e0cba7680429832ea52010cba9580432ea5a010cba98804032ea501fa9430906a7fb5681fa9543906a7fb5a81fa9643907ea594e4100fa98506a7fb6281fa9872907ea61ce41a98fe7b07ea61c2416c32e592010098656043f76e9cca415ee535cec1b95d73b072d35cec1b96d73b04188254c860109632180402550481fa94109040194c9410f80cb410805d948424144184261486013c18ff9c8424194a863a0754f9cac1d85e72b06ea35dac1b4d531a0713614e810cba85807ea14c641004b43f43dc2d83d839832e55201ed7653904035d8d810b00ea0eb39951c86c109865480594e1c2c10e5ed8653905961c86810e909651080425904201005310004397b5cc4241b9d864a06529cc6810cb94180400a80fb0a6095410804259506010043100042e7b58c4241b9d865a042618c601ed8643907b618ca41098641805058c8281003d41ec3d83c81e83c02ec3881f41f03b1f0790630fedb68042a36ea5c64106d0700a98638042add0098713041bc1c002194c41653871b042adbdba853904014c84010a852180419432e9920100cba640592a60e810cb654806d975cec106a0a40a540195042010c65418042a150601854973b071b6616811832e6160167b6610e41ed98329042e6106011800b4db98439076e60ca410a9841805060c8281001f9d0af0b979f0704c1e03fb6ea0100a98620432ea1a01dba8439041b41bd80fedb98041d1521c86810a8410804319042010a9854806125c8681db98529071b6612810cb984807b6614a41cbfed9a04040e0a80a90a50a306e341d76ea5ca41009872305a7c184294c8601dba9739040261ccc17c25cc86016924c029950010600cba54806e975cec100d732505b71f781800000005f041bc1dc1ec1f41e400000fc1000007f041e8180000013c10660fcba18043f2e92010fcba68043f2ea2010fcba9806eb4c8681ba4d73b076e990e41dba6539076ea1ca41dba8739076ea61e4100d73270421cc86010fa9868042a6192010a9865806a7fb5e81653872b059521cec1ed7320907b5c842410a6541805921c8681415320a04299042010041401d94d410000002fc1000009f0401d94cc101454010c85010124c010c84810104410c8420100e3c310c860100c342d0c860100a2c290c860100824250c86010061c210c8601004141d0c86010000002bc1000008f04190c86010000001bc1000001f0402a61c41 0x419c1b88fb1975cec1fe7543904dd81d8f9eea39d6c136636736836a36b36c37101094fb44cd0a4fbceb8eb4fb8ec108c02e5d8010feb768041b81b0021d4d41087541807add50e410673b907d22a062281841e4190b07b2aa33433f00654120418b1b6e5681c6db75a0432990601eb95439048804882a55060106900a9854043a803f83a23fc3a13e12340637c184ec48cc9f8188e109c832e58e012210098632041bcca9600dfcfb4fe0df8f9cfe4ef8df4fd4f945cc8c05d09ec9f0a900372e4413488488baea50e41eba9729076e7f9ec1387f44831b6e928136e3ae36f143e4dd002a5500154a321a05525c86811272b800ef03d84b4adcec0ebcd8003eb3e13bb3ef3743b43733e54943a45c18ae939cec10620602fe0f4a4b973a049278dcb9879072e7f9ec1dcb972906a6e61a810b70b98648047c0494abcd8802a618013353a63a13323383a7eba8439047e8cd8cd4ce8ce0036a3e536c3ab3693aa3e123b0cb965806e63a9ec1eb98539059ea76539047cc99c2b996a60e81331eb98329047d403ba3bd3620e80cdcc7a4f1f90cb97680403bc3bb3613603392879c8c87dc03613ba3bb3601f20feb9680403b6e5c1307c44d08ec3fae9e010790feba48043fae9a0100ba9710449002ea5841184331eb987390772e5ce4122800eb4dd8ec0cd8ec4d9bae5cca41187887846c41b86bc5b05fc6981e003743343af3a13ab00b98600692e18e812bd1e0cadb96a047806c87846f0788bb403323303ab366654973b04d8881e400ddccb8cb4ea4e94cc0dbcdd42d7b2e61e411ae48cf46983fc1885dc2cc9e402e595410feb958072b6e5681549863a0432a59601009654207ae61c24133c13b13d1a200ba731046f88a01b83983fae96010e6a54b73b040218c9c10ca5418058861c2c1549621a049baa5adcac1db7210904033b33d3762fc2fe3773752fb3730a34ae61cc64112d2f312512300753130595cc868117f125403f8a9c32594601162087521806e5950e411260e2eba873904aec5547321a05486a754a052eba7529040336065421804a9a1a950681c6dba5a07ae950a4100cacd8ccd4bb0bb8d9cd84cccbaccb01cee61d4e412fb1641350bd0710610c98648043fc3bcc803c059c59802dcc8c100b7325044e402e8c9c12aea190e410e40feba8804feba21090432e9d601c8dba7a04321d520165c873a05d52886c127500af8cdcaf4bf8b8038c390a26900a876704a8c6f9114a0a920b309cc03261501371b6a5681078ea954390403342b82f9eba987907ae9cca411bb16f00ad8bd8cc4bf432618e0126000feba404282ea614e41ba9653904326152010fea968049e6a63adec1eb721090403283260f8eba8729041e0040c98ab4aacc88c80bacaa8bc81f4aec4913537261ca410e1c9dba8a041c44943fc49a592dcec11bc06f307e02b8894af6196dcec1c9dba6a047809f03fae1a01c9db86a06992dcec112f0f800edb8705127c1a406e1f427dba5e73b04039cc94160788aec7cc7d6529946812b94f276192810000000bc12f72e52bc27c27e27b27d2bd2e32eb2f30f91b006ec4dba3a04aac02e619010fb00b97640402e61c412ae0ea86580432a19601585e0036ea4010611b80e800eba850403b6a1c1336e3f9ec11c785d95042412a91b326eba3e72b072535cec194a321a043250420100b849b07a09c9d865a0761b9cec11ec1edfe73209047b47b802ad2bf1380db865807ae18ca41546321a04325506010985418053eb854290402612632b02b82ba2aa2a22a80770b90ab079a98b73b041f41e81ec260c860107f17bcafeb8a072a3f9ec1c4db83a046aee0f9cac117d009e88e8a848f0aa4ac49ec2c02c803b6dd411a6ca8d76b0429802ea18c106a1a717706d178ba8e76b041d83faea60106d0aa06e16f071074077a95b72b041e8325486010ca853807276e1681853b72b0402a92a82aa23126f27022f22e0b46131331781f528b336ebf9ec10e630dfe76539045845f4d3ce40022d0be0bf0fedc98042a83f6e56010fdb968043f6e6201) (cond (Nat.blt j 3) 0x14612aa46837c2bb0086527050a0aa089d1e4f53e34057e57a57c52456557656c0ba854804cb4021909c100865460402195041864b73b048854d50e802d4c8013744214233b796a854a04c911cc9e49ed4e0eabb6e10e4153543f3aa00b8540076d79cac1ca6d72b07276d528194a621a04ab0056a5375715724f74f87421d0420132832a0bbdc98539043942b08b0dc48b4dbccfc2a42acda02c4029cc9410ac321feba3290430a3d8eba7a042803f805365384f23e620319086014bb52a648731a069cec86c127fac84241864db2b0761facac10f7014fd4c71b69d281c64db3b069d2c86c1edb210904036cc9410138d4fd3914954ac8d0afcbece3600760cbdd0d00261948142343217b4242362b532923b0148938429cb803b52a004e23742b712b3be3bf0690829c1c8053353b4e04e15395254bf5204e23bd3733612f23be12a06806718ad8730533cfeb732904bd8cc0bd0cc93d4ccc7c11d48801931b6a16812bd854a32b041d4ba81d87f01dc052f5374bd52552d4be2b22ee3b936f33d3ba126064063b98743904021d500118dbcc984b73b06152dcec100edb7304800feb750404f84f65304b44b54f507c0ef265a75410905521cc681ba987090481f0ba7310904ed4ad8da4adc04f34f94b14f152b4b04b24af4ff5273aec4db73a07136e4e8100b9731041d0d80a8cfa765439053885f4eb4b85edc9870904888a1a3364631870b04eb6a5adcec12e13e4009631204b881e432a4c601009841205064c8281418720a06a4edcac12e50138d3893c49d88fcef89c8ff003b6e1412e194b863a048d404a04bf4f447e27537c3fc4350f8dc965390402594cc10f765cba3a04325906012f017733237f011e93d13d51f0b912b51983e41d4bd12c02ccbd82d10c03e03d0bc004bc4b94ba4f3479060061701a4bd422f32e3012ed1e4000003c14774b74b84f279f68e2cd28ba9333200eda7504a8c0361d80100da7620403661881ba7653906636e9e81012cd2c53ad1c12c11bd761322e1e022026b2a73e02ec00ba733041e89b50d404ad4e94b14af46e46f4ae47055644a806936a614e412a1a985329066169cec1985ba3b04af52806eda7329049d844a40e03ff1aac6da75a0469ee9d50e41013812bd198029cc8c147ca97320906e9cc8241fba3209066175cec10add9fba7a043f661a01010f91f82614c6010086533049c0047e47c43c4b443b4b24b647b43a004310205d94c42412ba0a8531804fbc9fc3ea152011e7dca87090772a1ca41ca8db7b06a3fb5e813a34682af008653504db11b6616dcec1632870b0519cff00261508136ac96d73b04180b8c36e55201233965a83b04a84cc0042d4a547a4a647c42c47242b46b42a4a22be3282fc0780eb986804ab0ab46c4cc0b80ff003f2e54100fdb950403fae5410e70e53b243d2ab0ba076dca97090772a5c641dca972904032a5cc1ca9d97b049f372a50e4100fc9730767fb5e8100fe977042e59520100eb975042c594e5c6c13f0653972b049dbb6594e413bf3a73ef00d986006a12dcec1a85b73b043fb61a013a475a34f848f0026149412a350a883fb29a012a027f3a300a9640047150b60ca5c2c14280a83218072a35cec1010d4ee0ee71b6152813bc3323ba32f010cd925c868138cb72a39cac1011911810f90c8fa50c10a4fa0fa80261c0c127b2e52e6279541870b04ec0ffc4e8ca4f92a0edcac1c64d73b055c4da83a04ebc3194860137f0098325049c20865c2c126e26da65d72b04dc03fb69a0164a821a076a39cac100ef0ef8eecab4b88ba5b983a0552a60e813b500ee4ee0fe4eed0a8aa8afc83f236f36e37007524dc4fc0dc8dd0dd4dd8dec03b913d3f742f4214323b83f83b73ba4291ad26a26b1ae0fedc8804ad0ad42a81e4b07a3003b6ddc107630f981d31365ce8154c20a9836e61a012372ba00db97704fa48dc19802ea60c122e3eb368367063 0x16666aa6b66a56ba6a66656bc6646676b46ac0b000ecb7704390032ea4810ad06a06b4b643e06c0af06d00edcb7055a14cd5995955902bc02e1ccc11a91f30984108053e53e13dc372552015735b406547512d6750065425042c0fe96b5d0d98658053fd5f5180ec218edcac157d0098634055f8ff42ad95a443a53516532dce8185cb72a0543f723f9ec1195e8a0cf018e18d99f9a9843aa1267d2a81d834082ae179cac16d5e0a079391018d18d9a919f032ea1201370dceba8a0767aea28117d204995d0794da63a05612210067767f06febaf76b04884a621a05300b632506172d8a810dc85480773fae28194cb63a044019bd9dee9b9cac156906a0680fdc94807b7298a4194ca63a04062262367262562466a06fdcbe76b051a0fb6a1adcac123c0e63ed0986218041a05a43d83d03dc3654860195cb62a06572dca81621b70b05b019d17f19d97ed7e98ecfd86b7b7261e4100dca90051b002ea1c41edcb8790419159c365952013701354e200cb864054f96a3b6d94e4100db86004862d00b872307b721ca41edcb729040372198165cb73a0437195201017b199d98d9958cd7b58b18ed4f0d992e1920c86810b732180661c84241ec7210904ced7f4031cc94122252195ca83a06572dce8195cb83a07b72a1e41edcb7090402e0c9410fdca9806086dc2c1dcbfe7b05480e936bae1a81d9eb86a04369952010afa65c73b06536a0e810dca648047f07ec05b76325b85f85b95b663062e5fe6265fc6205f74bd4a85be0ecba9804372ea6014b94b84b73b000c9873052c92c43fb71e013a94664651fc00dc871044a0ca4fa4ef10ccde83f1788cf83f43d02f1094e985901c4ec51ad1a93ed4b8eed18d5ed7a8c953d16bc7b4d907bc290d9b6a39dac10a90b80a20a108edd0f8cb10f405b26275af654a73b04dacec81f805ff5f35af6295ad6275fd5ef5f55ae5b03f83a93a43e542a1603ad4f73b71242c1c8c343dc3e0dd8c9418cf98032a50812500fec94804191e57507a376a86b73b04bf8284a8f27ae16814223783770189188d6a97a50f10f869108aa72e5a8100db962049dc9e03fb65a0153b4331be262017d17e97d98816957a97b16997f1794dec3ef72610e410680a22a50a53bc0085427054861c2c15562f947f5cfb050054214055a96e55fa1535cac11f00fed858046f471733f73f43bc4b95b4016817e55fc29504201609ef176a528100dba5204a0feda580405795f05e25f45e057a3e336f2f042c47756227b549321a056c0baf25b5cac10f5c98d72b049e4032a5981c4da93a0552608681264eda987907b60842413fe1b3a65d82b0405be5ea5705e656f5715b63653a63eb3a70b80b933700c987507725cca412e44038d0803fb716010086547055f432a19201008654004ff88e8e90384f4a4149840218c9414eb269c5d864a043150420152f2682b926901699695595781598fe15dcfe836a192010af3381384e03bc30e86a76e16813a3015856f569d6ed6c56e568958d58968d6a56accdcfd0fd4ce11802150420152d2b11330f98548040261510107c3f40b5dc9871904ce4ad4dd44c8ed8fe82610860168e9036a152010a63b84a93653250a70ee2e21842e83b137447637747a571cafed8a051ed2acde11f12ab2e35dac12ad47c43447f32b4a2014e8eb0500eda850405775365ae5a657e59356c00ba323051c0ead0e10e8ba592ea4ab2e857053356e015d54d54dd5d95f16915e94d14d95f96b0280cad0cc02a190814e43e038d9d2911d3dd950e414a22ef47456b2a6475a63b72b054bd1df13698e812e3479da6e72b04325086012e31d0c4036a50813a336b0fed9480713654e81466eb8f76b0767ae16812fb015c1294a862a048a4052852956757e52656e3ba2fd53d4b353c4793b44b5)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x17aa0608dfd5ea1ea5fbc3a03fb2ea01481b1ee5ee9888036a5cc17def189003661c410feda4804f9a9371ce81a4db73a04031cc8c14bacb721090463a93ac0def0ac9ee8ad87ec2b04801fcdf969935cec1635cfb0ac10741407bb7e2965dc3b0770fb0ac1fec210906dcf086c106f2a90686ec01ed9eddddf6dd94e412bf3ea00fedb40407747ee5690fedcb8058916a4af007e47702fb7ec7717eb7727e87ea7b856c4383760716c9f0e24380aec80e315e85da8484489685eb56eda973906a5f70ec13b124a06212100cb32304a06306606501db1eb5dbded1db5fa0a0bc0dbe04c41b55a02cc9e9e8d989c882492ed6e02f5cd807bf7ac76b76e7e776c7e676d7b37e5242ec4c02c9e89c8559d00d9863805bd83661920143136f00edb9604acd32743f6a7adec13d03aa0feda8804a89e27a2b52790b77a30afa6db74a043e1ea8dcb7a0407637a47bf7657647be7ab06453f42b36933b00ba987046f83fb662016dac9bdcc9d6c0b0a826f6776377262ac0871482b0249d49f407bc7627ba7b65ac5b25b400da962056d2ea590e411fc6b477901ec5cf5cfdcf9ee1e95ee54e59cdc8a9ceccac10a31c9a036a61a0176e72800da9750428e9cf6cac1a73dc2b043ac9d103c9b1126b29ab807ab7377b27777397382e27af7b377f13f0a65333ff33d32f63261d0e412620e376700753230518c39d7f159a61f70ec10053212043add52016fb7655ae43dedb752904290389a9c0190408196db74a042a58420174b321a065b0c86810bf00dc325066372de81edc210906dd3086c101ca9ca5da5dfc68cd5e500765430765950e415e100edb7104242d43267918072376b72476577f726113fc1a88c5ce97e5cdd9cd5d5a80036a5481ba9543904072076277872377c7224fc62462516d16b1281dad99f401504081a965439056e19ccac509d0dc1951a42c574eb954cb3b049800372548106c0fed9580406fa7607747707627766fc73b6fb73c6fd77276a0b916512212356e1660ba7225ff5fe4f617b0a66c9955bd71335f00073210042cc021cc941226954a72b056c16bc2e99b5200b73150402dc8441fcb210904d0641e900dc942044f25329ce81dcaeb7b0474f0662b765439052b59529cac1daeb76a04372996010bea63cb2b0407631a90dca86804486a0f2cac101ba5bac2b4036619016fe0f301cd9ba1cf9d89c9db9e536dce811221ba62055bec2a806e4726722725130070144bd8d0400b7635043df73adda810f701cedc8db89b85c89cddb8dcf5ca52f44b41b403b2dcc10cb72180402e9c9c162e62f06e2a200eba75052a81f04a03943994c54c84af723adec11295e25e100ba73705ec98732904fcc1b61972cec1985cb3b04037218810dc864804b8c862c0d64108065932cec156c64d873a040372588112ed98eb7b04366152011ff67a1e41e71e5008e9cadbc5bddbc1abdac5bfc021d90814aa1e16e9a9872090661f2cac1653720b07b72c8241edcb21906886c82c1731b20b046edd92c86c1864a21b057f14f99b0261442010b0096540806a16c86c1d9eb76a0459c5d9520c42810e9a83b21b0406f867e6a067f6e06be6fa6f66bf2ce62d3a95ee5ef743a429829d3c8a4f35a55700eb5a45a347a6af0a7321804eacf405a52987b32b05098a754a04329d52015f073b729ce416b484a321a04372a1201135ca865390406b56756ef6b76b66ed6f147107f0e20e00a057ac9875390539d1edcb7390432dd920134b653721b05880df076a237f647321a0661f2cec15e5edcb329065a9d5281a75b32b04066c66b6ac116f15c46b90e0ed0ed8025951014695e06313bf3f86a5eb86539054d806e06b0007321204eece8406ac6a86ae0e7654732b056d4dfcee406be6e0 0x47ac2a260f2cac11f11f21f4983b21b047e80061e018f0061ec18f3061e418f2062e418ee0638018f4061e818e8741a83bc18af32f14ab59725ce810b20b117806c1a71fb1230b92a14d02d6c59d8299ba41c9b8dbac1bc18616ec5e772f00b7213046bdfb0ec87985b40372c8c136a1ab2be0018ea063bd7e81875063c018b5edc643904032190c100dc864046d803261c4146f00c976405ae99d9789ca373aa5a810018ae062dc18e3061bca84f80dbca89db373ae1a810018e30cb32180568c032dcd010018a9062a8d0f40adcb76539042cc0061a018a40629c18660638018e10619c18b8062f82a14b91b10f89c003ae1d410eb85480402e615c1662060a90a43bc29879c2e8029d8d410716ea1834306bd6aa6ad6ab07554fe5df4026150015b237f2240f00a81710018bb0618418bc062e818620ec6f40dca768045d8032a5c410790781f11a70a8060acc91ac1acdac80062e018b9060f851341231ae3f400187e097b41800061ec18b5062cc183b061fc187d061f0183c060f4183e062d908d090ffc1f548d1850cc6fd90e74b3117e9fcd9c0fc90b002a194416396a51205736b50f46ee17147d0a4707b5da9dcb7a040062cc18b0060e018b2061e8183b062d018ae060e81839062a06f0a0af0e47f16387a255ab4036a14812ba205a0186ed8eb76a059b07ec2bca903946982b85eccadeec6845ca53618e8186ca73a06ea18ca411637b90dca858041a6a32dda810018a8062a81833062ac1831062881830060c81871062b02f002a5ccc17e8303a43d66129cec16a362e1b27e50d6541805ead9729ce8137065db73a05b925b6a168172872f2a613a17a0dca9680597660e810d9841806a632dec1ba9832905c7e800187c06190187e061c81825061fc18260619418a00609e1d69cec147b1a707a0a14666770a367553c66e060dd9f8183a6b700dca6204183ca65cb3b069b661681a6db75a046c83db2dd50e41001871061ddff41861061d5ff81878060f8186b7ff061e4f95db9f4e54233f5874a73b041cca3646ae36b437d75410905505c82c10fed75806e61c8241770060b9f88183466e60c82413670da9838059c82c19d41d25975cec1a4d983a049c05900061b9fd018347f3061bc186d7f55f27ba3b9552ecfe4fac1fc3fb6de010c03b72c4128182d2447be2b7663666665001868060c5fc0186b7f1061b17bdedced85d00372e90112614c2b50a93fbba853290580b4527060a8e97f2cc824110abe63f2de810018637eb06199fb018657ed060e41867352ccfc4f8c5bc1dd9802a01a58fc1ad8f72dcc82417b70609ae614ca41001860060a41862060d818640618dfa9fa4eb85b01d0463d06663c06863a5216337b51cf9d98c4c59f037261a01dc9eb7b04006099f9418607e6060f5791eb0eac5a43b6a1a012aa07e00a853504fbc2a4c4fc37a5a6ecb3209054ce6329ce812c1c03c43e007e07e306084183a7e1060f1f881828060c018387311f97f66fb5bf7a73a606c0cba73804036e9d4116255b89b8c8ac036ea48167767600dcb73058c1ce978d9f03d58c578b276a1a8167a12b0bc06a17e6782b07f70f695ca73a05fcc88d3cc3ab2cf5cac1ba83209043bd9aaa172cec127d01ee0183206276c0777a023212712600182d060a5ed4182f7f67b8060adeddff4183100a74350429d0420113729f00db762059b83b72ea010dcba68047f4372dda0100dcb760485fa6206226230e10c02190d4114373919c8dfa8d91f919954b1d8c1bd39c8a4f0fd7770fe0018240609818287ed7ae7ad7fc7f47ee7af620621130601909a83f16aca842c9bf43a02ad398e6fc0ac7290018250608c18217f37ae7ec12f00a8733061929cec17e40da865804a7bf4e21ef63501e9c1822) (cond (Nat.blt j 7) 0x419a20f82e5560061066f46ec8c800678419fc0668819a0067e819e8066848b1fc9fd1fd6a61cca410f64ad0e55656e40659818a106053e061d424651b2066ec8c06e5bc1f6ee0019fa06788197f4ed065a13bdfa9599e27f1b80019be065f819f8067dc19f92291e2484cc38d58c3d137e80658c02ea5d4134032a5d417f66e0065d03984f0bcd3a92bc0065e8197b067d019f6a98752906ea1d4a41064f8193f0019b8065ddbf41978067c82f488c6f0c12d32a2bf0ee53453d00a973704021d50816b62ba64db2172e8e8100ba93107b72e4e41632578106b06b5585c973a05282ea5cca41400066c0196f067ac19af065c47ec6d041253220b55350e676b2202b852e064f019ab7e1ba7532905f88369d52015260019ac0679c19e8065b8196d067901d038c7e019663a42385c8e982c2ea61a017b62317f0ba9753906a5ee0ec1568a97cb3b047e95b80261d4c1097521804684be41ed6a54f868002e0c8c11f60d9cdfdd7234064c9a66616ccac1064981840066a59d56ec197d0661650019b606689ba019be0668c1963066f019aa0658819ba065cc1a82a0c2dad5dcca622060d15a1db8967d2f52f42aa17c76fdceba9a06ea3adec12a467e0649d9fddbd1bfae8c8241dcfeb9a043f721a012a20c87418059f505cc828167e063c40066b8197a064f019b46e0066d819b206680193a064ec799ab772faa6c15f96e306d065a8182b7657ab7ad7ae76a060f8183d225227a9875390598ea61d0e4136f00b753107b72d4e41064bc025d4c412ee179719981e82ac3ad0825d6ccac12b8068954a32b065a8c86810c87218049d513f6398f952cc86811fe0c9754805d4acc2c1168167506fa632d528196cb54a04fc0259086011418f1864a32b061968cac1062b5059482810018aa16ccac1060418520a040064915edb89b846edc953906632dd68113b001966632468854b32b0418e9754b32b04032e1481061edaee5b2dd681c9dc85a0437258601001974065b418fa064fc193b065c41975063ec18f9065cc18fc7c6951bc8a81930008654306a1950e417f956d236063c018be5bf321feb973906ea1d0e41ba8543906ea1cca414eb0874218057ef2e61ce41b9854390437194601654cb3b051133cb8db7b04a83b72cc24165cb74a05972e1281742b30b0612cc868115ce9be5cf1fb5cf47ac36a146010da841804183ba84b32b0450018e5064fc18e60639c6a82a614601062945d6612ccac1525518420a0769950e410a65108040062f8193a0638418bf32b0dcb96805bb97a5ce42a594601001933062f818fd064dc18bd064d418ff063e418bb064c418bc4859c26194601060ac18ee6f05e3430007654505cacc9dad45a11d85fa9cedcac147772c1691fd72d4a00dc8658044c10a1de41839201e69cf2cac10c372ea2015f10a3060e8183b00192a062d499c8ae1932cec100b7203041837641720b040063d018ee062c01926062c51e1085dc818320e2edca3290619328ec1060cd905cc2c1060ce9cec82c1863cb2b0488800649018ad062ac192612106f0631018600609cd9818e176454ca73a0418bd6bf0a41380dca958046e000629c18a8062a818ff063a41923063bc18a9063dc8ac181d0e91330c189aedfe1af018bb6bd26c11fa06e0be9991fddbe4bd44d87dc5f9d91fa5df418e06fb1ec37c186e89f89e1385ca72a046ec6d86e800629818a8063f418e70648418ed0629c18f5784c5a9457f6062e5aec9a83e61960100a8650046d1981fcdbd44c9aec7cc5e9d8018bc6f737800db726046d46c09cce1b11b71b21b60018fb063e418a4063f018a20638818a10628c18eb063f5ccc3e04b418b80de81cd44c1bf1a9dbb1aa1bcdce9e9858c1f4bf713660e811f00018f706288187f063e418a0063e818e00628418fb063b43d8fb84ac384aa5b6018b63364c02dcc4c17305664a44760702cacc80730b91ae0b81c591be84e0199bf43f1387b72cc641965cb3b041ec7ac1f0be029950201 0x1068cc1aa6069c81a35069f01a78068c81aaa068d01aae069e81a732be2611a917806a064c41930060a418e62e2066060a0b8419569418ad06776a060e018e9061f59f019240fc0fb0629018a658b53e217bd581dac18655eb069a418158dd901839067a14f5dc5e8c02a1d4010638e152886c1eda2109040368c941854da2b0659768ec14af4a853c37c76a2257405b6068ac1a2d06a981a2c06a9c1a7f069ac1a6d068b81aa32b7063062fc18a6061d83d4453774187d061fc3d018e2063f4ae9d8cdf81831060899d8192923a068f0bddcd0ef018342f97350668419f773632ec6db74a0419e02fe73876b3be76aeda75290558405b3068a01a68069f01aa3068a41aa4068a81a6a06a801a6e069a41a2b68ad018018bc0628c1873061e8187c0f21370f1062fc18fa2b7060d4021d848123668addff5b719c4182d7fe672064955a01a38730060c1cc4ca9ce4867f066fb1976cec16a200edb33044a018d85cc82810ea0c96108043a25a9d0681762eda7429056f16ec0068816ac1a64069841a62068881a7b068841a7c069801a782ac6018b4061ec186b0e95e85e9066bdcacabc182673837322f062dd32b07f651566a063c9584ec569dfdc1a31060a4bb1266b72e068f1d84ed1d8321f6cec13b4edb3209040067f41a78067f81a79067fc1a61068f81a3d068fc1a20069d4f2a95418b1061e01868061bc18710e6062d018ef22c40ab5fcd14999cab01823668197954f97981a2e2e9726066b1c9c359486012ff965a32b047bdca41a3773ceda32090721f68ec10019f95a3067e81a3a069c019fb4018f600dc6530492a672f36a7fd0dc80ea1c8419e32fa00c6544040069c019f6069a419f8067d419f7069b41a71068f41a3f2a13418a9061c018600bf52113b00d8651051dc1866061a018ab0639888c72a47ea20963e2a37fa72c063cd59dfac18f216b52272d0609d6b41a2bc4d873a05fe8035951011e64fd52300d965104cf5d89cc1484bdd0a14e5cd0d85cbc5ca60ee8ac1001a30067c419f0069a819ef069ac1a67067c81a3727b1c18a3061a818a6063847f803b72d8127e7e400fedc20403f72d81636060dc4c96c858c02a5d9c100a98670418ef063b1fedce41836067ec1a214f852b063808d40067a41a3d0698c1a2f068a41a65067a81a64574067ac1a611602750f16501354366b10f55ef443e1785222327a3419fa0678cad5fe83e418342af0ea98680419fa067ec186412c5c9e89eea5facec1a9feb7a04ce58a4ddc2a590601081a21206e40068abfacc8241edc320906592ccac1b74c32b042990860127b0019be068e419bf067f822aa135389a856a61871f826f067e840019bd3440e513457c086c430019fd068dc19bd068801a36066f0c1280ea0c4cd5ec9a1a904147d89b56914b57896d0488182b5a2754ac19f8066a47d00068d419fb066ec19fc066f81a36066f01a2d068dc19bd1322c99c372e9e016a200db975040372e5811f2269124ba87539047a50902fd8bc19f1064d5c9c6bc61ba1b95fa27127dba9843904396db75a04c950c40067d46b72a60ca41065d86b40068b41a2e066cc5e86b49e00066c419b3737068b419b2067c81a2c0b90f7128708f47d81995b859cd90be4a0659c19681a5064bd4dfb7194e41135780372180100dc96005d5bb42a66e06280bf96d1f8469dbc19761ce812f207114bc55b021e71e806d137780067fa6132cec11a5065b9061cc2811310ff3210019a90689419aa7a54b91e34b806c0019e8067a81a24066a419f0066a019e9067f9d007532704e0fe5640af0ed4401d951c1287a86532905fd002ea614111b8de81b9c6f8191b8802e8c941529764ba3b04edcb840))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1069dc1a7834182f0096540072e550e41954d73b0552618a814f872406da4192a438060d018ed06388e060d41a7556c5b70da54180618f9cac1b94c72b076ba196810db941804eadaaa936e4e81b93c72b04006ca81ba606cb03e41ba206db01b6b4e30678419e0066f81a31064ec1b3b065d9bfcf301a65e76532907dd94ca4106cf81d43ec8f76b04006df81b2706da03d41b7606ca01ba206db81b294bf064fc187a06cd41aeb064e81a6726d060bd3ac1964063d01967529197e97ef663b1ec1d9ec85a054f96854c73b0440db854804006df41b6941780282e171cac1001b7b06d9c2a5486010abb95c72b04c07c001b78065d019c2a42acb001b6f06dd41b7106bf01b7306bec1b3c06ddc3a819771e5627594947201a22064b01967061acef9ebc1b2c06cc5fd81a71065f5fc0032e6141068d5bbcdd72e194e410642f6e3b1ec1a98ec7b042cc3aa5520106cc4196e4af001af606be01b7106cdc1b6d065c4fc01b2c3f81777fe0608c1a6a3f7001af506da01b6a06db01b3506dc01af60e306db81af46ba065c06f9880f73f06aa893f517106494196006190edc196306c941b2a7ef069a82c41a2f1e1971cec143b0a2a98dc7b04196607f065a92ac182b06cb41abc4a55b02b6da8ec7b07b2dcca41fec732904da8006da81aef0bd065a8193a439a9dc86a041b2807a4a606594006bb81b6806d801aed06d901b2d065a06d97e077373262818f2a9c986a042ac0372a5011ae063c41afb46e4a4fdca7390418397aa0ca7218046a06affae9ca41001b610b506cf81b2806ba41ae706d881ae606c9c32e9d2010679c5a82a418e174a321a05e818e819eb2fe00c98620419b52731a777d4f81a66695f2001b2206c8c186806ce81ae506b8c1ae20b106ca81b3e06b901b2c064f85904f09cd4c00321cd010608ea6321ec1272063d8320c8601065d81af6066c41fc18e64f47fe0a3a7521090429018210a66fd7780b07fc965da2b06596e8ac10ed538dceb96a042a019ba23c002a41b3506aec1b3606af01aba06bf01b2806c881abd06bec1b32733726068a0193613c07307c7a22019e1065c41962064998a8182a25db81970074cb9d76b04193b065b4193668372e920100dcb86041998c128419f3062b11063e1e9d5c5ee4306bb81aed7b2067c9ab2e571cec1001ab506ad81af70a406bf419bc0689ae721968106891aa418287b77b8001af406be42881b2306bd41afb06cac1ab306cb41b2f06ad41ab406ad92f54d1bfc1a21064bc4d41cced04c1ff588c02ea58c1a98b75b059063a16801ae8061b81a2146c47506095952dcec1061c818e9067c418737019f2063dc72e2ca9d76b0549044ba4ee4b7241972060ec18f73bd4ab4754b05f95a4dcfebaa05e9d6951c569a57218a814b0001aad06ca01aac06ab8af8af0eb4197e064b819ab066a818a300fedc40418a177f4ff56b001af207906bc01aab06ab41af806c981aac0a9421805ff4193d0dca948077239dac1a9c865a04446c77fa4c863a05200dca42054d0c88006a8c1aa606bac1aff06a941af17371c8424106596e0f1cac14ac0fdcba80500dcb95804372d960146894b862a06552e0ec1b63c72b0419be77d20d52b44be6936d8e81001aef069e81af106ba41a7b06bd41aba06b84cf019ef7e9063d57a418e50f6065ac18fb4819ea774063a01aaf66e066d0d9c25948601008652505de4e7f2063b418b0063bc192da9cb86a042a5042010da9548043ea552010649c19a5edc7329051f4372e5201a9dcb6a0652d88681b65c73b0436d9520194b651a076db9cac1066fc19ae01906b981aab06b9003721cc100dc875050856ac18e506a8c0372dc4100db8770436e192014fd2603fd63343d4a7001aac481a6606af95c97dc193a063841a7fa9db76a0548418b700da875057ec006af41a62069901aa24018bd0e3061dc186700cb986041a770619c18f97b05f33f6001aba381aa7069801a3f06ad41a6106adc1abb06aa432e9ca0177d0e300eba7404183977d00a732107a9d5064177e754a31b04196100edba705ddddc4183eedba31907723a9ec1241929065ad932e8e81064d49964da3b041a214b146cd98ea7b041946d40081a75069d018a6001aad 0x4196c698f828418b1065ec1ae3069cc197e06994a060f03dc0372e1c100dcb8504036e190100db86204032e18811a05ff2b062177262065cb83a0418e862b5fd62f72b00b87030594edcac1060901c256af3419a27fb380070a0196e070a41be9071901e01aba06ce5eb9ee418a8975b73b0500698c9a4ac0f0cde18d419280dc975804193773300196b070946d01c6106f981be5070981be7070fc1c3d381d41ab706cd9eaded8d0699c1972068e418317b500b7535058c568c18a4065b81a602ad1432dd520126f00cba7405dd41a7b722067a41a2a6a8eda872904306fdc1afc06ff41bf97b306bf5ed419b85a46205ec6216235ff5ab14197a7f3180065986bc1be106f801c3c070841be2070e81c38241c01ab206cc5e99ec4806988196d068d0182c7b062d57f068f098818a0065a9cb8f9c18ff3e977306fd81a7972006bec1bfc0679c1bf8181a286a6eda870905ec41afb96cb73a05ec819b55a15fd5e95fe6205fc5a8832b70b0419767efda8e73b04006ef5ca1fd819b2edc870904006ee81c35070b41a352a34ba064a9c843e0480006ee41bba070c01bbb06fe4193e070d01a3423a068061e0196206f9c1a24728064a01b7d69cc41af46427a806fbc1bee7aa066fc1bf436a0be369160001c2f06fe01bba06fe46941c3306ee41c2506ee01bff068cc8e4192706f981b7c65806bb1cc01af30a206be01af9065e4197a4f006ca019ed067b92c81b27065a18943f8182220c855e87068c02e85905941cd99c3981ae606ba50d44d81afa00dba420618f1cac10629693618e81067d761b9cac1a4db83a056d04c925b25f25b65b8001c2d070841bf306ed01bb206fe46801bb306ec48b81925067e0bec19e700dc98505fec1b2112167f0679c19e906efc1b75063e819ee065f819f15b339a903f6a52016a4143cb8e76b050a42a42a00d9ecb8a044001bae12462000dca850569819f20fd6f46a16a2001bac0708c1bf1a9cb85a0476f2ecbf76b055f99b76bfb2281da8fe7b072179cac106b9c05ac0a3a9cb65a06a772e2815a1001ba106fc01be206e8c19b906ad41afe064fdffc1abd066dc1bb76ea6819be63f06784006efc1be016d06f8c5b81ba106ef41bf906e881bfb06fd41ba0067ec88418ef4b806ad01bae06d9018e91fc268062e1b890067f018ed13d067cc4b0e7f706bf01afd064f8193d7f876706ed8ab3276dd681eb731090419bb0fea858041973068f81afe24fd4192876a1d1436bb2e2810ac00fecb5051c4dd43fb2a60152c5bb00eca87055c0b8bb218ca412e506bf41afc001bec06ddc1932eb86439041afb06be8006fa81b75ea863290418af06be41af80018f806dd05841bee06ed01b7306ecc19ee066f94ac98c306e841b37081832063f01ae206b8c1ba806eb81e03e8006dcc1be906fb41b7116013f06ecc1b7206ec819ed069e01a2806e8019a2066f418e1060942c8d06cd81ba2060881866078067ccfb1831d9886b4eb732090419ed3c4b8f8c2883f44a4206b801ae107606e981bac001b7006ec41b7206a901aed064bb1d950e4106e972e150e41066ac3fae1601b8ec76a04006da81be606db01bba06f881bab06dac1bac4fa72e068841a20067f81a71065ec1b7b06de41b2f066d819a306f06a942a54c60106106dff2e14ca4106ae419a606ae019a906a9589c36a50601004d01ba706d981b6706da01bb606da41bbe06f88d069b5fe8183b3e17f73819e206dd41b2b067a019fd067f019fa062d81a7b065dd1fc1b77a9cb76a05ad419b1060f9ce12465638721a041b2e00db952051a5f07500cb73306a5b1cec1b94c73b04183f069f1ae945e541cc836e4c6016bc419630a04036a55014d8e1c828106bedc720904006ec01b3a12906ea81bb206e801b7b06df01b3b06cf41bb606e881b3c06ea01a617ee060bced5fac372e9601066d41b6806bf819bb7a5060062a41a6e065a91c81b6a3fc6a9a98b87b0418ac4f106dc4183c065c5ac4183706cd82c01a740a54218040194c9c1) (cond (Nat.blt j 11) 0x106cfee61cc241065f9509cc2c1069e0cedec09a402150481618420a0432610601984a32b040073881c67073801c66072f820f606ce03069c87241a73065cddd41c2d069d40072e41ce10729c1c66071a01cbf071941cbd546201a6b06b8422e7065b8196f56806fec3d41b37064bc1a71069d831068c1a7247f07347532f068c818af328065c8ca41c2c060069d0ca8c9ccac0072901c65072f01ca5071901c67073803d051c3f261a0100fcb94046801a7847c07047206af8cad2062e81b34071cc1c7906fe01be006fe41b81afb066c9fa019a43227ff066addc41a700668419a2ea7543904c9418fb324001c6122e072e01c6322f071801cbc0f006af1ab52c878819aa069c41c710a956006adde8c5c43fc19ae4bb0fea958045c45a40070fc1c6122d071fc1ca0071801cba072d8e066060883b81b3006c062a81ae046e06eb02068d41af22721b4068d01a6976b1b0273071bc19fd062a01a94fdac800678c1cb9070f81c7e070f41c60072d41a39343b418fd0679d9a19949071b8206ba19bc191fc0193606bd81af706eec1b61071d1ed81b2006de588c0070f419e2072e08ac1c3f0ec063f019e666706a301ab84373f25ef1819a60a553c5603b500dc954043f7256011ad0dc541805df1532dce81001c37070e81b3b09e7ea06bc40070dc1c36225070e41b3a181ab277906acc1a2306685c06bc00072a41c7b066ec1c75070e01cb1071dc1c36072b41c35072bc8918f5a8c1ab12fe1418ad062b839418f5066fc1b272ff3642b7069981a615f65e740193e5e35e837c72186cb75a04c90372186013e333a06988d94ce01bfa06ec4196036906883fadd0a41001c71072ac1cad070cc7fc1ca9220071dc1c32070c43841b2306ab4be8f071899a53f4193f069881a3dda98739053f8af19f41aa4064efb6a1ce416f5243068ac1a3a5e1068997896f5bed7916f81b578d6d5783add482413256f306eccca4c981bf5001c6d072a41c2e072941c2d1fc0bd06bfcb070f80261cd414f8181c6843606aa0bd53e81937068f41c34678679064e8196d063db2a61ce414650658c5a41a311626627b25bfdca752904032e9d81067feb75290418722eb0cbb00071a41c270728c1c29070a1ec81c7f1f60719c2dc1af9141c3806bb81bf006a8c1a38070bd9cd9d0bc01935065a0193036e52812d461064ffb721ce41068bd5e41870065996dffadd4e4100ba753041b7a5b8001c24071fc1c631f20708c1c64071942cc1a7f2ec14206c299c19bc1c2b5247665be4478c4e0186d06c9418bf1ed065905880071a01c25071901c231f1071f81c6a101a7e2a46a30f1081c3906dc81a38065d948c1926772064941924001c24070881c62071dc1c211f0071a418fa06eb430b106bcc3b418fc06ae539057be66e522954a21b04e1e01351e4068064f9ee09f800718419b01018faa9541090402a59541001c3e06ff47ac1c3d071d81bfc066b41b6d0650dcfc2b419e9070e01c32278065c81be3001c3b070fc7a81c39071dc1bfc06ff81bfb0ac27d2e4061cc1b78066e418747e307e07f43506af419f72fb06df419640659819ba06de419fb070c81b6506af819a90a60019a006ff01c3e070ec1bfa070f01bfd071d81c70071a81bfb071d01c720630aa06bb199c8069f019a7069b81c226665b9069d89f018ba0669070054317041b7606cd819b77bd7e17ea066e0193f067d5eb01ab2067e41b7706d8c1a30070c056245f962106af0372506016fa5e094cb83a057c01b7c637629631b70b041b785bc66d06df11bc19a2698d418286386d8e819af001bf60c1ae7060fdcd80071c01bf406fdc1c3606fd5d661081a70276101c2b066941a2a4f50003b72d4106a940065dc1bf2071b41bf306fc41c32071a41b62 0x45cbb618424109862080401884041001d720ae074841d61075f01d222ef075a15741970074bc1ce506e881b6c36b060fc1b7e069ed206ed81bb40c1a74732073a8372e1a014634bf1b6063d00073fc1d21075d81d79074fc1cfe0a9075e81d20075b01d740ac0a4075981b2f074bcebc19f1065b81d2d0738c1ba06c1b7c77940032a60c106ecc1bb172500dc96605cc418a206da0183b074c97a836e59201062801b734002e5c8c1a98b72b0487a92280feda38055d8193b00dca32047b0036e9881069d43063ac7ed0e9cd9c841904074c9ce41d33649821a040075b01cf707a074f1df81b6b06681e8c9cc7a89d9cd1bfdcde8f2e0a81002881d6a0a0073c81d33078074e8036a590127e73877b7a006df8187056206a7316fc2f673465cb82a040075841d6a073c01fc1d67073c4af81d37075ac1f41cf2074c01b3b060b81d2524c061d01b6706c801d203a006788193f073f81cb406dc4ce851c1b6506da01b7d7794af06df15072e419320698ddfc186e54ca93a05972a4e8125c888180074f81d67073bc1f01ced074b41cee075901d6807a2bb074d0906bf41cfd37d064f01cfb072c41b6e06ce0cdfeea61e414e66ff0b44e30ca96380419e400ca9640419bb30182806dddbf81b6106cfc1cff06dd8fdcfba6a041b610c5321804192a0fdc54805dc1299ddb176a4e81072bc1864068e40073981c81d3c2b3075801d01af5073d41cf3072a41b30068b819fe0609d9fc1b61068c81b63068d81a301ee06bf084bf4bc00ca962048d9e001ce4070074e818c1ce5074d01d232b1074f81c81af3073cc1cf10729ccb41a2c064e8193b06124a00843170402190441060f00218c4412fb4c02594c410c182106cec1a2c06cc01af6068c0f1e8092e4f8d2d99231001cbd1ee17c5381ef001d34074dc1a81d2c074c81d38072fc1cbe06bb41ced36d064b01ceb072841b3e06cd01af5068d8193b1763c1b3376c066bc18ff073da9b6e5681001d32074d41a01a81d36072f01cbd06bac1ceb36b073a41c7f73f071c019ad2dda81b2c76206cddd8419b9001d35073f41cfb2a8067072e81cbc069074c41cfa072e41cbb073a01c7e064941aea073a8182906c9418a1060dc97653209045a41cf006fcc1b30064dc19b106cbc6981830062a96f8c0a63218042073c41c6e06d90183d6eb064a14a0506ed5bdc0074c41881901d2e072e41cb7066072e01cb6074c81ae70739c1875367064981ce5071ec1b38073b419a9066a1ca59ec19b0241b6a06ae86c92c402e98d41ec73209068cadc2c1b96c73b05bc88d00072cc1d29074b1f073d41d2d072c81cb40749c184187906b881ce2362064841ce0071d81b330608470669036a5960100a96540436e5960106c80192d06cac1af10669c1a2806098ba82a58c601070ce58edcac1001cfb072b41d27073b19072e81c70070a41ce547f0b6541805ae0406cdc1ae34a000dba60041aec063b1ce5976a4e811620609c1825001ca9541cff201caa2760748d71818ff064801ab8072e01cb6071b019f17ea06c9019f506afc19f91b10d288eb11fc3f725a011f9001ca51b6b73c72b053fffb1c8241001cf4073f81cfa0728c1ca50738d027106acc1cb32ed06ae1b072e41c38070e597260e810698d1f44c81c64008073f0ce80201ce50974218040181cf900987430401c1cf56a5007071e81c61007073d01cb9330006073cc1cecba97439040101cf106bec0101c7506ddc0101c75064a800c1c7306de00081ced2a8001c727fc073b41cb3073a41c74073949801c73072c81aed0614944ab069f81a7726b38bcc1aa2062065e81ae5065ed5d01c27070a0dfeb743904b23433000ba743041b6dc65da3b04227526b33426c26d001cb3072b41caf071c01ce9071b81c6f0739c1ce5281ae9781ae17dd390069ccbbc1976065dd5c01c244a7069f8832d06dadec4cd818e50fd)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x41f7f064f4007df81b77001f3707990007ebc1f3607da4007cd36fa61a81001f32dae986a04007e9593728e81001f7ba4dc93a04007de5080007de0de4007dddcd8007dd8dd4007da01f2706ab4007d9ccf0007dce932e0e81001f64064dc007dc2932dce81001f7664cb73a04007db01bee001f3e06ee8007dc81eaf001efe06d8c007bf41efb06fcc007dc5d30c8681001f6f96b321a04007db58b8007db1798007dac1f6d87a321a04007da41b7c001f68659321a04007d99924c8681001f64065d8007d8c1922001f62075f0007d841f2b06fc8007d801879001f3f06fd4007cf81ca3001ee743b001ee6075e0007b941ea8001ee273d001ee1462001ee06f2001ebf00dcba004026b06cb404ab068a0026652300997b72e5e41001f33fdca97904007cc7b72a5e41001f2f06acc0239062f8007cb0032a1c41001f2cfec987904007ca818b6001f2963e001f28074b8007c9c1ba0001f2606cec007c941939001f24074f8007c8c8d41bf1001f2223407ad4007a9c1da3001ea606b9c007a8dbd0007a881e34001ea100cba6204007a8418fb008b86b8022d73f008b19d0022800da8640402267b0001e790ec9868040079ddac00079d81a6d001e7506b880079d01d65001e7306d840079c81ea3001e71736001e70072e8043c6e0001e6f063d40079b9dc801fb166007e83aa59601007e06e401f706d8401f600a96560401f41b6001e64079dc007991b800079841df2007c036a59201001e3f079c40067a1ec001ec072ec0079f52d80079f16880078e4372e8e010078ddf401e1edb97390401bf00b97370401bd00b973304007aadb88007aa81cb6006d3b6e1ce41006c9fb4007a9c1af5001ea653a001ea51b7070e8007a901e21006dc36a58e01006d44840078941dae001e633f21ff001e63eb96539040079872e594e41001e3f0668c0078f85800078f41da8001e3d078f01bf0001e6cec98439040079abae610e41001e68cb98439040079986890fc00799cf8869000799bb6dd0e41001e66edb6439040077c53fc0077c0ef01a66001defd865439040077b41e2c070840077a4372e8a01005cbb6e5ca41001e60eda9729040078f819e1001e3d00a9725040078ec02a5c8c100591fb80078dc5901dea001e38eb98729040078db2e61ca41001e34076b801670a96528040137edb74290403a2063d80078b458118c0078ac4e12fc0077c19f00077c2e594ca41001e2400a432004013b0fa96180401390ea96180401370da96180401350ca961804013000a8612040076882e618601001da00a98618040075f802618481001926375004a92fc01293b5003e419f00049c3ac0075ddde000f606a800076e8ed80076e41aa5001dea0da3218040077a0328c8601001de60b93218040077901a400778c2e0c8601001de1065ec0077801b2b001dbf77f001dbe075800076f41d76001dbc0ae001dbb074e80076e98c00076e41cf0003afb6e5c241003905d40076e43ac18ad001db8065d800eb0a96408040076cc382ea1cc24100c987a000e6629002e41861001d7606b9403221b7001d76063e80075e56ec0075e18a00075dc186b001d76071c40075d41d66001d74766001d732fa069fc0075c81d6c071ac0076902dc1d79075ac1d2c074a41da52f8074ac2e41da10af075dc1d2a075c41d3806ce81879065e41cee074e81bab3ba06806606bac1b6206bb1e00cb87104906e9c1e402a594810fa9658041b3d074f41c7606adc1ae3067e09dded88d41b2a070d41c38069e8a941c692b27f65a400a9636047e82a4c86011fa27b46e170171 0x41962064e41925006a8698e1a50b31303282f422c2b12a41261242a224794ce8ce47d47ccdcc18672ad0cc90ae46886843b428a40a29419fb334a6b754a047e81937065801923002c88acad8ad01ee3074a4ae2596c86c10a284cc420eb067e07e018f0064f81b780648428a2002bc4b1e9802995101005310204287f33006dd401f21f31068c5fc717e1ae1ff2e72ea27514aa89f49efb725ca411bd1ed1eb2a708ac01ebd0f906188287a00ba09ccbec5dd8f0390ca819f219e8c1ff50a1e5c9418613c9b8017f0b723046c07aecbe4017f17b087a868c8a01eba2f8007b45f85e821fa0a707ec0b8cb949c0f0c287607fc8400c958f8bd82e800f323177d00290021c85013273260087310042a60c6011e91e710021cc801cb9832904500798791860c828107fd4bf41ff423d7760cbb5be088e5add06811ae27d060cc007ab55841832daecb9a046b0017016c1b616b2b72621ec060f819bc06785ccc2c4ba839c9f0be01fe40a1a12d44ca9b2dd6810fec968043f729a0109bb86d88c818c1fed07fb80233073a01fec07fb401e71ba1fe0e20c1fbf0a18c1fe00728c2dc4b448c49c6a069c32d906014362393a01a5264271305941a3a16f069a06d8dd82e418c1feb07fa801e51fc0e01ec0b61b81b910227026b2652631651641e62615a41b412626e068e5dac02fc2e022322b1e41e90eb281ff00a18458c5a01ff316406fdc6d06cc5b45b06901e690b800732030428620a18401e21f90bd2670e900a532004720484488492972dca81068dc0372910100dc64005d00dca6604036990c107fe401bb0e22bc2b71ec1f21fa2221ad0ea1af13e16816642b060b45e44e41df36320719c5881bf406fb85c85d01fea06e941a801f92210a91ba23f0e12bb07eb0ae87c42d46fc2c0ad84e44f84e9617106c2bd1aa0718858c8d07905e8bf86a3b982a042a42b43981a620a652180430a0d428370a0d8d9c1c2bb85c73b04b008c002e8c8411371bc1a91641ba2ec965c72b053dca1b52260f1cac1070995d46805f828310ec38b0a0c8ba038f6e39cac1dc9e72b0569d92e08681b65c92b04372d920100a944984953b8282c00db83504282a5f1005cc5fc4e86c02f4d0ca9448c036a0d410a0a57cc28280260f9cac1ec9832904af05d3727f9ec1004906948a82b0a946f02806b01d8a847907b05e05d0bb41a6206ee05a41fb40fe07ec660edcac100a9834043ac3a83a49e837295201068ae97260e8100ca535044d451381211330c6854daec96a053cc1a8016d1360ff0b60b84b653fb1c864101c88032e5881067f44acce0a80bac1a2106fe0298ac01ffa2e9b98e72b076639cac1daeb96a0697660e8116d00d990e4033d52e01694196f01690197000ced68c1a2d00d8c1ca500282e07b90033cdb9ec7b0400a0ab6a7b1ec10028294a9002828b98ec7b0400a0992d000a0952e000a08c1e23002823077e400a089e8400a0801838001ffaa64dc3b04007ff6a5f6cec1001ff6a64db3b04007fe2a1f2cec1001ff8064b8007ef1dec007eedbfc007ee819e1001fb9965c73b040324074e00323077b402fb06e80007ed01e20001fb3077c0007f84bfc1daa001fe206ae4007f941cee001fe4073a0007f8c1a6f001f6f071ac007db81de2001f6d4bb001f6c070f0007dac1f7f014dadcfb0ac1001fe0a97dc2b04007efaa5f6cac1001fbb2e8a87b32b04007eee1ce5cac1001f7e06d94007df41f72001f7c07ba0007df01eaa001f7a07dec18e9001fa0065ec0) (cond (Nat.blt j 15) 0x49b040e5072ee972dce810a2d81b292200a2cc6c8490ef42a6086011ec12606dd01b2f46306cb0eec4b44b84bc4c09f0007458b10c9853301323350a2c41daa0a2d01da2001cc1c0e54f299521c6c12aa00a932104c8c6a0025cc8011a532c1722e212e3313ad0a0dc28ad0a3fc28b00a0068b05a49b82e5e98008db800ce8401c8d001c1a469401ca8801cb8801cd8801c6a002089c0209dc01c9ec018ad0014ce001099400c994008994079f22d2aa3761f61f036e227071bc0329cd012203cfb8f985844f0da8a2cc388a87b8890327626826a26e2672fb2e816a16817837e1ec12822917d1203a83a63a463d00a6323049bd6ccab13ec698d956983e9fe93f06dc6cc6a41a7307bc53f869cced8c14c01af006ac05e81ab401c308a07b0d3ec13a2a736b6742f01f322a1ed2242b213e13b06ca88c4b22712726e63e1c27f35fa0f0072901d3b01b68630fac8a4ac44e8a22622b3b91601393671c824b2271eb22126d1a21f21ec2231a413d3b42a636a6732ef17200a83210402a608c13e11fa06bb24f2e0a81932b70b045cc28e63b60a39c05951cf98890ab04d452212263b413b18888798a84d944858e0be05844d0d8802a0c8c100ca83404032a60411f91ea1e41fb13506c84eac1abb3ac66b2e716a3bb1bb1b9071ec28e35f10a389fa87d01ae61a14ea010487632206e80088f8ed8027b33f2f21fe1e132c2b71c9f48f0a9c4ec283a087fc1dea073fc4bc1f20009e8cf8bc4623b13a061d88941ae92262243e94212af1f50832201e31302273e636c6ef0f6009e4cf4bc0523a1390a0e0ca8ad47ec3f05fde98898bbcff17d002cd27833c2ef108e44e028371ee17b00da9340402a4c8c12782a223f3e5068b01abe1293e333706fed388018f90db09d4ce4bb07847e06ec7c8d847d43dc3d48c47e81efa06c90ea04ac4c88e028b7075f81cfc1350eb00ca9540468c4c8fbc6e43dc1bf412f62b3263623243eb0064101059061c2c15fc1e806ae81f67861b70b04032123e3bf1bc1f31b61ed2703342fc2f42f2207c43cc7c03c83c06d48dc1ef56275f512312712b3310e132017f12e7e828fa0c88f9d7e87981ab81744bc0041a50033250023260082f82f62f42f22f02ee2ec1ef26c3381ed0ef0ec0eb1b23301b10dca61805888edc7a03ec322e1221262382fb23a08ee81cf23627e317a12906facf8d4c4bf41c652283303be0062f426a32e2f62ee0ed2ea0e93b62f21ed1b01e70db9618044808d87a86b8bac3a5882a631cec13291e822f5ed4bb2e60bf27613c2e41371ab3663653633e52fa0086315045c85a01eb04bd1662fa5ef4ef06abc1a6f139a4cb62a0403651ff1fe26a23022b1ba2720650b823713506ce4cb4be501aa1af1f51ab4cd0b9184c828370a2a028a90a0e828aa066e4ce4b13f00ca3230442ba07ba46c87e72e614e410749821e8755f07f819fe066d03c47d8185cb801ac1a81a7061a439c3ac196006e9cceccf0500c94c9068c3b08e839419fc1e6064fc79c7f0ce83 (cond (Nat.blt j 16) 0x550e10bd1320021bc0020b84cd949b88a42927001a09142dc2f819d20691c30bc06bf41ba106ebcd910a4880c1aa2280a4c4bbd1e829251652ec0a4c81bb30e607ca10936a79cec10031c02e60d410022f90020632b100c7c2d82c442c2e02d0b9c7ec6d04a48a41ea20a2f50950910c4cf0cd0ce8bd8b98d804c29b6e1281062b0fd89d09c93f8292a4330629d4800082d89b000b10b525c0a93263f30c4981e7f4224213312f333d089fc18aa3ee7a601e32508306bcc00ac1cce47c87f4297e01d11a0ab702902b860a60b22aa2f12b106eb4fc04dea32dd6810a5f028fa1fb37737533b3b233742a53d06dd49e8489909cc2c1061cc187e061e09b4008dd0008fa000ad0eb0a70ab51764fccf0b72743e638b3fa3f92783292eb3353341c49023eb77e0788418a233c06bb15f005574c2a81f1634612326a28fe06e5df0cb8ae8193c4682770f7a6cb54a0402dd48c1b75c32b07b72d4a412ec0038828029c3942850481f42941dd13ce14fccca4ad419374633f43232e532e2724cfb490b126e0742fd33b29cd429744234240a5d43ca9b1d5281335edc7529041df9a6dc74a048fc8f43b400be07c0e10a3281f4d0783843cfa450ad26b0a4841c0be4994cdc63a407ec41e6d3a23fe27a0a5c0b843c41def08b9c1ae7069f46e8afc4a9fdc00bd07b243802881dc2801f0d38fa040ac26a0a480307ec09e4b801dee0e926906f2f833614ff4296f0a5c01e6c664b73c32b044903a4abc00bb07907a0be0a028707507830f9802a60d810a92670a3f49989941b0bd4ccc0254c8c13e23e907480af4af09d85ffb6e54e41db9e73b049b4aae9ae552810a5a4296847907b94f1652b70032690042b200326b002265001d4d943370002cc18cd94dbc32630800730741290e8002b81b02c41c81c41b4184d8c188180ba49bc99898972b7106ccc94c8d8d6dcf2cac1078f06f4fb49883d4fcca80032c84c10bd06484006f26c26323f0cbb9bedb932904ab400ac0a906706d06806e06306648ab90849f48fc9a89848f5b2e470cf878dd3681b10c293a0a3a4293c0a3b0293b073c052ac16f3e046c074c26171cec11263b42a95fd204dc1eb7002a829c1941add06c061064409ec6ac4906a828ad1af2ac3ff23d26823f23b64b89a33c1e16cc800254c9c12028e9073b402614d41009852704a9c5a8eecfbc7966171cac15fa2a45f81323ec079ee6179cac1125db8e73b04794eb5aac1d28b65c72b0429321270a4cc49406d507f7428819018dc26023723320183948cd0cf83c112731a306cf0ae83f0fa442771869ca90fdc8d46e4ecc8b032a2074ec594ed80260c9c13e93b91bf120674074bc9fc9f4293112d12a3e71e21e41226a82b31241eb1251211230193e7965d72b049d099c032e60c126716612c2303e61322620fc2b01310147c9f003b6e4c11360a52ae0a2f04c08984a80078581edc494748e48c08b07f84aca2b32ccb46c8eb0cdc8d48f09f2972e4e81a5cb83a0498402e4c8c100b8327041a7d171141b65 0x400c23b3004301e6700455ea6cb74a0400d02ab00307a065fc00c406298014bec018f7818a20060e3075edc97390401039cdac010f36f0043ff004432003432003142f428e9003141ead002233003)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8c

namespace CC8d

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,false)],[(1657,true)],[(1673,true)],[(837,false)],[(2748,true)],[(1946,false)],[(3567,true)],[(291,true)],[(1383,false)],[(564,false)],[(2765,true)],[(3021,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8d

namespace CC8d

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x48e488ee190ca4113e00ecb5507b150ca4196dc54a072d50ca41a87b54b050b862109042a58860196dcb2a07b2c84241863b21b042ec58058f2cf9cac11d74d1161add52811ac543721b0773f9d6810a3007cc6bc6c10dd486811621b00088d3cb7e54b0544c01f82271f01f91fb1bb2252291fc2241621f222117312e12f17417517817900ecb75043fb69e0100dca7204032a1c4113f00ecb85045982afb2e1d2410ef12a1683803721d411600e30be402f04925b71d2810a696dc84a07b1d0ca410ee1a2ec84329043d86902a610e010f313400b9841065add0e81db8e54b07b2dd0a41e5421090421d08601007946fc7c07a06a07987d07907a47d86f07c47c86f44bc6b859459bb2e1ce41132ecb7329041ec4e03804d84f85845883843884b84bc4cc1b402a619011641650b6a98b73b045941f81d01fcf40a1740e10e21751760875208044985d85dc5e3b2d4824100b8430045e03805e6a5ad4ac1603964ee10a8117a0e6428750a045ec3a05e825884201444854cb4e52b0401b91b217b1e31b01221a11be1e51bb07012d13c06b1870715c4ac4cc4d04d44d84dc4f440ab1720e00770603490b060a2ce71b93b651a05c658721a05d7001b61af1781e00ff1b817e1bb1e21ad0965408041b04a44e019c02d94c010dcb538042bc1ad112d12e12f1301310b00b11696aa6d94e811380b993b652a0594a1c2c1652871b04015080412ea6d952810a4310c5482c13c2a50820100b643004258c420100b942104372d0e01638721a072d39cac12801a61661af16c1b06fb2e1c2410f5501b45841e82a50c601438721a050c61c2c10a93108050d48428193b521a07f9c84241cb5e72b04012106e0965208041b8017817113a1a417d17b1a316f3c3b403b2e0c10f10ac0ad0ed00db952043c43c83cc3d01c002e5944106e2c02618c8100b96310480a96428042900190c841008643105aecb632907ae10ca4100b864005a005945dc5e02b01883d83e0016d12d17016e0b4176164177065ecb8729042fc19bb2e1c6410bb06f0a963180402618d8100a963404260c860106cecb8329064edd4a814d8e1d4681638710a058e1c8281ecb710907b2dc8241965b71b0650edcac1101ec1f120064302043979d50c241005904f04c05a41ac02a59101643872b0590edcac1342a6192010dcb648050d944281187fe7510904013416112813c13d0f90a9863805a94b863a06a63f9ec16c2d72db9d6c10b9fe75209042e65add52810a9430805c436520a04012112a0ea12d1280fe1331340f00710ff742a59520196dcb5a07b2e1d64107707f6c28028428828c3fb64a0100db922042d7b2dd4241ecb7519042d02d41982d82e32e3952c196b843a0402e10d010b8430806a6e10e810a96308042a4c8601638750a064ee18a8100b8630058a1d4281628751a04372d8e010a96208042b402e5884100b9641072db94ac10a96438055436210a0400fb0ec0ed0f00b50fd0ef0eb0e40e60f80f90bb0e35819c3fb65a0100db962055581a81ac1ede5c1f1c64181875a0fdb86805a483ea586010fa9638043ea5920100fa964065acc86810098630065b72ce81b964329065ae15281cb3e52b043e990e0106906ba6b754a065b1d52810700710875218041cbf948424106321080400e70b20e50e30bb0e90b70bc0b90b80b0000008f0428038c3fb6a60100dca920419aea61ce41087321806a6371ec1edc732906a631cec1a9dcb8a07b2e19641ba987290594e1cac1543872b043fb65601d954329043ea55201a9dcb5a0403b6e5410fed94804036e50810fed93804036e4c810feda8806a372de81a9dcb6a06a5b1cec1096321804da96b75b045a9b854a05794b653a049ecb652904007207b0a50610a4ecb8529076e39d6c10086523079d50ca41a9b754a050e594a813800750a206807d07e683ea61a01ba9875904032dd441ecb75290771ff96c1438752a058e1d4a81fe543290402610c01a9b863a072db952c10fa9438043ea4ca0193b642a06a6e19281648752a0401c1803729520100b06d00ba871040241b002ea5c4100b067066ba543290404150dcba980403930dcba880403110dcba7804028f0dcba6804020d0dcba5804018b0dcba480401090dcba3804000000cf0460fdcba80400c80fedba804014000017c100dcba004000000bf0400001fc10fedca80401000000fc109865480401c8000009f05d950ca41004140150c9410000002bc1000004f040150c8c10000001bc1000001f0402a61c41 (cond (Nat.blt j 2) 0x61979cac1220fe765290590dc86c112800ea0dece8c4e83cbb650ca4123c2690fd9408048e652d8c28123600dd0e90ddcd88dfce80dac4d84d43b8ba4af880e0a6b854a0422ff0bb0ae13e2e400dc4e88dc8e80da4d80da0df4df8bc4bc85ec1e821d0c2011a306f0750f300dca6204ace9b1d52813223233243260984308041bc036d37b37037536437d37837933b33712f12e0e72e20ef2ec2ed7882b23201c372e52010f40b10b30b42f82afa8b754a0540a84218050e148681ed98429042d4036f37736a36737537233e3732e62e71291280e960ab0be8015084c10a62b0172e50c2410096432048a42988e889d50dc82c100dc8d94db4da0ce4ca8db84902f0adc02550cc10ed00b954404e0ea7c62ec00e76550429c4a8ac01e89fcb909c42590c6012f907da9fe76a044ff6539cac11e100ca4c8ccf8cc8dacd9c26190e0107627d2e723000e7525042990c6010a6421804bc81a09a45d4ae08abb2d90a4122b1bb1ab648721a046de4ed9068100cb0cf8cfcbef6e79d6c1edb942904af41c0af8033033e3273603292f433333c2793262fe33b2af2b00f20f1601c04d82c960f307113927a5c198af0180b94a00dcb90042dbb6e5d64100ecb95042c41e90e5d4a81c98e54b04b841d83a4d2bfa6b743a069ae50e81b9dc74a044e803352fe32733732a2703332fd3320e90e80a906727134e7572bc2a62a700ecb730403add5c1eb5210904ac0c12a0e706512d0feda68042b42b83f6e5a01943b52b0461f21352b7d98e54b041aca8c298c86010bd13500a643404ac84c29b71d28100becca8bf0bfcbcccb0bc8c9cca0b909942a02f81f899bb661c241521870b05028abca989e49ebb661d2410ff26426a26720a9aa71d52811f72ac218750a04ab88f47e32e394ac11fb93b821a047f03f64c601d93e52b04032223be75210904ab002a50d011e31f700fe755064edd0a811ac2341edd94e52b05085d42c12c02ee2f72f62e22fb2b32f30ad0652604c2a614a010b98528050e614a812390700cb9438041cf2e39d6c1d9e754a049aa52e14a817542109042a50860100b84bbcadc8a8ae0bc4b90ad4bb0bb4abc28c289b2360630a40dc9868048fc9803a489c1d192762733c372e5a010670b98648068ee60a810b985480469bb6608641ed98529076639d6c1085210804993b1d486411fa98c754a042990c2010b98438050e08428100ac4a807ecac8b80ad4aacb88af4aa49e8af8aa0ad08c48c81d01cd41f92c9a09947f0c34e0710780bf00321020698edcac10a6310807b218c6411e5064223442e02e42e802e61901162517605c841bf0964308048b6a7721a8122f12e0651320fd0fb007ccad49c8a84a80ad8ab01805d05d49a0372192011761a006312c0fb0640f917d009f89f0ab8ad8aa07c4aaca849fc9c0ae0ad0aa8acda1f21ef22722806a069ed987290421c84201ecb7219041901ac5886f150edcac10dcb54807b2dd96415a8edd8a81ed983290561f5ed9875907b661c641061446ec5bc2e618e011a70dc9638043f658e011e9edb987907b2e61e411a600cb962043f6e4e010fdb948044ec3f650e014460086435048c88bc5ac59c3dc69ff9d886410e5d9e764a043885a990dd4ac1165166009bc9f89909cc9c06e499c8e09f09c899820c842011b91b639512c17917c0986308041ec28c84201a3b862a0424c842010750760771ea1eb17d131a96b72b043b42c02f3b21886411750b90dc8638045a04f3723f9ec1125fe7521904027027123b1a40fad96e54b044a87dbf950c2411f7009908e49946d218edcac11b2132009b88d89808e498c8dc9ac6a49b03f661a0100fdc95046f46f86a05cc6e05d0037258811710650dcb85804372e1a011acb854329042a6182010a98618042a618a011281230750a98548061acc86812a6372d68116696dcb4a07b2d0ca4186b431a061ad0c281105dc2ce18ed4ac1ecb521904023b1f7224238 0x1cb7e75b04bf6a1add6c10fda868041876a39d6c1d86e75b043f61920160ac0af0442c071a96b73b065aa1528143c22e27917737c012ec82a3068220012cd2c91f539d2b92e939908138d2b53881ec3f6952010760a800eda5507b550ca41460649e49e8927b00b9860043d49289d4b987d54b046b4aec6b9b2301436a61a013a237d2ef27c0a00612b2009875105188ebd18cee1195198ed8b90fdc6c4ad919cb99190b8a6371d281012a52d12e12f92952e529d2c51d91e0fdd2d88b1a0fdb548049cc3bc0372e081b9fdb8a0403f6e58126c98dcb7a048a003f6e10107a06c4393f97527aa6dd92814347aa5ad52c14394292e623643cedb5209045b03f618e01864b52b06a4ed4ac1a86b54b04036a18810964218048d403b6a1412b7d86e54b04047747847e43e4a74a84734a64ac464428701b8180fb8cccde1acb8e97b072e3adec13ef00e9757045d7ad50ca411f61032630660fda94804b42442a011c51e10e10e92811c92991e4efd2891b12856ecb532905350f9ceb32e3b1ec13702a232b06660f4428c36e61a0117200db98604c4243714254271818003b6a541eda965904d84a90de109802e610c11703753b64262754232a5b8dc74a04a8004353b60fda938043f6a5a01424a96b53b05080fb4046c4314793354275c36a50e01010bd1a91c802619581a98b75b04cecfa4cc4ddccbc043a43f46646042642846e47347446f3ad46700cb87504032e5c410fecba804eccde32e3b5ec133c2f74803f6e88100feba60403f6e90100fdcb70403faa58100feb960403fb2501fe953290403f6a48100fcb920403f6e481009853307b6a61e41eda9759046e829cc8cbf8bf02943f698e01133dae986a04f981c4f8c042f42e43d43e4283f343243f42643937843a43b3fd3f92393ae23a3af00ca971044a418003ae5c410ae00fdb94042906cc2943fc4806c05bc1b9c0a82f61f23633a11710a16e14e5cac100fe975041f44b0f80ef423b636d0e00f3176073010810d0fb50e50b0fc5088fdcdc90d4ff46c2a6e61a8100a963604cbbb6e4ca410f90a21aa1283bc07f58dec5ac1a07b05a4bc0283b6e5c641edb9709043cc4fdb0ed1700c6e0a9c19214a5c6c1010c8dad0950b8fe44900261c0c12c2e54860164026149c1fe985290614a5c2c1821970b04a27132916e00b9630058ee08681639721a072e39cac127d00fb8fe83fbdd48424163b852a07a63dd6c1321cbe986a0403e93b64223fc33b3fd3eb3e03f53f03fe3fa3e806717906b009872304d984d84d0aec5942e590e01486d838c1b01a85d01a03903ac03b6ddc10fe9868043fa55201e98532905f0ee3a237f34de02ec49f2639d6c1a6b954a044ac2cc4d99dc9e75b047ac826e127442cc2e148601964e72b07a5484241dcfe96a0593254a810dc643804032b3ee3b6176265a3b852a04800f8ceb8ea8edcfacfb0cd449402e618811a51222a93220750a812b203eb2f9d52810fe754806639d528123612943b852a048efa6148641985e72b048f88f003213e43ae3bb3ac185b08ec3f05cfb5d486411ae35d52810f7a3b842a047ec982190448448803be3bb3b63a93bf07b3280f81370e306e06a0c3d3727f9ec12a723722722d12403b2614a41ec984290419c3f003b93ba37c0b10a6a6b853a042883a0d80ce4bc003a33703bc3a53b83a23b72f537a24a146106d41b4307b3633381cd802946f820ae2f30a31b200eb8eecdbce88e90edced8e876e7952c136100dcb9207b6e5ca41543972b041a01d8ccee71d528133a07f079009875307b6e5d2410098743044a849c6b0ce58e1d0a81335ec74219041bc03a03ae3ab3a33793683773b03a23a62ff3202ea1621610fa0e0340190c8c126926b0e22f01262f112912a00b864204cf09ac8c0712a3391fd0a3d9e864a049c10d948681)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1007654005956c6da12217c612d0026151014ac1854a94aa0da864805284ce9c0e8266168094310806ea50ca41016f579d7996c96f9455652d0b82a2483909017997956f16896917914b94bc2594c6010985318054f2ea14ca41ec85329045b036a15201dafec8a04057d5b55bf5aa5be5bb4fc5a130d0075433072dd0ca4153d243cd10b70cbbd3e0c88dc468436a18e01380577579131098421806a5add2c1a84b72b0458836a10e012405aa5a15745b65b55ac5ad5724f35b2271536b86e75b06dd50ca410ea0dcb7580401d50d414f000da86404036a59010b1dafeb8a0439c3aca1380aca93b72b06192dcac13371232bf0168d6bd6816ad6b13a56a95dc3c0da51c51b02c01a09f9736636c37528e841f94b050a92fd36086b721a04bf4a853984ad3a6db53a04dfb6ff9d681422015f95cd69ae194ca410a65318061ad4c681a6dcb5a044900000000f056815816912fc021d8c81194a048474e23b286b731a0442763663673b5637521a04c5d482812e4015ed5fd4ed5a15f15f54fd2e8032dd5410fca87b53b052f0eb1488cec9ca9b6dce81a6dcb3a069b72d2810644ad33b52333c37374dc4cfd2ca98ed4ac14b2015b55854b15e52cd5d55d94e02e81e90ed3e8de119834f6193f544ff520a97fe5b049ad481446a015dd4fd5d15cd4d94a95acffd2f4ccd0d10c82e01e01e41e8a8c36e152011f500b9853041e89a43d04f85d4057457152757056853352f53c57552953e4ae1ce8d0c4ff10bd1dd2e8cc11841d81dd0d821d5060143a4a71fa2a60feb968049988b08dcbaca00edb97049900150c441853971b053d86b89ecaa01bc05214a856a56b53652356f56237d42b3f64294714b432a43b4304a64f5093ad0d452a120b9c3b405614a756d52656852056952c53256a3f54b33292b9ba97219044ccbc50a509c9e07ac1b05f4aa7661486413bf012914a54c93fd59d4bcbbd0c51f89f4a9fb2e5c6413bd2f513827517a015a159149d48d4c15a52894f13f55941a81acddd0950a82a531c4a05a46dc6d508d1ad24e518bfc342f47c1ef27b23c2222a522d2e123b0e74efdb9fe7b04698bcceec053a52e5674a052556353f5625661b30a7067490a13a93b13b4dac8e51f86a6b843a04cf10df2e39d2c122c4ec36e24d1ec1cc078014ad5915814dd1f558d4fcd4e03724200a438590ff919848c6c3b6a5d2411b106339090bf4284cd10c93993a13a4d9d1ea125d4a8133886b742a061add0e812651e7141cd0da9fe7b06e5b9d2c1fe74329040537538da8e54b06a36dd2814e1db7fe5b04052d5385345374ff52b5324ee533471530078eda9729044dd1f0bc83f4fccfc4d95085700a986204fdf6a79d6c106606e50980372e12012ea07216686b753a04c92e5b9d6c1dafeb9a041b0191806500a95360402a151810a8531804a00a9630046963b72b0610edcac14620d98438048e2612dcac11b001490eec9d14c5c82c12f906431080405244ec43e4fa521143947df69b9d6c12b300a654404ed88fc6c404f55214e94e04b4062a9dcb7a0432a61a0100ca9730436e14e01162db8fe7b041f03943f004e84e74b24f64ac4fb4354ee4ae4ba4b44e34ef4fc4f74f80ac0ae0b00af5c3fa952010bdeda532905400ea751040329d50100a7536042e829cc8601190e0df4290884ff50ec5d11ac02e150810fda648041b89882d42c8abcd00e9855041c81b83cbdd50ca410ef012f13913c52ad38d3b12e12a50a93b42cc294a98a9d62a812369760a8d9 0x11ea0a80a94be0d9621806629d52810b6524feb5409042c803ad48410a94f9c74eb2b042a8371d0e010ab01ae1ba1b9d895afda99a90fb19c59a09f13e53885b56ec3c13eea62dd2c14ae0ea5773a20b267a12e23d0e4c84e52b044b84c049c9c006b56bc6b06e86b92c52792294a24a35aa1b44ed1e956a3af984c52b052f96dc58b6bfb26811a73b51fa3ec1ad36e01ac9ad9ae19e1ae4800fedb60403fb2d812746265b0272cb8fe7b0473e55b20615f93bd47c4f13be96b821a05861d42810a961080406ab6796716a65f86ba6bb6776bf26f1e41300e1ba98709058857e98fd0d97edf3633f006e751d1e4eb4ed56a56b709a9620ed4f9c43e963a63b6690968406b76755f6468255aea6dd4e815b301ad59cd7d00214c94193b852a06a6e14e815af01acdaa59a5ac9ac59f965d1b57ed7f17b02614860162f1605e61ba0cd8d8b02f55c3f9d4ca4132857957201abdab1a999edac19b0cfd7e58a4f8c02e508c11bf4215e313d52263e3b400964360485274a44ec522153915953f02f4b953dd4924edd46814ea570537096510806a5ae16c1019d5aa92810edc868193b721a053d93f8afd3c55c406725214f743b521a053d006636a96706a46a16a56610ab42132e5ec3f43f553e10cd13f02508420156fa94b72b04066066d5bf6786a16a263e6a65bd0a83fe3b85e93f13f217b32b53b1d0b14d17aeea61c6414e74e508ec18850c18895a18c0063c63666b12e5f91a822d62f42f52a5685f5018f58d5a8d6f19a99f99fd8ed0e56fd78002e1d9c10dcb768052b92c14b54b828cfe4c98372e4e0162107200b8750044815b95bd8891a0ca1d42816234ae5b30633214b04af4e8116d50918915dc02e18c810db8638055e15e474b257f6234af62657e57c019cd8cd1c434a43a056c37e5700a932080406315b26600bcecb8429052b436e10e0156cdb8fe5b055b56b002e4c8c14ac5a693b421a04372cc6014e531b420a04063d6386716640ec66d66066c62d5aa6296706692211760e20635b407e502ec6e6a632dec14220d98638043661920100d986404372a5a010feca980439d49436590e0196a754a046d078803add541ca7eb5b0767fade810dca748043729da01ba7432906e9d8ca410d97438055e2ea5d0a41b542109051a4063e63062a6256315f85775f663c63963a06b1ee1630af5a057f06c0dcb83805f3b536f57957a5be3d1a91b13a582f442e0be16e52c5e04265e246d5725eca98b54b046b11b4c145cc69d6bc6b9788f941f433e20ab1e10795b21b952c133d5e2010c0cfe0edd0a81018a97fd8ad5c57c98d95e849436a586010da96280436a58e011bb96b721a040261888112856a4290f3338076075078b84e72b041e129cc018c58c17ad7a58bea5ed4ac1ba98749055c9388ded3009720204de559036a4820142332fa9b742a0401d080c109842080425908201a84b52b041b01b86bb6a3f9ec1017818997e17c97b58857e56f988131b612b0775685670f320df8ce0aad5a55a969d3814d40261910120419d0875318055e32dd4ca41017e17f56e8dc43e12dca946ac5b15fd90dd42c14f0017d96e16e98817c97b179d7ec6c04941c558958402ea604137733152e0da964804c5614b836636d2ca8d5fd2c4dab2df94ac13681435a037d5320db7648054c839005b357894b753a0468c05f35b35b15ebcb753190401d4c94112957456b007520304917046e4fb2194a41017b97817d17a57c16b97996ed6b17bc6903e41954dd4e54d80372e1010dc8548054cc02e194c1535) (cond (Nat.blt j 6) 0x5dbde91dcdec1ebde9dea1df01b02d41f4f0a12e70dca86804f43f364a8c754a05b9802dd508143946c5200084321058c4cb4511bccbbc7856895849fc6fd9dd9d42619060166c6634f866d64b531a05bc06dc6c8077a77e7ac7607687667ae7750650ae076201e890c40f00ea33e56463523763b1261b033a52612f4334e00f801de5df5eadd9de81d95dd9eb5dd01902b41d470792039d48601ba87529043b439cced8a19b13fdbb8cdd48948c36e58e0112b42f0d58002e18d011210f301dd1d81dedd89dbdde9f0a8070081d0ae87a59a5c94ce1ba95e46d9ba53c0c8851e501db9e89e8c7c42d07c01a407a27a176d25d0a606e087c02cc7bc1a007716be76c73d73f7770c6cd4ec5101cc8594adaf0cd53c59d54d14d47d0add4b8ca879b21b9d6c11e101dbddcdcd4300752150454c3902f8cc8cc08ac3e99c8076d6ba73177f7657331180a106900ca7510402a1d4c14148ccbcf10ac0cb4076a6b776573677e7713d481ad4380cb8d162534feb832904ebc19c1f12b8509bf82858f95814fc06b576f7631aa6b3008752405c8539802618d0163b15aec076577577473177876077976c6f50bb329ba975290548c365d520106d4620a42bf654a52c41d007626af73a73d77676c72e7727717697304fa4fc6ad0b80b33266fb6fc19bf97cc4a13fcbfc588af939538999b2dff96c12bf1e44fc6fc4f52fa5ab56c42c671a86b74b044e836a18a011b001cf9d89aadd91c91cd9d9434f66a90b40ae0af3226b463e0b04fd6f8a3b752a058c83bc073c76072472a76377076b73776a6a90b20ac3201802e5cdc10f00dcb7380539bb2e5c241ecb972905f2ea16e4e047f37e33c36c3b83b16265224631f50b346c3af6f243e01cddbf4bedc0835b94764620b101cd9d95d99cc42b0be8180df90d46cc6d001e473573c73b7637647657304fe00b8651053f8a9802e595c1b952109040254c9412f56296221730dc876806e14842414fa23012706300ec87104a00e875304021d51811da8432711a906d0dc754804072a7256777367396f87316f62ee1a82ea5341700098536051997a4b9a0edd4a816b9291a92a16c45fc8c97dc6841a0fcc68b2139cac11ab1782ad2e117f019cdcd9cb1c99cb5ce5cc9cd5c85a00ec75304ba53bcdac1effae19641cb9eb8b0564682754ec4ee2240053210049d93bd3c17dd7c88855913c48d93ed8e0cf0032dd4c106f86b752a057e888899c01d484c146122c5a886b421a048a15f94daa372d2812293b801bf1c81b91ba9c8dcc1bdc1c81b01b4b8054a8ecb974907b2e5d641cb9fe7b044bccfcdec1c479d38c06f86f36ff72c6657246fb6e472b6e872742c5565c1b8af10f8b43d0674e22803fadd413f6c98eb7b049c88a83fb25a014bb5c2ec2f02f49a53d13b838180fb6aa0ba6af0be0bf67c27496a752a054ed90ea00b5213043854c7fac842410e20e70e40e696c743a0767fb1e815c06ef6f66ea6ff6bb7236fe435792e47c00372e5014333a72b200fec74041979ffb16814224e7ec5210905a998d661f152c1119fe61f2d6c15538210ed4ac101bddbd58d1b89bedbb9acdbcdba9addbd80314c941987c53b058d849d2bc7982f4fe59d4015085c1005210304015041c1619ec37210e01358d8a00dcb74048f029436618a010a7 0x12cc5dc86a4f1cac1965c72b06d971cac1db8e72b05be82a594e010db653806a5ae0ac1310e5886812872254ef00183b061842b81876061a8186c0ec75480403fb1d417b47fe53857400a64320578802a50d816f11dd95e854b1fc036e50e01b6c754a053a036d90e011fd93b621a054e36db9cac15366ef001860061b02916ac3c1bd98e5486816e3b95c72b07fb1c8641002801863061cc187506194bedc752904e7b27ae00a98afd90e1c6c10da6438040061a81ec186b061b01828061b81870061801862060a8186358398021d50810087544040372dc410db7548044b89a8b2edfec7529058d097ae108c1e9450ce6bb3621ddc25b6dce816b26b52ab14ee92fd48400619c18650608c183b060841864061a41839a98db7b05e8b6a3b1ec1342f5ae82c568139eea194a4107c2a627907b076d98ec7b056a9daa5b6dd2810018617fd060f41836061881833060fc183e2402dd49412600b83a27236feda9ec7b041c54bdec0b9168dbc2dd7086c109acd3815f0a801900060b4183dcb7210907b70842416a8a87dc2b040060cdfcdfbc1836060b8183a2b6060ec182b060d418227f5060e41824060dc1993981a1dc01a5c2bc7bc4fe62437b1dbf19a4ee5894fe9920adc566552968ae55b4af5b904630661063b74c52b05000ec525059f9c06257b0632bc01fa81826060dc18287f02b37ec060ac1838060d018367f2060c1ffc18330630608555ee4e30652b962162266261db41993ecedb2e61d6415697b86f30635b73773f65255f00087612043aa61a01a97ec5b0523e3edc975905591987b6e1d641ba8750904cb13a98a6db84a049c10c9d42c1cb8432905200843120520a98318046fec520904dde60f14ac196b521a05860c82811690185d482812a516796b731a0407f427f06081ff018247bc7f70608dff818227be3dffdfb527397a5364a97db5b07b6d4ca412a44ad3ca8d7ad7b18b001d0c8416bd35685b889f49fcf813bd6e81d484201060db5ec2b04daffb084241108f97ccbe52dc9f69b6dd28127aedb73290407f77e4087431804aed8ffb6dd0a410873108054eadcf086c127a01f89fa49c5fc5ea1fd5ef5f98e984e04c81c483365af6b76b22f600876420440b7521805ca425d486015736bf3b25a94e126d01fb5f95fc5ef9fb1eb1fc1ec1ee5fb9e90d1343a210cc8bc92f43a04f9ab9acddb81b41a12a9dd5add921d4e817242bfa6b753a054b12a569998d8d59dd9954c98ec07ea7eb7287ee7b67ef7e27a77ed7be7a929dac1a84c5cc9caddc1cd1cb1c901e01e490a23370691a0feb732905680366186010d98548046883a6ea614a41ca8eb7b071d7acac152258392a1ac86c101f89e85f9decddfdf85c81eb9f8cddc7a54fd3e51b05a0189da1bf1c8dc91ca827631294b25f476a0bd5f67643731336731321ee1ed6ae72863a67476013401ec9ed9f81f85f89eb5df81844a0488dd81f5b0e60075321042b5f5f245d50c82410d5e9726d0983208057c807ae77c7b47b57bc7bd7be7a96fb388b41e43882a9c0ae2f474490dc82acfd080ac5790e14f318c895ed9f95f61ad486815a6b98532904f983e8bcc22b952d56f23252e6f763563601e99ee4ac88dea372d68133a01dddec9ea5ee5ef5e91dd5ee1ebc357436d6ff1eb1ec248a07b81d02f429570a92ef7203696fe1f4099c14a4ad8add0d59dc7c47c14947c9a3371fa01ed1ea1dd1eb9edde8dee002e19541581c82ec28d50a736712600b852304da8f0075421057843bdbeca985526865b72b04ab9498194842010984318058b16a18ac07a17ad))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x419ae065dc19aa065e46ec19b0066801968063a419ab06688196a0668c1c05d889858c1d86dcfc106fe16263b063ccdd4fcc7ec882ea10ca41ba9832904d3ac0e727a3ab16716413a00da844049169063e018b200da94004036a58813e03bfcb53109065b6a128153063c063f018633bc164ba8632904c59482810986318040065e0193d3381ba0d98318046d06e8c614828147e00197c0668819a106680197a064f01960064e81975065a41974065ac193606590197d1ad62d1681f81350681a93e200b754004d98f907c48a82ece8dbe02f018e4063941852cc18fe062d04d94b5ac1fc18e8bb03a8183b0ee3b406512d12061162600cb985041943acee03b83c0900b97230690edcac1285fec720906e4f1cac11262cc654828100c65c8281473207001932065e01930065c81961065a8193a062ec18bc3b037a6ef0b50ec55961c8281a4b853a04290c420146f319650a06e71d4e810db9318040065c4192906590196c17c064e81963064e019611e2062d018260aefecb7290439040becb865290418b0daecb8a0418a8001967064fc1936062c42f4720a538720a04b416530a049107001964064f41924065a81922064c41965064f0193336c6e10b7386ed3d8ad418ad062b9d416520a0418bd382a50420136b5ed062a5ff42cc2942f02d82e3b6e0ca4194b853a0652e0c681538721a04c61c82810653108040063fc18fb064fc1960064f01928064d018f9064a81961064cc712720db11cc18be061d03daea1c8241ba97209042cdeb97e1fd1fe590e5cac15e37fa6713712a10ea6b577f0db9648050b96c75b040064e418f5064dc19221211b10ed41e832dd4824139cadbc086f51178820018ed06488192cb985209054b12d94940064d418f1064a818eb162064806b43a5bc801d4814173a98b754a052cd489d5290b5fec7509054f5fe428018ae2be00186c064c418f1064bc18ed063f019330649418eb063e9de07864310905190186567233d007210106ea1c42410beb54310904cc49c8bd02eda99e81dc0280259486010b1062895e418306607f400192006394192d063fd791fa56889c1db80064a818f5064981927064a018e4137064b018fc063f818e6063fc3c85a2ea1cca411a10bd0be13443b6dcc64100cb7330402dcc9411320bc0bdfec7319047a4c94ea1bc07061a8bb02fc2cc3a84a9ddedcfb0ac13fd0f9843807663adec198fed7a041828165b5d4e8176a76d3630bd4725775b90018ff062ec18f40648018f1063f44b039c5dd18418a17e27bd0e1a9fed7a044c17b8186f11dcc38848d98b5d7b0ac1a6d753a040063e15f58e4cf44840063d018fa062d818f7377127062e818e5062c018ef0e21720ae5a70ad54182f5b677c51ef5ee1ca9adc4a06007521005823fb1d464163bdb9ec7b058ed1dcb985b72b040062d418be063dc18e0062ac18ea060a95bd7a9fe58e5ef49762629280261c841cb98729054f91cc0063cc18ac0638c18b2063b018ae063c83fc18ef063c018a80639c18e2062f418bb0730746e56aa57f0609d6b9dd03729920117c345a4296ea1c864107d47c7aca63c72b0588d8b58cee631d6c1763638521a051b5d9002614941985c72b06e171cac14b95a45244e15fd376dbe986a053cc1901c2db2552814e17e70018e8062ec18a70628c18a1063a418e50f4062c818e4062c3b6dd4a417fb06194fe85c4025d50812e9263060a9bd98f836e552010740720651087390952108058c1eb01c3b6dc864106e7795690018b20ee3436a5520146b061a90e548681731a95c72b041ac0062dc18bb061e418ae062b418bf062e818b2062c418770629818a846b22a0086527048858861c2c13ef12a00ca98107b7261e410054313048d994e1c6c12bb63012827e7fc564060d97a00250c8410dca94805fe2e1b1d6c1b8c754a05376f52a00986420549c36e192010dc964805dbfb6e14a4119c85bac02610c815337a54ddb9c893ec8c64ee14681224518720a07b6dc8241002dc1864061d41873 (cond (Nat.blt j 9) 0x5981abde854865c2c163b952a050ee54a81066f03f6d0e012622631f4dbfe96a05ae8006a8c182a53d32b001a7352a62a00cb72504032d4841001ab706ac8b8c1ab406aac1ab806acc19f1069c01aa106aa01a720a776f0065431043e019ae06d067060f5ee2a6e50e81063d41b41ac1a33fecb759041a4e854d8187e0e206662507f0670680640b95ea6dd0e812d500fec5507fb14ca412a8068e419e80736f9630201a3347707d068dc193e0669c18b91419ec0dedd3d52aee1314ac14f7164001a7e2bbedc7509045f01e00069d419efa9db83a06e0f14ac1001a7e069c81aa6069d001d0c9415ea0618c18b800a983406a772d281068983b52b06e6314ec1b43c52b07b6dd42417b6a9db43a049d5ea36d394ac127b96b421a04f880069a41a6e069cc4068181a419d7800069f41a39069e8aa81a68069b41a72069bc1a77061a544bf249d7b714864100ec755076dbb16c1dc7ec5b04190036dd8015ba0fed76806a77152815418a251a001a75068c41a6f069801a652a2069a8032dd0c106181723d06280187ff542109054dc7e54b07b1fd52c14dc5b3013b41a70068b01a6e068a81a6d066ac1a60069941a62069c41a30069a81a3b27d0094323041968772067b93c8183aa97b54b04025d0d81097321805d7255be060e02bdfd01eedd484241005210504364c860100d94340421d90e01edc764907fb1d924100c764504f5a62320679818741676302dcb6a75d0e811c186fc54210904186da9ec54a076df952c1238a9db73a06dcf14ac1009a889b5d3b0ac100c5213049800068dc99c1a2547c743c52b06a76dd281230db7ec5b040068c819f0068e019f2068d81a28065c402d4c941066e0ff2a62d4ec1065d00366110106384196f1f1a83b52b047b8193947596da83a0419b90669804ad068941a2d065ac19ea067ec1a3223d068a01a22068c019ec07300643250419dec48f50b418ed066c819b61a20642fd4b21419287b7732795efb6dd9641532dd942411e861085942c1065a11c47a109d1d00067941a284a8068801a2d067f08e01a23067d019ff067d9eb48e5d81e910a418e9066b819b217e1b02786b0060f533ae3c372a4e01343b1d9201a9c764a043dc4c7b1ff96c15b20076503041969431650b06e31d9281061e0ec24ee10681edb865905061d4281063f02f018ff06499bf4193994b821a076e394ac10019f3067b88ac19f60688019f03b3062f1424193e1bc28196d011e819f2066dc8a819f5067fc19ef22b183f4ec9c815b95a4c00cb52304032dd8c1064807cc6cb7621904a1b83019690019f6476067b819e40679c19e9067ec19eb066cc89819f1066dddec89dcb9dc8fdc18b7065f019a016c17e67e060ac3e6192010f83ad00cba9604e37fb1d9641064d86d0193206594036a4c81a93c52b064e9d4a815641ebcb52109075dbb16c1da7ec5b0418f593d762a04369d9201ba76219040067a019e94690678419b7066981927067b819bc0679019b51fa7217653ea062a8196f065cc4fc5c4fe0cccfd018e5064b0187cedc765904dbae71d92810019e9067a819a5066f819ad0668c19eb066f47d81924066bc19b40679819b230ae72dd486410f947e4fc0659c5fc18a40ad12706299bf4ff41b418a532d36657676117616c0629c182c0ae169063845a9dd4a6e176ea3b652a076db9d6c108187d065999b42b40065fc19200679c19b71f276b363570062b969418af063a83fb68e01528710a068f6d8a81fec710906d8b1c6c10019b40678419bc066a019b3066a9bd1ce0187d6ea16456a62c06488d884b0ca44bc193b010ec19bb065e819be067801972066e819a9065d019bf066cc19b00669c19ae1a62361720a645480187c7ee77b1ec259e4187a1f02de94a0ef5e030ef9dd81b18a6a5f70ac14a953d0feda4804da4db83a05bbc18a30a9640805920c4281647210a06e0f086c117d0019b6065c819b3066ac19760668478c19a8066dc94f817e22e16b07e1bf3f8063ac3c4a906f05b9a985e00065c419b5066dc196906680196b066c419aa065f819b2061c479d90e14ac177b0775b6edb872905dad2bd7f90ff2e14ca41532648531a072e614a410a9641805b8c18e00019a8 0x476e2064f4d8bb6a5c64112576f46d86c754a040321488106ac803b2154132edaec86a04006ad41b7c06cd01b3a701ab316b1bd06bf5ce81b221b306be41aaf72500da94204cac182800d964504036a5981001b7406dcc1ab13a306da01b7606cd81b3206cc01b7806da81b3c06d841b3f06d986e7fb1486410fa5c18fb0732108041aad0bb064fc19600087540045906c01ae406abc03fb6901a87dc5b041af94611aa2a20eb7548041aef06a94c9ddd03faa5201062b4dd9eac55734ed066801aaf0a62fd063a019b32a8f6e4a811a81a92f52f406b841a72068d818a27bb2f306be10e4842812ae4b1c6c12c006a981b2b06cd01b3d06d801b2106db41b3106cd81b3b06090193e0648c1aa0062a418f1065ec1928069bdbde5b5d5281061f81a71d98ec5b068f660a8121ba1cd89c80261c4c17370ed00ec75705de10a8ad01ae24f2a3db82a0418a5438710a06e0b1c6c1edc710904022fcb9821904196606280006cf41afb06cfcdb01b2f06ca81b3406d801b6106cc41a7a06cf01b390a6064a8192b1307f86b10aa1a20f616e1aa1ed4ac13360e30701280f442c0e471a801ae006886a5f716c12ff2607ab060b41ae5060c41832363a6dc54a055f83ee9b5d0e810659c3fc006cd01b2b069d41b3c36706cec1b2f06c8c1b2c06ca85f42845a42944adb0a200a9735044c03b9c6c3f1cedea41ac29c3bd09d667b06aec19fc065a48f01a3d0cb6b924186d348060a421980ad1c006bd01b3806c8c1aec06b80ca8ca4400d901b3506cd003b1508106afc298006bf8e7a6063e419e0060f018ed35fc429cca00069bc1aff06cc41aa9060a018295b9060a83d43f0193c001b2d06c901b3406cd4d801b3006cc41b2806bf049100658c1a37067d85d81f81ec4a967350654210e90a1501e85884b41abc069ac56b30d2d818671a592d4ac1001b3306cb8bf6e63152c106adc1936001ae506be81b3106cb01aef069a9fd1de1df5fd81ab77f90608c006bfc1b2f06ca01b3006c8c1b2006bdc1b2b06be41ae2064f819f1063a59c0f07612541df9bed86ae0618b6bb2e6817fd2419397e92f65b43330abdb7e52b042064c81ab36242fd2ff001a6606ca01af606bd1abe612d4ac1064cd8e108681066d258ed4ac1064c1ff0bf29b6e0e81a6db43a0429cfdc2a018be46907d321001aff3320b3060b02d4182a0b2001b2206be41b2006bd41b2506b801b2606c841aed06af81afe3311670f506f06c0fb1dc9963f20ba06b24519dd04cdef418ef67652806a9d3ac80f106ad41aab3529c21f3119c59e02c8182b0b4060a42c4006af41b2006c941af506a981aaa4ea2212235fc00edc7104b803b41a6f001af606bf41aff06bf81abd06bc81b2206ba81b2306aec1afb32e06a91ff41b0031509410680f7a97c54b05dbc5883c2a5f14ac172040fb148819418e94e512da98b52b06d4f14ac10e90b27b506ab41aa314183047f06a0f6068d025610aa0608c2b018210a9001afd06ad41ab706b901aed069f93d81932563081b41a3e1b0068dc006b9529819ee0fc06695fe0c5908281065b4006b8c1aea06be8c941ab85f1061c45eee4f14ac11a80699c0260c48106994ad0795fc8c61d4281009821204e154e41920668066fec742906e5b1d2c15af36b060d98e608681001aea2fd07e7f70a02c006b9c1aa506abc1a2a06aac1aa906ae81af12fc06adc1aec06bb41ab806afdd948424100b9753041a6c06889f89f84a4f143267b06199f99fe18e614a81271677069e43aa50e01364068ac19b0a98ec7b0419b2067b81a3d18a89e069c0197a94b752a04865d4281069c51adfe436e48601076b9c742a05fb4006ab81ab073226b46826c0649d0ac480006b881a7806a9019ff069e81ae106ab41aaf06ae419f97b97b800b8753041a2a0669818f3062801a6b0679d9bf1d4842416bf7e47f6dbe754a065b9d52811f3)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1063f037ac6b933f06ea0196054185c063a29b71d68172b001c2b06f901c280709c1be006fa81bff06fd50ddb80187673b06ea0cd018eb3b7060cc18e6964c72b0592e54a813af360dbec96a04182618006f801c270708c1c2406fc41be606fed0cdaf0187273706e901bcfa03e8eccce418de9b6bb1528106398ff4182e3b706385fa259314ac10608f6bb25a8100fec9504006eec1c2106ef41c2206f9c1bfe06ffc1bea42e06fd81bec06f841b3c06e0644f133206afc1abd06da019be06b91d8dadc186d73206dfc1a863e30a33ae7f1541833065c01971ecbf75b04032e14410f3ec8f75b04cc5df818bf0609cec018f30a4063ca18f1cac1001bfc06ee01bee06fd81bf906fe81be542906fc41bb206f9c1be20697d3b0cb41aba06ae01a2c06c801b63066e50ec1b7a065239063b08064b0f8661484241065a8182d065ac1b7722aa3db52a076fb1d6813a608cb1de5fa018ba13b74006fb41bf606fa01bf542506ccc1be306f8550659c1968227068a01abb066cc192c14d062d19fc2f4faed0f1cac100edc53045ed3f459819fc06cb83b43b81aa10ef063a83c03c45dd39c5e019ae53916d3f1001bea06fcc1bf206fd41bb106cc01bbe42206f941be906f9c18984e532606acc1ab1068941af906cf019b2781b2e5c5e8284f064a4372e6201b985219068f614a8114dffb71c8641d8ec75a061b71d68134006fac1bec06f80b00cb7230419b76e4964b72b0403658c81a3d642a043fb58e01d6ec54a04006fa01ba106f9c1ba306ef81bb006df4fd01ba706ef01bad06f901bb906ec81be506edc9073067dc1ab3292dcbe01aa506a8c1b2e066919f4183306d9502ae2fa727767065fc1b337b52f1062a365bb16c17b63737ef00d986005fdd50f1cac13c19220fed868041b3f3f63b1528107e0a1a3d842a041fee131cac1064815b0006f801b7906ef01bbf06dec1afa06ea01bb406dd41b7f06e941baa06ef41baf06be07543752b052b8bbc1a7c069e81b25065ec19ee06a859d0182a06cf07204a090668819761418f22f173e7ac061fdeb9f9e8ee54a817ef063ec032548c106ce08b8c954a041dc1e959c1e418fb001bb706bd41ba306ee01baa06bce8f72ca81123065f41971c75432904031d4981a3dc72a041aba6210af068f41aae072069b86543710b041cc1d003e106df41ba606ed41ba906da01b7f06ed81bb406dc01bab63106eb81aef06e941bb206ec47dc694186d0fb065fdc9908c19a006207606bb4193a482d46e6a1f14ac107d2dbd4e841a760678c1970631065dc1a7f065ac71ec06cec296ea1d464106080e8dcc8e85dcc2887bc18e606e0ab06aa98e084281637510a06e0b146c1fec510904006ba01b6106db41b763ba06e881b6306ebc1b7306de01b7d06dfffb2e1e41064c81ae143e738063a8cf8506380cb51c0be8afccb9cb0193977a066652971b05dec795ef47981b27332537331063ac1a36bb2da810691e7068066001ba706e981b7e06b901b6506d8c1bab06df41b6906dbced81b7b06dd01b7206de4717a06b063ada98192f064b418620f0065d1bec3d07b16b549c7f81922067b478c306af90ec18e733900c752304732946c3cca87941ae4064d5b1e332f32e06bec1aac069c018bc7f532d06cc9c0657419c006e941ba406df01b6306b881ba106ea41b613b406db41b7206dc01b7906ca850a80710ee1ac069064b41ae01780618019726f91ea0f51e047506cbc1b380a55ea064210804abd0a1d46817e3066b94b2e1b152c106b9c8e41ae0001ba106e801b3f06af8ec01b7806db81ba506e8c1b75065064a45d0183c0ea065b9bd43b8798f101a665e6091c45b44a4cf8cfc1abf001b7606db41b7706cf01b6806e901b6b0688402590c01063dc18fa326069913fc19e5060e81b20065d10cc1b2e52732f069981aa00bd001b7e06df41ba006cf0eb41b7506e841b601e33039c196b065b0e171060e4b 0x106595fb2e990ca4100a864604193f5280750760ff2fb06fc91c41bf606fe46d403f71cc142243707195094192a067981b744202bb5c84241479fc72109041b2aa43d72b06a4f5cac115d50c42410649c1b24965b72b050a50ad0b01a3843842e437434632b94c72b040072a81ca1071d81afe33b441b6406bc0193443933433533e001ca8071981c68072b81c77072a81c75072801c62071c01ca9071f01c2a070a1ac01a2506fc41bf36f7060e8026150813e806fc57c03d01a7f06bf03064c8dc9b941c2b33606bb8cbccc0ce4cd3b71c824143633133233b001ca6071d01b6033f3ff001c7f071901ca8070f01ca6071cc1c3e072a41c7d071e81caa071c41ca5071e01ca46f56bb7ea06d981ab806d901a6f06dd0dacee418aa2f6069801a7c063ccbb1dd018282ed065e0ed819bcb965329041bb82f92ee2f046d0de8dc80bde9b6e16812f500cccbb4bacbbc0072881ca1070f81c79083c5bbd7c4bc4183206d8800728c1ca4070fc1c3d072941ca14b0072801bbe071d41c6c071dc1c69071b83c1b91b95bb9edc399ed01c210ec5733b47390746a76215bb067f01ae706e0b7067c819f30a468a063dc1b3f36806d81ae0da41b62b63c72b047068a0af0af4036d8c810b91472be06ef68f594a8106f8ea76d9281d6ec75a04facae8fb818b006fe80071e81c6606cd01bfd06490d900071f81c7a070e01c76071e41c6e071941c70070d81c676e77b06b16a0067d4182a5e106fe839419ac065d419a7421081bb806efcfa41c2c3ec066b41bf8066ac0071bccc018253e8001c7a071b81c36071ac1c7c071a81c780718c1c6f071d01c77071b01c344a7067a419ea6e57ae4e93e13e2060a17e16fc2f55a8eac1be17ab064cc1935066e10b10a89066a81973064d819a5864c72b0592614a810dc9438041b7b081bb3060883f41bee07a079001c67070f81bb3066fb723dd6c1a9c854a0653214a81066900071c81c2e071d01c66071bd1fc1c7006eb41c2c071901c62070f41c38070ec2f9e8c19e1067881cca5f006ad99d819eb0b55623a306ee41bf06bd067e819f82db8cab0ab4fe442af06eb84942f41bb513113012e06fb818a4852c71b04506f901b7506be019a5126b9c854a04490fd40071b41c6c0719c1baa071c41c63071851f01c35067d42e1b7a006fb4182f76e70398c903e49ec029949012aeb6c854a04ee81bbc0a62108041bc19f31e18b1c6c1001c6a070981c33071a01c67070a81c3547706e941c6c070f01c24070f9dec19b9066e81aea62dcac10ac53937a06ec1ad1fdd28179c1aad06f9c2c818e9641be506b06c301ba2067c419ef098210805ae46060a09d0406edc1bbe3c36594a013b4d9ec86a057b41a80070dd8ccaf45e81b6ccb8521904b001c6306ffc1c23070d41c2c070b81c60470071841be10a653337406ea818e306eff5d50ca410fed758049f8193106df43f42b29b6d528143306e8c4ffb6d486415660fd063909fc2ac0070a41c3e06fe81bfe070f01c3b46b070e01bf8071801c27070c1dbc19ae0a152e36f06e9418be06006106ef01bba7daa5fb11d568c7d4196e064ddec9a8deac27fe06e84192e07f431001c3b070b81c2f06de11a81c3a06ff57d0196807a7e862b2b5a94c72b045c41b630d9421804192fd9ecb8a0767b15281d9ec84a041e50c210f14ac16f4001c2e070d118c1c26070a81c38070a01c3606fc01bf2070cc1b71070c01bf60a307952636706df5a8477e446d67767807f00c765505da4f88194fcc19c1b7506e901b3c07306dc4ab4198fc76bb1da8167a672669ba85219041aef93d852a04f9019ba06588fdde9a992dcac1001c3006fb01b6b070c41c2a070b41c2e43d070881c2506fec1bf9070801c2707d07352036106ddd1bdd841bae07977206bb81a60067b41aec06cd100da3218040290c8c1066d25e8c828100da4340478c193c3f116e065ec197c347) (cond (Nat.blt j 13) 0x40076fc1dbe068b40076f81dbd0749c0076f41dbc543732b040075dea5ac86c1001db906ebc0076e01a6a001da2073f00076e41da1062e80076e41da0064840076ac1da14ee001d7ea7dcb5a040075f0182e001d7b060e40075c419ba001d70068c00075bc19f5001dab074d40076ac1c22016e46ac0075d1ab00075f01ce6016d94ac0075e003b71cc1001d3c00cb975040074e81935001d375b01f8001d74069c80075cc1ca8001d6906ad00075c1cd80075c06f00075981b35001d71732001d7000d9862040075b83b261a01001d6c06aa80075ac18f6001d6a066a40075a418b4001d68062d400759c1ba2001d3a6f301fb402e1d801001d3706c940074d9ee400748002e1d5c1001d6c074901ced001d32060e00075a002a1d0c1001d6807481ce80074e9be80074b41ab4001cfb00a7541040074e01861001d37070b00074a01c3e001d336f2001d32070800074c419f5001d397a8001d3877b01598fb00073b81d230668c0073ac1d223a5001d384640158bfb2d4a41001ced56b014fffb1cca41001d2c073ed4c40074b1fd40074addc00074a81af4001d2a074a7ed50ca41001d280749c1af5001d27074981ae2001d26074941ca6001d25074905c00074901d23771001cfa53b001cf906afc0530fecb21904052e4ae001ceb43f001d20072e5ed40073f81cba42f001cbbba75219040073d419a8001c35067b80073a7b725c24101490df40073851b00072cee9d48241001ced0054203040073bc1cee530001cee061001ce96b3001c290709c0073bc1cea073ac1ca90729c1cad072e01ca1301ac4e9ce1bc41c32061ec1a66070d018d8e90a8a0c1ae1792caa16dcac172a0c83e142307189de0196c06fc0f06dcc19e1476068c00073a41ca5073a01cab072d81ce7072f41ced4f8069138736061e58e01c30070c9489cb1cb588ca738071a54e1fa019a006699380196b0719cce9088972606fc9f9d2a4dc40072981cec073901cbf073841cae0739c1caa073a01ca4071f93dc1cb3072d401950981208d40194c98106684198197513572972a62072d0086427058b0442d53933c6eb069801c2c070b9cc81875750918d12b0db01a2a0b7066898068ac33fe773070f8a067e109d1ad1a51c41b3b06cf81b6e06fac1976070e91b2d931cac1651b59a51bd1b804f2072d41ce50739c1cb74720f54a1070941c21001c7e073881ca4073841caf4f1072d81ce606213172f061c98c41c29070ac44fb7257265fc0c1c6206ce45068881a2b065a419644b907180fee5b6e128147006fa92840072d81cbc072881c7e073901cbf073801c7c072b41c764ef072ac180196f12f72d7f630d065ad4d1f6db981c27061c01a3b070a41b7e09854080576f63fe181b3652d3ff547210a044071c10c01ba900db875076e3b1ec137046b065951a80072fc1c77072ec1cba071e41cb1072993a81caf6c252912a7287f1581c2206de5bc8dc54a01c2037006fe4dc80072c41cba072e41c78072f81c76072c13a44a5c9dfc15070841b786f142b685061f1b841c323b108dc149cdc4dbc0071ec1cb5072ec1c77072c01cb9072f41cb7072bc1c75072981c7f072e04a14070801c2172606ddd0a84061edb801c316f57ef6f0477070881869459065a0518196452d330070e41c6b42b00da94404fe81c360da431804d98cf8de11f80071e01cb2072d01cad071d01caa072e81ca0072b13941cb5072d81c720728c1ca154ff449515fd3fe6bc068c41bfd06dd109cdf81bff72306198e3f552b06ff96 0x100311d0da743804010e0ef00558da74cb2b040116069d8ec74a040101941ce10040c361086010055c7900143065984cb2b040101c419a80041e1004506ac011b0ff003681941e3300331e98008f1ad01714e4418cf7d2076fc1be31b4a75cb2b0586148281071d8365842010e90043d6d8eca7a040141882b00102a401060ec0040bc003173002174006342b401593018350053018363b2de81005385980143e401540d875480402566ab009641e80204a401c4b001c3060a401c3c801cb1620090f700b16400c0f900c0ef00b0ef00a12400912a0081620080bb0080f500813e0070f70076bd0060a90050a90040b90030ed0020f000aa03e43d06e45e8c0bf0e74be1828440e90ccbc2e8262013c0af5610030e82c2f83992f4232e0b91b813767c2a7142805e43fc5804d01d81cc18ac6a6641af65c7ec2c81b41cb100a0bd1b7084d99ec4844941d43d80243ac6d8a944cc199e95a8421201240740f500807f0ae1b52a41320657a40ea12f66e081f45d83f84a93b07f818750b706f4af5fc0670ab06df801c3a44b83b85d4a8c3f44a44c41aeb066081941901f9a8d9b52b81c42d83f87f4017406bc03d41932182e4a883ec4bc38c4c9206fdc20b40a30a412c06c1f613f126064c418af00a843ec4b85cc1aef0f4442b049850b80e04b70f90ec00b86410438002e591c1326da9e74b043e41ca206b005bc9f44a44a82b85902f8e076064b41aeb1c2ec20af3245630fb06fb41c400ef07d1261f00c49c1c0036e15010f8003b41ec4907b83f84a29b6dd6811250c2dc1b84982e890fb0720bb12906fa41f595ffb84c73b058843622003cd606a07a004e448d4f02a831347f8983b72b05dad88c00ed06e0648d8610c28196b531a05da0007d287e828c01370b20e40b11621a12700fd12606406f80307c2090ae0a25361f90a40e30a65218041b601740765e7004d44901881bbe1230610b00e50fe0af07f17f26e1310fa0fb079121235744068b01b3c535381c78072b03071342b14d0288bd418f80a01281e22fb52e0f1cac15fa5fb763004f89b01aba06bd04c01b63003f81d84804c8485f06eedd13d17c26b07b4e853353453512c0a80a6062a81bc1c02990820112507206ae01b3b067c84b81c41a01b61071d019f45a43c4e019f60bf001db20779d4980077f16f40077f1eb40076ad89bb2bed6c101893b1fed6c1001de006ad80076fc1d70001dad066840076b1ca80076ac1837001daa064f40076e95a80076e76d79cac1001de9743cb2b0400779c7d00076943f80076f18cc0077901c7e001de3062f800778c1de206cd00077881de1543b52b040076f819aa))))

theorem ok : empty (outer blk 14 700 15 0 start).last = true := by decide +kernel

end CC8d

namespace CC8e

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,false)],[(1657,true)],[(1673,true)],[(837,false)],[(2748,true)],[(1946,false)],[(3567,true)],[(291,true)],[(1383,false)],[(564,false)],[(2765,true)],[(3021,false)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8e

namespace CC8e

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1a9cb64a046a83f71920100a9436046c81986ec19c01fc1ed1ea1fd1f11e51e41b21ec1f01f91f81fa0a807f17217317617713c17417517a0a116312b17806cedcb709045fbb72dd24117e00ecb73044e802e5c8c1a86b74b0449403fadd411a900a8636042a0c8601983b72b05eedc86590510720e81a41a6146a7f9d4ca411b31b11b212413e0e91270cb9638046d86cd8e5c868107d007bc78c6fc6f07b87b07ac6dc7c06907a06f85905945984bc4c05d85a05a44b81c7fae61e4113413517913e13817a12217416f0f6985b70b044c10f2142810c85218044f58f214a810fdc438044f01a7739d5281dceb54a044e3ad484241dceb96a044d2592d4ac1006ac6cc6c07886fc6dc7906d85e07806c84e04e44e848c5d44ec4f82618c2010c986380432e18e01a9c863a0403218c810064302044fa196dcac186b754a045e1be754309044fb71b9d6c193c652a0401b71b41a71a41b61aa1b31ab1a617f12c12d12e12f184e43dc3e039839c3a04f84e84c04c44c84cc3f720e0112400cb832061b2e5281703fc02e60c0113d0a413e167006886cc6986c86a46946b86bc6ac685412d1310af0a306e072073184802d1ab75432907fad50a4186c754a0771fad6c1005e86b05d46b85f46846a46a85f04a04b01f8f1221231241250ac0f30b3edc87490428b723adec10ec13d638742a041fc2e7fadd0a41feb752905b0a90bcf7543290550dc82c1eb8f75b07fadc824163cb72a0618edcac10fdc6380773ae1a81005bc5b05cc5fc000003c117516617917a17b17d13316d0fb00cba82043c81f038c3c41e81b83881ed9008764205c0770ff0690647418ea1ed52c106144a1819d60c3a41c450700a500b75250401681617839218ed4ac1063004b05985cc5d0298c860107c06c128638721a041a82a8298c4201eb75209044d4016116ea6c743a069b1d4e81eb7432904ea6cb74a0590dd4ac100a643404013a164edc74290771f952c108742180795084241005944f45884b858c4d84e85984d42e818ea7f71e810ab063060eb75439069b1d5281edc752904f242b0dedc765904390032dd9810a98618042d1e0875218061ad486814c032e18010aa004ac4a04d84bc4ec4e04dc3c04a848c2bd865623ad50ca41eb75329041f82b82bc2c82cc1e01fc18c84201102d4842013bb72d4a410a0004944d04a44d43f04c84c44902a524d000eb7550403b2d5c1ec54329043f7152010a9863804294fedc521907add48641863c52b058e1d4a8107aedc875904012712b0752108043b2e61d4a4171921d4e81003d84944983e83b83e43f049c3d44882ec48c1e81a82a5952010fa986806a7fade8106807800ca87104032a5c410670683428c32dd520186cb75a065b2dd681a6cb75a042cc1ac28c02995101edc8729041ac1f3b725c6416c2b03261520134e543721b07adc8424106a0ba069852971b0400f50e90e50e20f40e80bd0f20f10e40f60aa06a06b06c00b8753041a18641b41b9306c68032e98816935029432e152015029402e1944153b72d96413829a9add52816e62dd52810a64308042990c60100cb9600540a98438041c10e1d4a81438521a041a79d484241690e084281a3c982a07ae608641003883802fc2cc2c038c2dc2ac2c82f01e1865c7432e61a0159900b87230550e1cac10a9854806616dcac100a9864042a61920106e06f0630fdca68043f728e01b98e75b041903fae5a01a6cb54a061b2d528196b754a06592dcac10fdc8680429908601dc8e75b05d5084241a3c852a0428c84201002b41f41e82b02b82a81f01d42802a43f729e0100cba720402ea1c41edcb8790402ea5c41edcb979043f72a60100cba92043f72a20100ca98106a632dec1ca9872907b7261e41edcb72907b72dd6410fdc938043f7252010fdc9680550edcac100cb93204032e5081943b72b04bdcbe75b065b2d5281a9cb54a04ca9feb8a06e1b9d6c10cb864806a72e1a81643872b042a590e01001a41b8000023c1069e75432906a6dd52810fa9438042a50c2010a943180402a50d01a98fe7b042a4c860193b752a07f9d48241fe7521904039d4941431520b050d4842810a9310807f9c8424193b721a04000000cf04300edcb10400c80fedba804014000017c100dcba004000000bf0400001fc10fedca80401000000fc109865480401c8000009f05d950ca41004140150c9410000002bc1000004f040150c8c10000001bc1000001f0402a61c41 0x55587ec7f1716100b5425043dc1a06a7cb54a04ec46ac3f1800dca84041881b9d07084cb52a07b29d42410650fb00fb4ff0fb8fd4fc4ed8fc07a4fa4ff9088fc8ff4258c86010620f136437f0dca948041ec0372a5811b813600ba7570402e948c1943a52b0402610d81098321805d4ed4ac196a753a047806e0218c8601008643404af8036ea5810db98680402d4c9411e61e7a73b52b044ac19ae950ca411250b80a00b40b90b50751fb661d641640372588196da73a065b2dd281da7e54b046ec38803e73b23ba3b93e63bb00dca860437210e010ad0ae0b9218750a04aa836a086012b80741c3802fea32d0a8183cb42a0401d0c94196dc83a042e4cca7e54b04d00ea8ef0ec65aa10e810b02780984218042ce132dca81a84c52b0721394ac10b2db7e52b046aa5b6dd28186cb74a043fb65a010fec8680767b2a281feca75904037b3a23b03a33a73b33afdcbe85b07a150ca4133c36727c00a9860045bca1222f2eda9759040261d44114abea32dd28100b7523044e0b92125d4a812e200e9cde45c8dc8e94e98d80cb772ff9ec12bc1b82e098b753a04b804e8b88d9c4ecb844f403743773a837636f3a30b00cba96804c97b6a61e4132833ca98b75b0436a50e01439852a04037016937e3693a237d3753723a123a06506626cdcb74290402e1d00116f2fe843b52b043f03c0ad41c2e63952c1129143d43cf6a3952c10fda868076bfae6811f200584dd8dd4d84da1d79f26400dca60069b5d0e81a6cb43a075d394ac143b521a07f948424100d98dcc4e8dbcdb8dacd84ce8ce4cf0dc8c9cd8d65d81651661672fd32800dcb55044f9b987b51b058987b50b042b90861c2c1f5421090419c36610a0196cb42a0419c9fb263952c1a98c54b043fb25a010a982180436a60a012e93c03fb2d4100872100418e632dd28173adfd52c1721b50b07b6dd02411b70b61361eb0b8a6db73a04033e33212633b33a32632d2f3dcbfe5b07f950ca41dcbe54b04ad0ad49e801d50cc128b26dedcb5090402dd40c1223edcb51904ae832dd0e01241d45742b51b046b07f8018c8481303658860100cc8be8c84c98aacab09c4021d0c810d9843806612d4ac100d9864041b479d8e108681a74b52b043658c60196a743a040421750b05086d42c196a742a06632d0a81a74b50b0436608601218740a0402f22f12f52fd2fe3222f02e92b62fa07e502ec0372a4810feda980772d50a411e507d2369fad6c107e0da7438069d72cac1a74cb2b047bc6cc78de00ba4bb4ba0b84be8c0b30dca9680478c2ce61f2d6c100bc800000bc12f42e22e52f62e91782f22e42bd2aa2ee00a6431043bc39837290e0100a54330402950c412a71b800eb75705a0dca988040372a5010feca980661e952c1987a53b043725da010a40ad98cba7a042a029b29fad6c10dca738043729da0198dca7a04029d0c410fd98680436618e017c180021d8c81060b54310904182e9d8ca4106008731080469ed508424117673a421a065d32cac1ca4eb2b04365d0e016f67fade8100aacae0adcaa0accad0a989fc9b150eccac1edcb3290402d50cc1dcb4329045e88caa5f2d2c1ca9eb7b06a5f2cec10da9868046b00261d0c10feca680425cc8601da9eb7b06a7fb1e811a81680feda68043f29b71ce81a6dc74a071cfacac1ec743290421d0c20108743180550ec82c1543b21b07b72c8241feb21090698f2cac1167009f89e89e49b41949c402a618816ea32d528100b98730402e1d5c1b854329046e801d509811250f0007421304c0a8421804438f98cb54a07b260ca411aa14718803ae60ca41eb98429042a60c6011a6318520a050e1c868106431080404c8ffae614a41ec985290773fae6810dc986804022e23523a2362652630611e81670a1129eca7529061a9d528196a754a04372a1a0100a86320402590d010964318072a3adec1eca87290459c3ac3a47fc258c420100322300fdcb304022923a22d2341ee23923623822822123517f1b61b40bb45d286ec6e02a04d80190c8c10065323044803cc3b002994d010e913a0a60f400dc755042a3b7150e41feb543906a1f152c117c0e80fd0e2743b52b0402201fd23022423122c22d1e51ff1f82141a51a61a91aa16f17613e24a1b73802990d81179edcb539046e661ed4ec11e30873218044f802dcc9411aea6cb73a0402291f91f62281fd22a1f11fc2251f81be17e17f1a01a11a21a31a41a50fdca4804032e90810986438045ac326192011b51a41a600b86530469869c6a06a44d690edcac1643b72b0419c6a86ac032d9081) (cond (Nat.blt j 3) 0x558d59159c2cd5a15e13e52dd2e019819c1a01ed23a4501b10d929a14edcac14f906d37e32a290840190c84133e42a096421804ca5298cc9760036e98811ee27c3250cb931804ba87be4edd42811ed09853080436a4c20106ea9c753a0400ab5640a756a53553c0aa53a0a85690a553e56e0714ef4ad3214ae71d793c11e90e1d428147b85b750a05f00852000432e0820100b842107b72d0a41008432104dcc39c01948001007520705942336c486fc2a5882014fa0096321053eea4edcac14eb00cb9400463bf4f04f24742f5a6db94a04c61c8281319720a04ad4bbc36a4c6011b8001e14d94bc1d94a94b94f14b11ed137a5802618c8142b37a37b5c36a58e014ba37e606d403725101583fb6920100dca4004290c4201a4c753a04007252e53052f4fb52207006e5265275235d2d51ccb9d1d032e1020100854020401d501414b343d0cb841805061d42810075205040372dd413eb653872b0402e9d4c12e8096410805921c86814b836d3a7096520804d982618c601a96c75b040194c081316520a0449401d4c141094310806529d4e8101c4fb690b10de12dd4a810cb84380402e44f94ef4fd4ec4fb4f537f4f04f84f76d3993ad39165d2c53b4f9cbbcbc0bc44b08d8fec790032e150142b00b65030402e148c107e0b21ab1bd1be4a44af06e07b1f21ad1ac1a7781f41f04dc32e10a0100e5325069dad52c1db8e54b0563eb00dc8750772394ec13a90c83218040329d0c110bdd1d05a20edd0a813363313670f137b1e7a6db83a045a499c04eb4ea352d93b52f494a34be4ef21388adb723d52c13b82e02e12e20fd2273ec36312b0720a61b11b206b1acdcfeb8a06e1b952c132c3620ec1e21f446a06700c9843045b8a90a8c00d3a92cfb6e61e410034bb4260034ae4b543e0034ad4b443f0034e343b0024e343c0138d2bd3892d92c87eaa72e9e8127b1f4012e52dcd8caa12f52f13812d13852bd2a12b51d52c46e43f86a06e941a41a51a63a1f2d0e81008743005e0cb876805e7c1800190c94112b45246747200cba540418084344353fa0741cb850fa62dd0e813e700ba75104bfc3844c09d8be83d832ea1a0132fa8b754a042e0d883e69b720e8113022e012b8ce12b12c92c52892d91f52911a92992952d49f52a5a0cba768050b50b8fcc1b45e05e555971ad17c1ae17a0dc8768061f2d0a8100874200437210a0100c86410771b952c100b4325043f0015084c1e852109044fd0d9184dd8032dd5012073210ab33517796cb43a044d03258860100dc96004037298810f01fe06a1af1201f80a98428047ec4a41a85904d08f88fc047347b46c26c4a14a046e4784394a547532746b4714a316816917d0cb7428076df952c100dcb850401d940c1421650b0426190a010876428045945dc58fb72d5241009863404db0af160a3a98db7b0721b952c1642d85ec3fb20e0108762080432dd8a0183a762a044c401884041feb76490432ea0e01861b50b076a3adec1a86b54b0436a186010108890642108064e9d0a81137010ed0e918d1ad0dd0f90c90e4ffc4c0032ea5813a8064987b54b05017b2221a016916a07e13d0da762804c80af837218e011824c842010872108064f69ca81a72b51b040435621750b044e82618860186cb42a04043643842942d43143e42a3f222542543943a42e3a10b90601f717506a06b06c23123206d0b2061062601b85c9e0d70fb1ea22d121120134122d98e54b041c82981c0016742742f42b3f043743c43a42a42342c224707f0c902dde3ba7418437250e01067068987b52b0436e5da0100b987104ebc5b803261c411f0438742a04db610e94ac10b7a987509044f7b261d641eda8759065b6a1281cbda84a04032e100196cb84a044983d43981dffb21d641d9ec84a043650c6010d94218046f6532dca810e801080fccfed0a0fd0ef1088fdd08cfe102111f01e82f036b0a3287844fd4 0x13ab4602e42a3114661b8e754a043cca63a852a04b316c8046766766e1bc67b1ba67867c66c4e06215bf5e05ae2f74a40a70052105059801b02c118c02e10941529638521a06086dc2c1660b85e72b076a39cac1daeb86a058ea086810da64380432e98e01a64b72b0401ad67466f1b063b66266463f1ab1ae6281af6705f64b95f55b36255a607d5f407e5b45a24783eb37512100dba900465a42efa98b72b058894998913f16f52847639821a0614adc2c14fc631010d10d86ad8d86a19bd8f588d9ac6a98fd9859a86a57c56841e17bcc0b01725f05ae5af57d2e66c3c14dd7858c43d9f62e2c1b0dc00372a401061a9d754a058e614a8162347ba9fed8a056db639d5281d86e75b068f610a81a3d862a0551fb097e01e57e57dc06391a04605f5242d001a35f963717e1a166117f62c6336656346386606316355ef5e65a45a55730e65e75770a66270ec414220009843204cd04e97a82b0afcb857c0372a4e0193a652a064ea14a81da6e75b042c551a91a83fc43a643a72b050d8842810cba6480698adc6c1ba6e75b064f698a81d9eba8a043fb64e0100ff0ff85d57f98945cc5c45c17ad8bd8c98cd8a58a989d88d6e15d95dd5956f41fc2e002e1c4c12adcbfed7a056dc1bd59d31f05a72c4a01e5c0740984208055a81d610adc6c15f51e7652871b042e7b5d486415f0436520a042d82a148201429a98d75b061929cac132e17507e1760da84380401671681691646265f71625fb62b53d1217d4dd5890e5d4a8193a752a0579a8edd4a8153e0cba93804036e4d0100dba30056ec3fb68e012a127f005844fd7e57fd7a97c57f57f84f17ed7b17d84f56dd7cd6956916a5d5351a35625635310f952f42800b874304500753250616dd4a815371212781235362622274b91a12f883b752a044a86851910fd1d47fd2a48a04c09e0dd8013c13a5f61375f95fe5fa5ec5e51385f05f15a052a2370cb8218055f968d752f0b75408043c81914ec1843bc2e0181485d42c12f30054203041b595e12dc86815a223b52f0c98438059098431804261042010ae495d80150c0c15b600541010506dd42810ac0f100751050453af963a72b04259082013b447b430864b72b050ccfa48016d56f04ad6e978d7b96f84a55c002e5d4c156e2674e85a3a9b753a049a56bc99e4f2d0681362a6dc93a051d98e5d46813f853406d57b436521a0405e25e35b55ae57c0b75710cb54080401235795e00fe5b35ac5e15b45b15b55e556600b9847055b479002590d8146d843b72b055902e01ea612dcac107a4f70984308050edd4281543750b049a0dec4e08e0cd55d08e48ec05b50f757107900754210439024a43cad019403a20f75b70f95a75b15ae5a25a95b60f55ad5aa5ab53c13b0ae0760986208041d802e9c8c10a784a720a0432ea1201a86b72b053d53d82942994e13882e41a82f82a91d13902b08b5706924837309643080559959036a192013f8862b71b042b180962108042b5957196a852a04ac76a39d6c12b100dd83b03a83ad6ad5d95f43a558d5ed6a83995fd6883a01ac2dc18801c84141003210204287b71c864152d4eb4ec07a07b07c52e4b80af06007f46a3b32032e552012223089558558d4d250f1cac148a4bd06b32114bed3ad3b13895a654adc6c1da9e75b042a5482010038d5b55d03896896843815c969888149d3953992d0eb550e5cac1188807f836a552012ea56dcac109521080400be56856f0bd57d0bb56d57657c0bc57447c1fb5224e04e14af3a8523edcb7190590e5cac15300cb96480538a596dcac11f906521080426148201852b71b0400b55740b34b832d794a8fdd4a000b50b65720b10b253f5660b457452c573)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x43e18b5a90ef07999f43e8f8dc915d1bf43f5ac03fc481bd906f76f5014aca81d81ccca89cc1cd9cadcc9be1cfc9f9cd0a2ff6e66e51ac0aa07b1ae07c0741a36a36a467223a3bb1e54651bf521247adc8c800a8656046d32a39d6c11231af6f31ae0d96438043ad9ec19ea0adc6c1d9eca6a064f6a0a8112701ce1ca41e83f4eec4dcee9bcc027873872e73727667b6fe1e11a85a06ed6eb009e49e09ddcddc89ca49d5c9dca9cadcedcd9af02845e81d59e99ed9a55886ddaf48c54fc2bcfb41a9bb044ef4fc66f4f80613b52b56f14b20a63b63b40094321046dc3ac7e46e07f8c6548281013f53fdcd09c9cc89d9c9dce09d1bfdc99ccdc85ca1cb5c901f81c819c021909c16b817600b86450402190dc16746e65390a93e717d06c0656b26b517f6756631bf3ac1214e8431870b04c6f800d752505bcca15b250d002194841060582e02dd70ba0b90da6548042ea996dcac10bb009b49b1bd9bf49adcadca89a5bedbfdcbdac19b99bd8f54d86adac48953cd6ed3bd78d3b29b5d52813a84a56e43a93a73ab1abb852109050e5486811aa01bdc9a5cad3c13c9bc9be499dc9dc98995bd1afdbedbe9ab19a99ad8e76e39d6c16b43a14bd6ee0f6ed72109054b41f418ceec5c418196a66a91731686ab1ff0063214050429078079250d402990c01eda632904037299810dc643804363c37d06c4e164cb52a046bc023e6fe6fd23c6fc6e96f06a36616626301ac5264060a71d0ea086810a8008f1bf1be9bec8f9bb1b9dbb88e9bbdaa9a845a1716a13f63f66062e1aa524072a4cb82a0419c290299486010a20bfa85b72b0429c36a14e01a6cb84a0428837298e010a301b81b9c8d5bd5bd1be5ba48cd9e98e18e589d3f4dd2a76e1a81a98d72b043a91b9aa69b6e12812e96640dc96380592614a810a400b8525041e004b92306e16f222e22c6bb6e46e56e26bd2296e06b96ed4f606660c3a467313a24372a120166e6711303686732734eb6a017cedb8659054d15b87a861b93f100dba42041f6a76e12814eb36a6436780849d258db182b401ad1aec8a5ba489dba19b98b18b57ed3c5a986e0dac7a81f806ab6aa1251e91b7012c889c8a5af4895ac9ae5b99af9badb95adc9b45d99b19e95a47954bd9b44cd1843a72b044d2a1add6c11360098642053893b1c008432504de46f4cf8d8836a59201093d1a95a9040ff1e31879471e600885b85b807fdafdacdab1ac59998918957cc5bd99d3a59bd51365802a614c11c259486010985218043ec1cc6fea5add6c11e00cba9480652a14e81007e9ae5ab52521870b04543a852a04e3e9007ddadc7d1aedab87d5ad9ab5a91a89aa5aadaa98f57b58f17e97ed7a57a92fc3903941e18eca841b4e23d4b566a4b94ff865b70b043cc8ed7cd486dc2c12fbdb6e75b059893c2532d4a812b40a9421804bb803721001a9db64a04bac036a10c13b400a8432076b9d52813be0da421806932d4a81011d47a9ab99d59f079daa59f99e59887a01818c17801ac2dd8b89d06c58bd7b44bc1e52c802e1c0c132463e4f20cb8628058861c2c11d088eb1813878d9d05bc63b66f394fc2a58860166a53496cb82a07279d5281639842a043b258e01011b1a846fc6f9a8078478d9b19cda959d18e59c589c5ed1847b47b81e93a98997918d975b70620af1a817906fedc7509057916c8bed2a0bfcc86a71d5281 0x5fa9f95ef5f85fb5f81f89f91d90eb5ae81b9e9ddf06fbb5d50a417722390630647307316ff7772e52723650652785402e6180166e0606e052e4481ed2b94f10a81224f01e3761a3cb52a0419dded1b49d5cf94adc428100a642605e90e9fb71c42410a621080468618b1c6c11a21a400c8df95f85ec1edcc95ed5fa5ef1f91ee1eedee46b49a86d0cf46e0195df9da9ca1ca5bddbe1be5dad1907098641804da801908441642b71b046ac8d10e618a814625e51a31a493a862a046946a83f06ac6b06b402ff7bf7aa7b17be7b27dde1db5d91da5c89dd2e1908641009643004743e17f76d01ef1e9deb9eedecdec9ebdc77576a761766643a52b05ca16e4399ca55f8de6a1b2d6c13ba01e99dc4beded5e91eacbe5ee5ee1ea4bddeb1eb5cf9bf1bf5bac8f8cc4990894f4113786a565dc82d1d9dd8c6a17f5db12642871b04c915e9584d183947b1db0ef85e83a24e990a8117b93a842a05d95c8c1e48ac021084c10d96428041e81e46841ec02f47b32f17b277e2f37a32f27a557e7a67386f676676842e4d1f7f9d0ca4176b76062f6f66e45bd23273c4307687611579438802a58c81b96e74b04d56c0bb62fa6c954a044ec4f402ee2ec7797a02ef7ae7ad2ed2eb7a57a17335b922e22823322a6f16f26e023939d9dcf1ce1cd258edcac116642d6f852206122a13b0646fa0b801de5e88bb4bacbb0ba9ea0bb9df1d91dddeb1eaddfddeddf9e80ba5cc5cd8c76573a6781f8543a72b0432e9520122f322a52b71b057b618e94ac156a5316eb73b73d5b32282222246ec6ba23317717b6fe0a31a92754ad0640be0b5a3c952a068f194a81a42b71b05cef7279d6c15ef00a842605cc8c802a0842010b23ef4c4ed548076c7737397271423606f717b01e81dfcb81df8af4b89dc1daddc9df1db4af9ce1dd1c98427a1a43fc3ab83a752a04cc4bb0695ad4a90f95abdae9ae4a99c91b89b8dac46918f0ab825e36773a362d3e42b43fc4fa01da5dc0aeddd1dd5c91ad022a33e45a65e70e932432300af4aecaf9df4af1dd1df1dbdda1da8ae9dc5c8dacdc896a07f47ddb81b85abdab569554f26e56e46e22fc6b77326e323b1e07335ad6ec53228fddcac1e1ba1ba476b90cb5218054d1ad14c82ae54adc2c1feb5209053d42a548601da9eb5b0402b82b62b57642b477776e7627692b776b77676a6fc6ba3dafdcb1bf5af9cb5b99aedaf1af5a9c43f16e25b60786a907272557f0ef6ad2f642d6b11ba4ec5a21f71f10e3b952109041e1ba02953c47cc3a90ea54a810ea4a60eb014fcac8ad4acddd1dccad1dadcfdd98abdcb1d84ac5d91da1be8c6bb6f96b76bc72972a6e300db96204f81aa5ab46d9addae1ae53a15f87cc7b5a94fb87e18fdba4214842017351ee06d6bdd98e75b0466af982b71b058ea60a81a3d982a043f45bda8f6bae5a810fb01d81a8d6cc1ec3698c2014e663a952a0479c02a97682a776773473b2a476d73d7387696ee6ac6ad67b1f76ef1ee4ca0fb3e83e94e41fa67e0c7d1cbd26a0649853a0405322a72a973676b73a6ff2a273473273973b2a673d7662a56ec0b11aa4480f90fa098210805af0f9459c03728c81a3cb82a07b6e0864100db842043fb612011b922e0775622306e73e16fb1ad07c0756e26e5) (cond (Nat.blt j 7) 0x1a96b54b0402a591413d04a907c6e5a94868196a721a052f9f9294adc2c1060e12b2e979cac12b21aa0feba9804af1bb45db67ae1281438520a043650c20100ea8eb18d41861060d4186a061981864060f8183c061a4183d0ea0657be7ef7f40608dfe17636a79dac146f6265f94af4e45330b82b50bf41eb1eb5fbd9c5d94842411b40784690714321b646320319086012f7dc6e74b05fd65aa152810dc961804f84c96a421a052c1ed86e767b2928147e12517d17600e84183706184182c37f06180183362c4bc7038550dd4ac100752130418276671ab7f87ed6bc7e47a27a377177277316115fc9fd032d90e0113fb64e72b05b8773fada816bb00df4183b060981837060c8182d060c4183a060b880bb59ebdfd1fa5f80a9c2c4372952016627ec27063863c0c6bc684032a14412ae7ac2aa4750a017416d001823060a8de0dd8182e060e01837623142e1ad5ef5deddf1da9daf6bad9281daeb84a07adbdd6c127836d471017f4182e7ff374060d0dc81821060c018280609c182a0609818330b43dea1ee5dddde1d99fb44bdf88039d95412230677bd63b5385377e31a214582a5b5d6c100ca963059e45cf7279dac106117c3fa17e00dc0dbcdb5ff8182306089fe81821060bdf9c182836c060b8db9ed1ee42bdfa1ef56a8eb5df0bf05958c1891af54d14cdefca77277376163a72e1449ddd432b52b60a32b70a96318049ac59807fc06080dac182136836a7f836d060b018317ff060b5ec9dc1dc437737387b15321bf7721e063521cfc4fc6d9edc2b5f99eed6a0eadde8be858d8b9889d95f8dd50c42417bb6bc13c1e000dacd99ffdff8182b0609dfd9ff4da01822060a9ec02ac677f7b57e47b90feda88040372a0815b25b826d5a43a777652e1bb76c7af631085d45b12a5dc5d8def9d95d8403683637fc7fb060a1fcc18247ff7fa060b018270a80ddf1f85ed9eb5ec94b54b1ee05dd68ce99dd5de86e9dadeb84a85d827bd7706274a87ac4aa3f201fc8182706099fe4d9029df81eb1ef44a1ddc4e1999dc807f17f83667f37be36406095fd418263653617fa3637ab76976a7380a67bf1217ac2ab6f277c64ef8c26a2dee5eec22275a152b2b71b81331b67bc73d7767ec6390b42b14731bf4a60b67600b97640b700d94d98182506090d9018237f07f77bd7f57f8363362060a4a6f17aa6302a527f953b72b05d9dda031694297b80720b32a776a2a67690da95380528800608818213623603647ba7f27ed7f47f57f87f65487a76ee26e1d99a18e9cac136da84b72b05789d8decded473b82f80a07aa7b97ae23f547210a049e0ef9d8dcc4a907baa531cac152a964a72b043989b43847c0aa07207883809c86ac7d9da9cec38c3887a8390033e33c33a7fc7b47e77ee3397f37ec06081fc9fbdfede84f0842108048fc250842013b26e607a7b37a867773d73e72c2667a027f3d9899f08c01b8a8dbb94f17e0a94780788372992012d1e0b909943a72b0652994a8194a852a046ef29bdd6c126a266704a767f2a28112f0fd9438048e253698a811b91bb01f85fc04d91c84d50e594a8101fad6e1ef1e9ccbdfbccb5f99ee9f85fb9f8df95dd023a72255ed5f173273372127463727827a6bb6716e376572206f7a813c1bf0c7c13d07985811c5ea9eac6a46b86ac6b4032e32c3307be5b77ee7b97a6 0x544b64a3768d98eb7b05f98b9caed2b19de4f5d4a81060ec372a0e014ab47216e7642109040369d4c10da7648040062fd0a818e70639018e80628018ec062f1d062ec18be460061c8cd18f4186a5f42aa4ee00b754304183b543710b05fadec9296a61c42412f993cb72a04adc7d003724c812a67e92b07ea0d965280767ae1a811ec76347f6a44e11280018b45ef3fe062d908818e4420062ac18b2062cc18e06ab5418bf062dc186e0608c18240098544040261d5414e46330618138cca839d2a12e9fc1fc51061a17a97e12b178c39549149473214fa4be4f9737dc8fe7b05998cc803add4c1062908bc1e1f82e139cac15ec36b7383f32829c8c0029908c10a400da64405aec995adcbbc0062b0fe0fe818af062f0fd818b8062a8d062ac18b74be62d060e92f4c903852892d02fc4b81fe972dca817fa7fb7e943cb72a057896ecef5fc47c5d807a9eeaa32dd6817320713651828373ae12812290dc431806932dca815e31fb43a521a046a403f0062c0187b0628818aa1418a63ee062bd9ed932dca8107d7f27f37e17e27e30cb721805cb418600618418630711afdcfe76a041c8187507100fb018ac061f81877061f0187f0628c18ab6b4060c41832224060d84b01865060e829c952a5b8060f04147d0262152d52c52e00facfa4fb0fa818ab061d8187d0629c18af3e8061f818aa67612b0a67ff061901839060c01835216dc183b1fa6b30c41f71f96b632b3251361cbb81e1ca1fb9fbdef54a8ca1fc04ddfd96f08848801db6bae5281729060dd9991d003e9061d0187b3ea062a018a0062b46076060b9ad1fb0cbc183e1e87f152800fa0fa4f9c187f061ec18a80629018a7061cc187a062b0f944060b44a028dff01832061841836153f19a98c58dcd99ae01d5accca0c89fadfb1ac025273257ed63d1307ee12e7e463e66000fa0187a0628c18773e70629c18a63e5061c81879061f9abc288182c7ea7eb7b912706180183512c3c8c045257fb060c56cc18371f617236a6b2327060b57f0ca14a0dbd49c8e8ca50e6086811e963e23b17200187c061e018a50629018a1061c018773e2062a4182a1250a07f9060bc183e060cc24f966762e6342e95b1060d41c9efc999491498066f3e6061f8186f061d818a0061dc187b3e20628c18a4061c4187807112407f7f8060f41832072060a4bc03e81ac182e4ff712a99858d13a9b1292882e75782b27b0061b36d79cac1c84e72b0403b2614110183096db54a05d1b053c4ed3d397fb294a416284ee00f80187a3bc061e01871061a41870061f8187d061b81874061d41823060a03f81837060b01ac1b164a463b62e10032e10812e02ab501e1fc538cba4cb442f227607e3e9275865a72b059e8ae4006198ef4186e061ec187a061b520fb060d018202e70f10621c206319fb92dc0665061e0ee8ee01876061e41865061b0ef01871061e8186a7ff2e60fa0757ee32a3292ae6a27bd7be7ac060cc1828443fc02e149c12220663274f41a20a85218048b4267663d2ae7a406d0618198088c88889489089c8988a003b70618818693b9061dc18713b5061b4186e061d8e0640f7060c0194f7fc2e37ba7fd060b0182a6bf6f90a72b43750a037a37800ed818763b806198186c061841868061d5ff1fecb886c4b906c818c3d8182f7b92eb17e2e77b2060ad8ec06603b53b33b7061801875061bc1868061a41867061d01865301883d4182e063351ec1c018236f27fa2e10eb703b1ee1ee5e9dffd3c19f41824))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1065d4192e065a81960065e92e019690eb065b4197257c7331cf8953418206eb063e18d5ab455b25bd099eda882a14f43a4299dbc29d68419200c186e5346d4ec1941841833060001975065d019794b20ea063fd4c418315bb5d8d804b6064b01968064f83a41978065d9cfc193f0659c1973065d0196b6e9063d98cdaad9e5a815e9cc532c2994ec39c291db42955fc194f807a84ec2f9595a84463b47c73663c5ba1ed6802619101001971065d01965062b4ab7b2a1d6412a5019fc1974065901963065c81966065c0196a4ae06589cec1967065bc39419286756e5063c99f15d9cb4f1c2894ddfe880e30a07690a157b0613326aa53e5ab061a42d3b7214241201c018aa0619c021940c1636eda7659051d3723952c14a60929124f276a0608c184181f52b064d13c42c96c804ad736065ad9e8193d065bc193f064f819650e0065a819620648d9c1b8018ed6775717282a632dd68107c5317f46a45380618c18620bd07a76356a0620632750645a500c985307723f96c16305f056d3b417153256432a066feb751905c7fe76528352616e1b2428751a040064fc2e818d3ccd314a418b70da62180769b952c1001936671064d52891fc19660658928018fa064d0193906585cb42dc193c063b13f818a5062982d5adc18e466e56867c5306670a500987570428c19418fa06195fac1cc187c528468639752a049c104ff11ff169802dd09415a657757b3ef7b80a3648752a04192673c0a47f54764dc019b01930064c4193d0658418f5064e4193c064bc2c81934353f028018418f606185f9d989ac818bf66906f524060d418785636fa0b006d73606e5683818e767752b7fa2887f473b1910c47b64fb86cb72a04b521011e4192572677f4745fa4734e74f94e60019360af5f1feb7509057ed8d52e800ad064a0193a4e64e7b76e54b053a53ad3b17011d91d0192c064d819357bc0ab064c01928064841938064a418e00c1879061e81868061a52f4b4bb29183add942414e46204e906a6be32e00192e4767baba76509051852e12e800a7064c419290649018fd1d381fa53d9cc17f818a05fd011cc18e9471064d4192506490192b0a6064c019286fc063f019310745418ea060d5eed8d9a9818b363d0634f8060a41874061d41cc186c3760605376ee0a406172a06253c83cb72a04df1a062e8bc81b4cb01b8bf4753057f4eeeca7659055fe4e9d8a814ba00b76250432dd92017e372a061e92dd7cff950c2410018e20648418fe064b91a8192a064a418fa063f41fc192006490186d061b995300670682f774f67f062b0bb0fb4e0638c182e7b432606d62f636713c4182207d69c8dec6a32dce8100a8630048ce9b2dca8193a620a045a8cb76a07aea19641feb7659042d80063d818f9064981dc18f5064919dc18a42e46270da863804588036a1d41628750a07b69d4241010fc18f443d063f50ec1921063bc18e8063f018f0063e418b5072060061801861060bd9c8187f5223691262bf523062ade4751018382387a7231060841a418714bc68b843724c201100250c081500063c418fe43c43a063e818f90639418ec063d818b2063c10e01bc18ed6d1c818a8060f4183e70182c36666f061f0af0cfc37fe061b937e64b9062b3ae1486412bd73d0650f96bb0189d0e018f8063dc18e3063c90e81b418fa063a818fc063b018eb062c018ef64d903729ca01062969db2d6c1060e4183a0f985480663fb5e8100ed7530436615201553e1abc19401cc84816ea98cb73a053ec187a665061c97f18a92f97d5de802dd49c1 0x1066bc3e610e017346a6060fa63fade8177e6601418f6feb5219045a5d945d80068fc1a31068f41a30069841a34068dc1a3c7625f16637fa76a065e10d8192710026191814ec7306a20ff77b84a752a041839166762063c85cc0068d86bd5f01a3a068e41a25068b01a31068b41a3e068b819201c1b9ef819247af07366166e772063d8c066f1d99cfdfee5b1d52817600ddedde05b1d8da9a5b69d281001a331ac579068881a29068dc1a36067bc1a2a068ec1a2e068ac18fd101adeed2445064841c18f81c4197224a66b064bd8ec377600d98620523401aa068801a27068d41a34068a41a39543b52b041a1ee0f3bed50ca41063f5dac18ef1c19b576f06976a66a86da73a05e67f27663b1ec1340068b81a32068b01a27572067a069419fd0688819fb068bc1a300688c1a34068901a58dd8d9fb5cf418f606a065ac01d509410d8754805e8d989d99ccd789d063a801d0c841431066bdce57ac3721920100dc8620419230ee0fed868058b97c52e98dde061a3ed484241edb52190402d484c172e7ab543cb2b05409d944e5c67363d005e81a29068a019f7067f019f8567068907b00329d441061e9cf018e0974a52b0419a57646f7984a52b0436108601d8ec54a07b1484241243729d201d8eca7a06e9d0ca41ecafb5b05d98371d0e01d9fec7a05d971d3acac177d0019f67336fa72e743c52b07b1fed6c1d8ec74a0400679c19f77a31746e76601260019e5067a459c19f62d7e1ebd109bfc0533067bc19ed067d419e40678c19bc067c019e8166066a419e5766065cd7daa5084241009432505cd97d5eb0839dfd7e57e82f1cb57b97d959c900a532505c9df99bcc19293e719ddd486c82c1060ac489dc49be0e9d0a81a73cb2b05c9dbcadd08424112206285af9fa18d96a018e26395ee6376210019bd067b419e552b13e0668419bf066f019e00cb75280475ef560ba5210905cb82d1cf019696f36ec5ae963a52b0418be00986360568c3957c08b21b2d4a810f95a95730b3b762109040066d019ad6ad4ea6ae01bc019b40678419ae066cc19bd067944d819b5065e419e0066e1cd819636ed5e76fb5af77e6e6065ac4d03c5ee83c97b02801e0186b0f35a83c7060e953adca810818fb062e17f1c895f989c3cc2941b0eb5694857f0ad0ab0af061dc2d1ef82a40066fd3f1bb819b1066b019b6134066c819be5210678c19b3065ddb91cd019616eb5e577c07e0760f15a634563db72a043fb58e016f75ab060d90a4fc4bb418670659d5e56b9ba827b007f6a3061e57c9394ea95f050019a90669c19ae4f9131065d019b00678019b36a967000edb73057cf5badd281113895e64f6dca813a60ec0d9864805ab88848940060f44b019a9066d818c359086015fd1285f2438762a042a42ab73adda81061acad404f04f5066dc19a60669c19ad066cc19b2066a8196b1285b9728064d5afcffdae1dc01c81a83955e8f9cb8c183d1260e37ac0e45be0a4064f55bc19003720c810fed8380520af079eb7fe5b042959e018677aed86e54b04037219812af1201420eb56d075061a90f81c17980066b419a1066c448819a476afc98759043a953f24e8137866d5e05e36a11f80019ae4e7065d4197c0669019a1066a43fc197e066a819620a807f06185ea19cc193456698cb72a0418e40628579559d7c14d17d418f75403add14166afeb7419052bd53fb4e8108741080434c8420123fd3ec82a07fad0424182cb41a040065d13881973065a8197a064e019a40f5065fc197706681dac196b5a673d0f30b07790b15ab071443720c2016f406485aacfada91e582c5598eccabe5b2dca817ff060a02a0192836063d6b5070340210c08120fd54f0fc0318c42010b937806f0fec93807b29d464106e56c628751a058e1d468106d0dc862804182e7757418e506d63e001976) (cond (Nat.blt j 11) 0x17bf7e07bb39ca0182c134068844cc19b0181aa95f00726b909ac819ec36d6e76600770a0001aed06af81ae5065e41af306bc89a01aea7bb065ec6f432dd8e0112b2370609819bc0ab06898197d73e5f0b74e52b058dd486817a1001ae3062e98b01aa706bbc1af306ae81ae163106b989901ae906b881af106ae41aee0c19bd061904a1bd9c8c182712e066adf9c912f067f018e50639818e7722060b1ed9ee81a717f4063b45f439019a67350a71e40661ed2e76e27ae068a819b506099cade8003b2a141737001ae106bb41aec06a941ae006bc41ae726206adc1ae406b8c49872320608419b7061881a6f7f94af6f3062a9fc9fe8187d068a019b3009843405f814c5ca1bdc182b1f710192a6b383cb52a05bb019e37316a91b2068e5ea99c59dd9c3b2194241001ae906a841ae006ba08f84888b9ff419b3066d5aa019e11bc6a7068dc18e7066812c06fbadd88641008f01a7f06ae81aeb06b841abb06b981ab906ac81abe06b9c18c183c069a52a5bb418a47ec7419b36a65704e321fd0021d4901066f9a981928060a03e618e016a3060907e029c7c12c888e4f2d4a810a77eb6a51fca72cb1b04197aedcb1090418e0064a41a30543b10b04006acc1ae2069e01aba06ac818ab06aad7f41ae0065981ab406b901ab762206afc8d5c595a59fc19ac7e5674060d43e5b9dbd1fe01a627ec6e56e6061f5eadeb419ae6687a77ac29dd002dd44c1a52b51b05aa5e983e59f8fb9a807942a51b04406594c997ac24aa1f07b37a332a062c1bd4006acc1aaf069d01ae05f95fe23106ab1a9d9f19f99ec19a8060c41a3e47e6e2061e59d8e8d9cddf5ca0026109816793762bb4189c006ab41ab106af88bc1aae06ad0182f068f11f1efcbdd98048cbe1909d46c11ec1ae4a6219e86b05b405f806ae81a705f506a8c1aaa5fa06af08b41aac06ac81aaf06aac1ab77a506699a8d9e19e9456176b066b43c5afc02e944c17a26767bc66b00eb87504182b068e1f891e1af01873004210204aed9b661314ac12b85af1418b20fd525065ac79c6a52859d45a069dd8ad42c1762b51b053f51e6a1b14ac14f63e53ec001a6806ad17b41aaf06a801aa467b66f06996192946c1864b52b053f8dc97e87baa12d4ac147a4a6374067aea0ad46c1001aab06a881aad069fc1a7d061d81a765e806abd7b41a7e22006aa9ec18fc18200e46b26bf7e30eb068b5eddac42e8196707f06a776065e5dc9ddddb99d9acd9c9af9e8c399fa0eec27b3063061f99a4281b8c193a069801870061cd2001a75069f01aaa06aa41aa45ea069f81aae1ff5ec069e81a7d06a8438dac5ac9ffc1a2c7b67af6710e50e60ea00b872706086d42c16e676b7740615b20b76bc7e0066f054f90d3d8ef0da8cb62a059b018c006a801a71069e07ed7a01a7d06a944d018a40bf6ad6ae7c19ba0076523059d574b315389cd80069e17841aa81f9069dc1a3c06a8c1a74069edfe41a267b00bf0e06af6aa3b466f0e476706581ea41a395a00064210059a063ce5efeda72090769f94ac12fa3c01d080c173157e83a521a04f54006a896ec1a6e069c41a70069a47cd9a58c06cc36a0c601a86b52b045f0192b0619158802dc80c17ff0dda5acd0c5d42c1060fc0069e1bf8a6ff318420a051c6a132cac1001a2e069981a6d1eb6a1a83b52b04c5e12c3720c6012ed864a52b0403218d015706be316420a05d0ad42c1001a66069b81a62061b43f590ed4ac147ca8cb64a050c5942c11a10983108060e9c8681001a63068d01a3b1be063bc1a605ab069a028802dd9441065f0369c860176fa7cb62a041839621b50b05ac421d886010618a9dad4ac1063e85ec0069901a36068e41a35069981a61068f1d9d7d81c59a1ffddbc197d064a19f90ed300c98600457f1 0x41aac1a4ec86529061b2d4e816ae6ab001ba306ea9bb81ba232106dd81bac06eac1bb006eb81b7e06ddc1b7f0710a6607b0192106cb819c1a1ec819696a607406ac01ab126345075432090468002615181068fd5061a418e17f8eca732904c003210004df41ab55b6ec8432904372106011aa61c8241987cb2b04196b06f064a12e1b84a731a05cc6c82c1001b7806e941b7406e841ba006dfcbd819818f606c8c18ad7a706b941b360640659bb214ca417b87ccf41accc3b29c824101b801b7506e881b6806dd01b7d06cd81b712f306df81aa324183d7ec063cc1b20062d419801d50c41068c81885c9ced9dc3729d60106a806f018a853e7a2101ae006cc5f064d01aa806aa7b29c86410699dce96bcded2ac193d7b32e75eb53f06d87b2148641001b7d06dec1b7906db01b78a98721904193f06a90193a064c2a190ca410018a506db41b6906dd01b6c06dbc1b7606dd41b7a2eb06da9b069ece3c5ac1a7a781c001d4c8411b5063a81af706285dec18af763064c81f019f5feb7329041aa038b7c192c677a964329041b2894cb73a059ec987290403725081069d83fb252010fed9480436594e01fec87290767b21a81001b6106cf41b6006d8cafc1b3e06da41b6a06db8f069bc037219010dc654805972dce8176d062f01ae90dca95806a550ca410dc954806572dce81064807e8c0985318043654c6010699e172dce8100d985405dd4372152017ab06a8bb661ca4100186b06d801b2e06ccd9e81b2f2b106ce81b3c06cc8192717c062c41abe761762061d9ca9cf0196d0699419b52a06d8d50069a4b47906bbc02a190810dc964804d8860cb7538041a3d068fc1a60065ac1a6509653180652994e8106ba58e99bd4c5c82c1066d802aa06cdc1b2906ca0186406ce41b2767306cd01b33064801b2b06cb046bb5e406ba019333dcec186f723066b85d4906988bdc183a770236eda75290418a906ad9ce419e5066c019ff66c63837ae18ca41570631636634001b25061841b3606c901b3106cc8a9dce0186c720066ac1a3b301ae7141aeb068d82066b8006ca01afc66f06cb4a98186006cd41afb063f01b3106cc01b2306c91cdc186b6ff275068e81ae610c7f906ba81a352d5e819aa171141a3e062fc1a750698f23729e811419fe062941ab2063b5fbd9a018671c19fa06381dd97bbb720ca41060e90e87d41a7c066f0006c881b2506cb41b21060f41b3206c80a8c1b2e734061a1bf019a716e081a3b068dc1a727690628c1ab0060e818332735a3068c8ba81a3a063cc006c841b242a206be01b2f06c80183c06cc41aff06b9418f866b06cb01b2d7330619dbec1a36069c41a3f76822e271066985b4700b75210419fa062841aae060e13b81831067e1badbb13eda72190598d4fc03ae154143a067d01ab9081abd06afd5e81af006bb48c95fd3b8006bfc1abbeb86529041aeb5b1001afb060d81b2b27c06be81afd063c81b2906c981b2706be41abf06bf859c187c06aa418334e972d06185bd418e4060b0580c727762064e01a30068818dc19a026b188a01a6226c00fe75505fb86edeb819e1660183210c20176a729067f436e46e552136633b69d46411ac1ea4eb06488066106c8c1b2206be41af506bd89e0193472300ca8630418e542d068f5fa86dc03210d016280679c4e9ec841e41e71bda6c742a04029909013c19b5001af506bf49cc1af8063a5a9018fc066d47cc7a87f1a8d8d9d92e1394ac1001af006bbc1aee0639c1ae763906c801afc06ad01ae606bd98f98e81af306bec9c44d5c8c4f01871069f818284be06085641fa419ea7e36e77246e37e425aedaf2a4ed4ac1feb721905af1ee4ab41831eba765906e9f952c11a71eb0c193c6b60818f61a6066bd4f47b52fd1009b01a9d8dab8006be01ae6067b8dbfaea1d641661001af4062fd8c58d81abf06b981af826906b9c1ae806ab01af306bac1af606b91fe41869069d8182012d2019e26bb6fb6fc12f1306ff6fa4246bf)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x45d5b903a82bc327e066e8a80998361d0e0127127e001c6c071c01c757b6071dc1c6b07191eec1c78071b41c7d0bd2b917316e06d9db883a01b75061fc1a36065f819cdba753290459419a10e606dd419fca75b20b046067e01a3c068bc9f09814c6c82c1318750a0418e298cb53a04e9c3660c601001c657af071c01c69070f41c64071c9ed01c7607198180616c065ec2ee9d6c86c1ba7520904197513d0b41352b016506cf819e50fc06c06db01876068b41c35067cd0e1d4681066d419ff06ef41963a73b21b04182c3a12f7062ec1a360629403e27aa071bc1c3d071801c64071c41c61071b41c3f070e01c69065c82c4182116706da5007e06dc4ab45881b3b067881bef065e41a2d068b927b9068bcdb4f39af41a315310658ce818e88067c561199819f61f7a8c754a046b018b21ab7e4752cb1b040071b01c3e070f01c3507088196f0ae7fe1643ff06e99d4ac42c1b7521090469c182706e994bea0b2c6c1001c39070f4eede8c1c68070e81c66071a81c38070c4196b0aa7fa16006d88907706da8a984ec1b34061b01a2300b5203047ac1c2a0679c1a2d067b8bb98f9d46c82c1438720a050e1442810bfa85b21b042a8006b981c3f071901ae806fd42a83a403b4070d81c32070bc1c3d0718ddf01c61070cc1c3e070c41c2a0659028dfcc4e41b3b0087542041bc19fe7aaba853290419ff066ca629d528106ef81968067f41b6066a06886ea10ca4106ce190e14ac10da841806a172cac1066f0285d4ec82c1753b21b050614c281648531a05cbc0070981c31070a9dd41c20070d41c2d070a41c270708c1c37070cc1c2506ff81c2c3a8070c819380777e727900eba750419a712c0be381bb40ed0ee064f81838067bc1aa500754350402dd95412e77889df75a06adcdf14e41841b740ac0b90ad06cf019b41b67add681d9eb76a04365506010d9654804d06cc83cc2e819e40f70ab0e3001c29070b41c2106fe01c2b070a81bfe070881bf606ff41c2f76806ffc1c24060c419e806dbc2a019af987b20b041cc3bc1b89c18221008543107b610ca4100dc8460419b3064b1eec0372e1c1065ec4802caa61cca410b8061c80372500196db85a0425950201096541805521cc681141fdc8d520c428194da83a06a0ec86c100dc42cc2ad4c61c2c16fe001bec06f94dbc4e4032dc50100b710304006fa81bf606fb41beb06fddce41be906f881a6a3019b9342854ccc9978c186496d854a0419bb66606c881a74134a72b10b044d0006fac1bea06f841bf606fd0da41bf806f9c1be806fcc1bac608ea1b6dd6811ead8eb75a042dc1af77b07f8066bcaa418f77a600a8723041b350da854804bfc0361510133b322523066c4183c52a3ef96d843a05fc80069cc1bef36206f8c1be006fb01bed069d510b20e7066cc372a1601066baa150ca410ae1419aa066ac1a3e06bc323add681caeb75a0418373b0feca729050f80063d81be372406fac1be172906ef81be606f9c1bba06ec8b0e163059fb419212f11ea06c06494192600a7521047ac02e9d541ba7543906e9d48641ba7652905bc019230658dfd99ac19653a9dcb210907297acac1975cb2b0419640d9754804192a001bb406f84cc81ba706ef01bbd0698dbfc1bb00b7064c81b3f481a3906ab4187c06a9c18f40c1a6509bac197c063ec006e981bb333106ee81be06f906eec1ba706eb81baf06ef01bbe0a11fc0b60b106aa9106ab01aa6081b2a77a06ae01aa706ae49064c41b3e068e0187b063cc1ab2068bc18e8065f5fa419a4065f18b0197e06e8819a306ba41a6b001bb206ed41bb133006eb41ba61c2d5006ac42807ec19b91b05f8eb76529061972cac12aeedcb2190590dc86c100b721304006ec5bc81bb306dfc1bac06ee4ca9bdc1bb406ea02064a81b370af281a31061d018ec06a817f847ba064d9ae06e9ae46e01974001bb006ec9bc41b7e06ee0ca41b7f06e981bb46f606ecc1ba706ea81bab1f40ae0a906a89ee81971241aa4069f81964064a41b36068c01873063ac1ab0069fc21d4c601069901a260785fcb9874290418be06ddfad4c4241064c96fe132d4e811b50fec848046c8196e065c01974 0x1001e615bc0178ea72dd281017841ae3017801d210019a865cb83a0405bd579016f0bd805bb5b5016e96dc05b9a3cb72a040079856dd6b4007981ea80078fd0e9d4a81001e3d060e40078f01d78001e2c43cba1a040078e81e20001e2306be00078b01b3d001e2a068f40078a41b3a0019707e700197100ba987040078d403ea5d41001e3300ea975040078c4036a5cc1001e2f00ca973040078b01d2c001e2d00d9871040077ec1ba2001df9066900077d018b6001df8069c40064f9ac40077d8fe40077d01be3001df70fe9868040077d43b261a01001df306ee40077c81cfb001df10ea9868040077bc1b6d001dee074f80077b41b7e015a8196f001936063b8007797b725d641001df4069980077cc02a5d4c1001de00739c0064b41b78001dee00a8753040077b819ff001ded0098753040076c81db9073ec007780dfc0076e418b2001db700dca46040076d403729081001daf6f6001db32720018fc562001db06f1001dbfeda9749040063e802e1d1c1001dbc0098745040076e81b2c001da90fed648040063c41d66001da93fb001da8073e400769d0f80070d41c37001d790768019360018ec0609c0063a81cbe014801caf001da3263001da267d001da1072c00076801ca6001d7a7a7001d78661001d776af001d7a071dc04f726a001d7406ac80062fc32e50e01013cc1a6c001d7d062fc6e80075f088004f000cb724040075afb725ca41001d7aeda97290400759c1c7e0018b4feb8729040075d88d80075d418aeeb98729040075cc0261c8c1001d640a98628040074d81b36fdcb529040074d01d3b070dc0074ebb7214a41012ecdfc0075a418a2071840075a018a11b3001d3a063a40074f8cd00074f5ea800758f6a5cca41001d62061eee61cca41001d60138001d39065b40074e01877b985329040074dbb5d4ca41001d34070840074cc18770be001d321e0001d31074a6e194ca41001d30eda4329040074b8186cb984329040074b00210c8c1001d2a7e9001d2906efc0074a001d0c8c1001d26da6432904007492e590ca41001d227b2001d220748419ea001d2107483b550ca41001cff073f8bb40073f81cfd06fa00073f41cfc064c40073f01cfb06aa00073ec1cfa06de00073e81cf9072cc0073e41cf806db000738c1cea067940073b94d00073bc29950601001ceb7f2001cbe06afbf72c8641001cbc0738c4e80072f7b6dc8641001ca606bf4007294318c8601001ca306de40073a4010c85c1001cb3072e819b3001ceb06092e61d4241001cbe0a65408040072b81aaefdcb209040072b01cb306994007391ff6e61c8241001cabedb52090407f9b985209040072941cac1f9001cb9067f40072e2150c4241001cb64ab001cb106dc80072c019fb001caf0709c0071a81c28001c6906df40071a1ca007f1072990901caf072c41ca3072941ca2072b81ca1071e81cb32ef1a91a406df419b40f30618d57204f65e31742a406ed01b222f8067b8cf402e9c9c1062d01a6b11af17a610e882c100ba203041a30129066d41a8c22b001ca5072b41c7e072881caf071fdf981cab072841c7d071d83bd12f43be13e00db94204ba86905fc1b78066bc183e6fb4f13bf067a4ed45bc9fcce01aa8159fc1c6f0f2068b8d943b20b0590dd46c1062c8f808f85d60e9d468101f901ca8071f41caa071e8fec1ca6071f1fa01c78071c41ca5070f81c7916b309ec1bab06be43a8bbcee59cc19ab060e9bdc02a194c10f98648049981c3706a88b905f85e6e194824151b0075203054a5afc369d52011e0220da6eb5b059666060fd99d2a19ae98b2c6c1001c757bc3f3071c01c69071d058c427306e8c1c31069f01a220e76e196c86c1436510a040071ddee01c6e071fdef41c7a071c81c6f) (cond (Nat.blt j 15) 0x41b81d41802b83984841f200e4439721a043ac32301681672e11bf0b51394e10f00f317a73123a0da4308046001e6207ab81e3407b94680186746a0a801c0710aa0e21ea7650e8176c00a9430048d42070b4a26b0019c1b01b995829c2f43dc8a02fc3e81ef922922a1621612bb2ba12e1311b91c18640af1334bb078cffadc42410e916e73c068bc23233210758819280ea77e0729c3b4006a7c4f41869078d08bc193e16122a001901ac1a567930a40bc0f707bd88982e83d00365510100da947049fc918422513a13d13c2b62b51291b400a854404183e0a900d9844044b12d01e2c0e30e4736074f102fb2fd061901e2f22a064e44f0894061644191f0f107d88ad01e3607a881e28079f05d0abc1f3b074d41f3c071a002a10d8107d9caf85c81e81eb800b8c6d802d48001752b50b040703b47f002ea15c12aa00b21050402c841c106d9001d485c10842ac1af4e501c2a50fe060ac1f3e00a954604031369834bc003b6a5410720e507b907d03901f2f07cec5981e75ed95219047d04a44b019fc2a52a4060d468cce81e47ec3f41e2a07bac1dfd064a8192c0071f700717c0071ed0090fa00816800816900a1a10091a10081e50071f20062270051780041780061670061670060640051620051390050ee00413d003134002134004c44c05b169d1850f07fd0b0eadb2ed1b81b653c066e03b03e019c9bc6acae419ac00a8433042a08d868c3710c2011210e886c112900ba211049cc1c01c6c073e8b8d0e403a62e81b15c69039c5ad0f08bc89c4ac642f071ac9c83072a01a650b894da73a0402e61af0e543a071a4a802ec7f08b0eb96810d47e01844a4e914066c41806906c4ac819a584a763a050914d18c5d42c12e926b3b2015f50dd0c87d4498e8512e3066b9d1a11ae2af066881fd0894c83b89946ac8ac99c8a8af6129d4e81eda7329052e802dd4d412b9109e89a8c90c950594c28106531080419673b73b600484decaf4698c1793e81f52353fc52c068863cb2b041901a39263068dc0069c81ba6001a7106edc06a8071840069bc1cb9001a6e073a8007c8b727adec1001f310729c007cbc1ae1001f3063f001f2f6a007ab4007bd41cf506fc40073d371fed6c1001ef9075f400698c1e71001f28a97cb5b04007c96a1f2d6c1001ef7768001efa62b001a3c06e98007bc01a74001f20a97d54b04007bfc1a3806adc007b941eecdcbe52b04007beea5f2cac1001ef8a87cb2b04007be0dc4007ba4cec007bc690f2cac1001eef943cb2b04007bb5d0f2cac1001eec07bad39c0068a01e31001a27064b80068981cf9001ee7079d4007b98192a001eea0688c1ab1001a2206ee800688660ed4ac1001ee106da0007b801cb4001ee007afd2b4007af9fe8007af81ebd064f8007aec1eb3066d8007aec1e71001ebb07ae81dff001eb92a1001eb8075c0007add90dd0ac1001eb5643732b04007ae019f106da00067c260ad46c1001eb5067ba61ec86c10019ec985b21b040067aa60ec86c10019ed23e001eaa070b4007aa550e1c6c1001ea7076cc0067a08c0007a94f94007a916fc007a8c1e68001c6d070f8007a901e75a9fed7a04007a881da0001ea1079c6a7729e81001ea0079bc1bbb001e6d073fc0079ba9ffb56810019b6a7cb85a0405eba9cb75a0405e95e0017a14a805e7075e405e6075dc0079997941d75 (cond (Nat.blt j 16) 0x10087540041fb43360085312041def1ae36532613f16c273081f6b1b54390ac37c0048048449c7008431204cf8ad41ded36313f26613d00b743504d8ccb8021cc48100a984404282607e841e2107b4e817a3a700237f003fc3b03cc3e8d3b83b23af1e52bd2c42ff3aa16316586db54a05722a26507a901fa0d8eb54a041cbe065665003a83dc3c83a4a1e23ad07ea4ea4eb05a8ebcae9d90c42413b4329105077e0680dd80218c841a8cb53a04f6a0003943cc418eacad8ec4b8c7d579cde81d2c22437907de81805f01def003c839053aa2b53a73b02a617e07de45ed7a02378077a1f077b800e310e98590ea4ad0ebc1d2a5ef3ea07be84f19f400cea0acc6ece941eee752b20b041e4de8008bdc19400f00e20e00e40e70f40bf40784ce84f8a9478c99c6881ff024d8cbc869c5d41b6518ea8ea41bfa07cc81eb427226a2b52762b627b1f736b0e90ad46c1074a07b81ca4062dc8d818b82701a7063b000e20ec0f20eb27026823223426623d2b33a707fb81bf0060f81e78a64b52b045cc8d41f6e07dc48d10e1c428107dd09b50f41d418e9002ec3843983bc388bb45c0aa0db85f49c09bd9d01ef10c1f2d07b809b49a09953b48bc1936231230a63b52b041ee407b8c1cf76f61f01ea07e9800ba0eb0be0bd12a33236936707bacd1361201e90ff22e22d002e83b02e03a82fc3942ec2dc2f45e86e4cc84d89f403a9d4c12b523e12d12f0975218041f281f43663a007da81ee8601ca9405951076ffa9ff96c1076e0032a11410fea868044f2a3b152810fa2800b80b10be0b026023c54ba8b981f231731ec0a75218047b8025d4881008754404cf8cf0de01f6207b8003190d0107280f13c3881c1db6076c0900e75220403a548810f300fe9550403fb154122498ec54a0400b536e36d076c448c8983c8681ba000b42ff072c44882076bcdb41db02250f117f6e7002902e42981da83b432232116036c0f707bbc03ad4981521b10b041eb90f0d74eb2b04d8c7d81ca9743cb1b041d78001fc2842c82943c58e4be41da90fd1af0e700ce44818b41caa00cb524043bc00a307c0ab0aa2b71ccdcc9c9f55f459c5b91893b15e041712af26d076802a1082012ec087ec7e49f839c394aa000a10a80af16516d07ce859c5bc9ad90e1c6c116b6ac501da42ad07cb8e981dab843b21b04ec0a948d8ec89f41f2a1eda6dc84a0400ab0760a907d0a50a42be2b20fc0fa13713513626607cd9326c1eb26d1ec209009743005712164384d1f54a1a6dc94a04bc802dd51c1300326114122f07c93663ad6c1743b10b041f2533207c9ce90ce81f29061f8a001f81dc9805e05e4bc4bc05907bc98c1db80e50bb3201694f1079a469c1e6c339170338063ac1f3c1a6001f01b81d41cc1f41e01d81c0b2252280f81e32640f412e07dfc4bc1f2e2f107184a85e0ba16b1ee1c9183065c41878079e41d6e07a875d7acac1062fc007b06e0a107a0b81ec2ef066ece80197f96d754a04cd41fa21e31620bb32d061e4df0598c754a041f2307bfc007006e0780690770ef12a07ca42d47a66172cac1070ec9ec51bd1be23e12807de41f3007dc81d7307be81bf907bf4781de01eff0b837b37c32a33207c841876982cb1b040074070e49e44e1d4ac86c1075c01efc07be800640790780ea0b214980900ba947044d690ec86c123d081c35489cc00741e8241f6c07de00073 0x10020c4481f6e004209b00101ad95b70050712230062ef006502a14c6010053bb0053878401132730033ab00307d5000c5d4282700316627600322600320ed800cdc000c5dc6c00085d8d98008ad4010ad4014f80014cf4015526600413b26300332b002333005b5213816b06d6541663bb18ab8ab4cf4be0698b8cd94e37e07e8cbacf3aa3b652300531030499c997add442410a8431804286d3a42741ed07cb04b8da09e05fe532d4e8156100584e1351680681622e23b307fcced80329914126307db841ceb46c483a4085f8ac80133066166484e8d065244c4c18eb06c073a317f2a62f714fb03aa60f2cac11ba3be06a1be121079078d0eb81e281a5004f0a06416487d754a0419a0078a8a8ce805f0012f16206216038700ed75504dc0e9c6ac25d0c6011e633e1a24330975318050c000cfd400cbf000dc078e8009b07ee4012612513a13312c00864330479c7a0790dc4ceccf0cc46a82a61060107decca0ef89e0de033a6391a1007f8cd951ad1a829904201004884844d84a04c0212f0c784cb8c90a848d4c989d89dc69cef079ccfc8a88ac1fe13b83a747d47e4fb00212e078c000fe12612b0ff13412e12d5082f922b22a1c6fceeccb0ca8c98694c90c894c8ee8ea8ad89fc1cb05612f11ee22827737607efcca41fe637f64d983a0693660e813252e406d9f5bae1681562831b20b043594c60122c004b849ce08ba8de8dec907eb01e2c208a89bc9b8bf859cc986e81b3a2e907ee48885bc9e47cc1ef407bcc8cc6b9f888980126344b483652bc077d0daccd8a2c283037b141fb833a1840c1fab078ac8a49b89b4598a8fadcc424123522c07c8c1eee078a08e858949000f70f60fd1b91b632d17c07db8e850f002848c4903d43f053622b9378)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8e

namespace CC8f

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,false)],[(1657,true)],[(1673,true)],[(837,false)],[(2748,true)],[(1946,false)],[(3567,true)],[(291,true)],[(1383,false)],[(564,false)],[(2765,false)],[(308,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8f

namespace CC8f

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x432a19201ba9872906a62dd6c10ca9408043f2a520109852180652d4c281cafdb8a07b6e14a41538720a0652e14e810098a192dcec122d0fdb86807b6e1ca41008d898c8f81dd14c7888a8023e23122e0f454d753a043f5d4e01cad754a041a803f6dd010ca4318043f6e920100db7530692dd4e81007d48cc8d48e08b08e48948d089c1dc1e43fb71e0100ed75507b5d50e410f31770610b40fdba680402ea5c41241a3b6e5ca41edb9759045bc2e6192011b0cb9d54b04032e5d411f616d1f82a9add5281dcb752904022c1ff22b1fb1f8227061619687bc7d080ca98680772a5d641ca9db7b072a7552c10a94318050439752a045007d08948807c4812aba9875904b176dd0ca41edb752906a62dd2c11ab165008807cc7b07ec03f6e9010fdba98041a0036dd18106d06b643f6a520113bba94329040a9b754a0652dd4e810ca94380401f51f41e61e91f61f11e224c12912a13e1332803f6e5010fd98680661f552c11b6dc74329044edba75906629d52810ac134007b47b87886fc7bc6ec7abb6ea5e4112212bedb9879043f6e5201edba879045b43a8032e9d0112f06600cb7460570c986480419c32d0c601a8643290419c1a1c16b06ac9fdb4a041a049019650ee8ac1006fc000003c11b517e1e11bc1ae1bd1b21e20fedc98043fb71a010fed748041983fb5da0100edb750419868c036dd08106700d8760040361d88100db76204036e1dc1c98db7b043e61860106317a00d98620402e1d8010fc9868076190ca41a98db7b04036e600186b431a0727fb5e810c64318044c83fb6a601edb432904325d52014a61f6d2c1a975329071b69d28116aba7432905d0e94ac1743ba2b043f6e9e01edba52907b6e882410cba5380661ee96c1531a20b0421d4c601005ac5a05f05e84e05bc5b05dc5e03d03cc2ac5802844f82883faea6010b807807713e07907a303fb5d60100eda750663fb5e81ba8ed7b075d50ca410feda88043e6192010f686a754a06a1b552c1ba7ed5b042c8013f16317012c13c16816c16016b16a0e807f1340750760ad06c06d13306e06f0770f37c39c4c82881844e01802d03e8a242e43d438c38439401d50d410b72849a10e9cac10cb8548076e9c8241db85329054c5c82c1098531804013413713b16812416313816213a0bf0e007712c06d06e0a506406512b0660675c4c180ac0f2dba7529041b9812e142bc032ea10184a753a05ced75329059004fc4bc4b858c4c84f84cc000023c10fe1341350ba0ac0711260670680b91240743d0db96329041f81a04a1e12412944261086010e30fb476ea19641eba84290402a1908100a85400432e992010cba54807ae98ca415000c8408111c44fdb86529076e18ca410a60a5004a04d44904944c04843c449c1903e5a6c2b03dc19ea590ca410cb9648042ac1c1a0fadb9875904f0f50fab98d74b041d42ed90610ec0fedb88076e948241652870b0439e50e94ac1b86d75b06e5b5d6c10690cb86480425948601074cbfed8a079d484241074003d43e44983883d83c84841f950ea2cc063b98da7b076e61d2410e7da743290432e9d201241e43912062096310804c943a72b058e1c8681dba72190400f80ec0ed0f00fd0b90e90753038772a61e4100cba96058db98729043841936e61c2410700bb247c9d864a0418d70cb94180652a18e8194a631a058c61c2c100394399f061063062003c42b83b83c83882f83b43903941a41a82e01a032ea52010cba9580432ea5a010cba98804032ea50100fba9207ea50ca41a9fed5a07ea61ca4100fa98506a7fb6281fa9875906a63f9ec10cb9868042e50c6010c9431804250c4201ed543290418ee63552c100c9844042610c60198cba7a0419bea10ca41fba75290432ea1201282590c6010064323041fae7619281ed865290761b9d6c1ed86329041982618c601316520a0400a896a854a065a9d5281ba8d75b07b5d50a41002a81f82ac1ec29c1dc29819c3fb6ea010650fedb98043fb6da0106adba9729076ea5d241dba97590402ea5cc106900a9862040261c8c10974318040261d4c10670cba8680550e1cac10660b6431804190c42010a9854806ea35d2c10a84318040210c8c1438752a0610e5cac1b6d984a0490cb9848072ffb6681cb9fe7b07b6614a41d98e75b07b660ca41fe75209046200db98329076e614a41b98d75b042a60c601ed7520904c61482810160640666400001fc1064060443f2e9a010fcba88043f2ea601dba8729076ea1d241dba98790421d0c6010fa9868042a619201a9fed7a0590e1cac1ed74329042990c601ba6d74b04000000cf050004321704000000bf04000017c100dcba40401000000fc109865480401c8000009f05d950ca41004140150c9410000002bc1000004f040150c8c10000001bc1000001f0402a61c41 0x1eba852904ab426148201c98d75b0403a93e03b93ed3bd3e82732fd0cba938041948b09c523363b340894cc0cc42334789fc5c803a73be3eb3bd3bb3b73ba3e53e62243303ccbd03755c329d520127727312500eba8507aea1964100edb8704aacab4abc02a58c4124c94b9e52994e812f094a753a07729c8641eba652904b909fd0e594a810c963180725b5d6c100de8ef8ee4ec4ea8026191013211f6dc9875904d989a4994b944e0ba8dd403773b93a73b63b71fc1fb2600a478c908bccb8b00ba87506ea3adec1eba874907aea1d64100ba75307ae9d4a4137833f06233d063ba8e54b076dff96c1fe543290403b13a036d3a13a43ac37d1f21f123607a50be8c908944b082cad8adcbb8ccc4fdba75907276ea28140c3ce00e84de8df8eb8ea8ea4ab4794bcc4c4b34e987ba4b04e3702293c8b89d08bfa950ca41230db7ea5b048b9922b22800ea4e90de8ea8d98df488c99ee9d4ca412202ee1fc1f700ddcdece98e8cdd0de0ea0e9ce88d907a47a08b41c4b00a986404ab0ab4b902fc4de61e94ac1987ba2b047cc326186011bd22aeba872904c961a90c6811bdeba4329047d4c9b1b6e9281fdba529043ac7fc8808843e888888c7e08f07d87c8036e37e36d37d3712b008bf44b828c5d0036d37037d36937937837700a986004bf8ab8bfcf1720b60aa00ca96406ea61d241177eba9879042bccf1900feba404cfc3faa5a013601eb2fc064a98eb7b041cc3298c601eb74329071b6dd2811732b72fd1c4929add4e811650e1070c6db84a07ae10ca41843b72b042e82cc18889818c89c033e36a36d36133d36833a36936e2f12f027324594598cccbd0bb86c8cd4cd8adccdc788bcc1d05a05a7f6dd4a411c3a2a2dd528196b754a048a0c90bcc3fae5a011732f3849753a05028f2f917d2fb3230b9831804033736736633633336336213f1abdca974904b98cb81b05801ad50e5cac126a2eb2e70b4241b18cafeb9a06ea39d6c1eb94329043fae9a01c6db94a069ae55281db9e75b04033733533932c3293381ef0ac1a12b2066ca8d74b04190b9019cb9c7cf1b66128107f2ec06500edb97043fae520100bd0ca0cd8ca87dcc90ccccd0cacce0cdcc9ccc85e06f42b02b44845d84802b82bc2c02c4c803dc2a82941a829c2981ac02ea1c411350b90a30e013a0fc0fdba58044884e0382e950ca410660ef27e2fe2ba006431206a5add2c10063210043f6a5a010a962180470f40bc0741e714accd383b104c2508d555cad9865b00c88ca4495d0e00e51e70ca854806ea14ca4100cb0beccacbfcaaf6a61ca414048403223253262f932800ca544045ba8542904aac032a1501dca87290402f83253242f12f42ff320a6b854a076e39d6c10bf0fdb8480402e6180100b98620402e611c1edb962904acafdb9a0488b72a5ca41ca9d74b043f2a1a012a00f4ca8d75b0614e5cac1943b72b042a14c601686b402e12f00ca9618043f2a5a0196b431a072bf6d28116700bb0b8cafcbc0b88ba8af0b94baedd50ca411746c1e01e42d03c83f6dd6017426190201098643804026190812b01240065402047bf7261ca4100754050432a59201653872b06a5add6c10741c60a90a4310804032a510117aa9b654a0461d90edcac12002b32e02af2ac2b22bb096531804a907901ae92d94e81edb7209076db9d6c10075201045c83f6d92010965208047e402e19081eb86529042f72bfae28106900a94ac0ac69d50ca410cba758079d50ca41dbae75b057178543a72b0402ab2af26b2a92ae27e27b2ad27f2aa07807706e1289875329043fb71601dc54329040371d44100c75460431d0c6010074323043a03fb722010e8c6d754a041a3275d52810fd754807235d52810b87548042e5d52010f50651e00640c843180419bb6dcca410cb75480402dd50810b40fdb54805a0b15830b2edba7290478c4b8027426d26926c27526827a23f17fedb5329043f6ea20107b76a1add6c107da43b52b0690edcac1edb52190772dc8241) (cond (Nat.blt j 3) 0x12771b64610feca9804325952010fec96804032591812744774680634391753adeda720907b69c8641feba72907f9d4ca41c9eba8a04af4b8b72a0ca41ca8e75b04584ba45810594c2811390c9410804c61c828194a831a0404e84ff4f8514b149cfe4e3d0451c06983f43d8db038c21713764b61e0013f8da94954994ad3ecd91912700876420432590201a9853290590dd4ac1a764329059214c281a9875290432e9da01ba7530905921d4e81013b085204f04f34fb0097646040261d0c10087540040261918146047c58f84fe94c98da7b051f4cd0cd80000002f04ce13953dd3e52d53b13a53d53d03a838c380ce4ce82190c60146136c47d2730b042842a42b42c46b0cb9768050d1a16e0b032b58036ea40136b0ad06536000db8750468c5c80326188100c9864043bc68c1cc1a5127400c9846041c002e10cc14300098747046dbfad0ca41009743204f8803add141da8eb7b07663adec107d00fed9406ea10ca410fe9868051a8400a7540046ccd8a63ae9681139012852d53953808f82d8c98eb0185007b98eba7a05033f33e011fd3852fd38d2bd2f86a854329042ccc8c032151010c6b5d2484a4077743b52b04cf019cce82dc04bd47b4af32023a13600a8757042bc2a029402e9d54100ba8550723ae968112e43d011d92a92e92992d42acbece8661e952c147c00c8744048c44332333334c8eba7a07fae94a4103b69cca41eda7529041a155dd011b92b12c8dc52b92b52951f8bc528828c1f01e4bc88b0bccbd81e89f003b6d4c107a2393f2987b54b0661ed4ec1c86d54b0725b552c14700873218043fb21a01fdb7329076dfe96c113dfdb750907e950ca41432750b071b6952814f263552c1a984329044808900210c4810087612043260c601195617520a0432dcc60120ad65a9cc68100ba73304046b467476feb5209050983b52b04bd5860c82813770c9610807fae9d64196a431a0723ae92811ff010bd0fd1cd1c51b8191a2b32b43b73fd0b8eda875907b6e1d6410c98418071b6a12810ff84b731a0610e94ac1317520a07b6948241010e82d47b4a84046946346543943c4684384644353284252aa2bd1e43ee3ed3b269340f9802e61c415003b6dcc12ab00db87104e00feb75048bc03b5d4c132100d875704c00fe75504e8f6150ca41542c039b6db952c13e2188d8f988dc8e48e88ec3d0fe43d43daa2dd4e813e700db960042a0c86010f50fed96804488fb0fb8fd8fd004354373f742a43b4274363003fb6d0127b1b518036dd5c1edb5439049f0bd403fb6d8133c23400ba98304526a37a0f73e023d0ea010910d10a10d4fc50c10847189d49d89fc8b48ac2f08c8a94fe021d502012a9c6da94a04ab88e4ab4dc8dd8992a62d52c127fad502410108d0bcfecff10ad0b10c0fb09c09c4ad43e42cc2a82a5300ba975042d8fc821d086012a91c63f53772a20fca96b54b04e80a9fb6dd0a41eb54329049ef69fad6c127f00fe0ff0f950a4fd4fed09108cfdc20a30b10c422616432e2ae06d2622b636d2732b23b30bd1651b32311c6e08cc59c6f01a47b45d05cc6d47c0c805b4b9881e12403f74223fb4243fd4283f43fa4233f60a20b00feba480402ea61411613a932b2ab1382b11752b81b71621b00c9854804025951010965308045949b4db0fa86c8422d1611b60631e716e16d1af2fa167cb8d75b046ea92e14e8100fd4fb0fec4fc898594cfcd83276d92812b613f16300ee8fe0fc0fe8fe4fb8fa8fc41dc4e4e848fc8f8a8c39c284cb8a904485b45a823e536727237007f0bc07e3a007007d07b00fc0fbcfb4fa48d81bd55972e136a2e3326ba6e75b04ced800fb4f9cfb8facedcfecfd8fd44d8e80210c420133a0c4310804194c42013bf2f943cba2a048c0a9002e9c8416ccec9809fc4ebb6dc864137ffdba7290401d480c1538721a05e06494a853a04e 0x13e43bf23b2310ac007654004ed8ded3d0ee01e13edd50c82413b43b64ef3326300762e54a11760669854329053355b0580fe2a635d6c156c0c85318042d00214c4815764b95a1c8db75a07236e96810ad1e332e52f4b61be07beda5329061294c68196a531a047c07a46f47a18610c281983b72b0550dc82c13a0018b98e98dd8d989d8a98d57dd0c41896e4d832a75d6c132f2f63630a9531805880d912b4d871b65528133fed95329072bfb6681017c58d18a98958c58a18918858c058d1b8ac90887f0f5fc4a95ba74ad93b31b6dd68137800b97230402e9c8c1543b72b04ef4bb71b6d52812af00edb55056c55c044254284293392f000edb9504bc56fea2e552812f35b55b8017fd7f189d7e0fc04e8aa4032a60413bc00ca846054f37210ca411b51a81b31aa1b2983a72b0405e35fa6256275f36225f71ee2fc47c381e4edc1cc1d14e52f96b08bd3d118b10f6cac107a0fe5a800edb23041d41e3fac84241079017fd8857d97e188d7cd7f97f56fd7bc4c43a87a87fc03261501161b85432905690032551810cba85804ef0bd3fae1ca41ba87209054f31b6e168196db85a0436a61a0100c6544046f8ea51b7b650ca4152a4e500d964006a594ca410a70c65318075bae16814ab0aa1fc0178d6bd7bd7b57cd7c57896fd7b979550075433051f51e56e8cfcd8078c6e4cf950dccac14a33603231bb4314320ae0ad07c3290f743b224263c98d74b055cccac6a859d5d8d14de94d06b2a12dcec14f442357806a2c84635395b637e06e0b300ca87504bd81b08c021ec3300ac52e22e0a907b017b56f17a57a16a56d15c0026150815724f106725081290207a07237f4611ed0f70169d6ed6f56dd7981e94e01ed3d01f14a81dc7ec8ad3ed2f81e031f30a04eb0a243cb72a053b07d804a032d0ab07b07d07c0178d6d16901905e94c54eaa5b5d2c1da8e75b050ec05b45e15e55b55b85e05b15680b9854804fe15a93a53d8bf8bc8be96ad0e15a71b6152812a40d1ed1e8c9c9d4bb49ccef4b86a6e15281016ed5f4ad7b614ca412b306e015ed6bd6f96e96c96b96fc6c0698ffc39884f153c37d0db98680422f65a52f45a32f84e3016c16e16f432618e013f500864310568ae610ca4136a2af0da98480400e05ab3f75b35b25b85a85745b65a40bf1a917f3320752324a50ba0bb0bc0ad3c321d520134fc03946cc2b95f8fc82dc2bc325906010afa98721904aaaa61c8241c87db2b054d59214c681647210a050991a3b6c84241eda8729046dd920c4281c4da83a06a0ec86c1016815e82cd6a55f95f55dd6995ed59d6ac2c91e02c13bc28002a1d4c15341e10da754804fa42a91c002e9d50117916f2224ad4ae0b236653100965400432a5520106c3e7dc64329053bc5bc188184af4fbf7260ca4156b13e238160068dc9632904d43f4eb32d0da86480474e22bf0b43108046a46f8da0fdd2c4036e9001203fb69201c4da93a07b6a61e41015b14e15a05b458cef034ac0a71b93f14bb00eda85046f8056d57a56957556c1f447f2b63a2a9b753a04e8cc1b90098312051ac1acc2bc6805775715635675725695332fa16813e3b73e11311333bb2af2b2dc987190524d0cc18cbc86e0b992d45d0ae07a00250c8c11b52ff468652871b04c8c190f1a44a4327cafed8a07b610ca414bf00d8640043fb592011509cad2a4edcac14432a4c601319520a04056653e53853a2a717446cc4d653a0713618e81d65e72b051aff9c84241dcb721904a24056652253553256153613712d3a63b03aa27edc98709043fb712012fc173531870b07729c82412a616a463c43d72b051c7b5c84241a95b72b0425484201014f54c14c94a54b54e13e54dd4bd4b026190601)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x177977013b13457a322009874505d98ac5ba17f818818d3f2a61cca411331f972c500329d5013b80ac0e30e40e54b34f06ea0965418043ace767126ec98729047b261f2cac100dc864043fb25201541720b07b72c86410dc65480425904201648731a069cec86c194ca73a059729ce816b44b662b01dc5d89d8dd94912a1240a352266a0dc8648053f2e1b9d6c10b9dcfeb8a048f0076d73f73b76a76173e1449848038c3943bd889ade5b2a12816b77354fd4f83a7feb75290773faea8101da9da56a89cdd9ddadd99ce9cddcedcf5cf84883f01ec1f03ed5842917f41e81d45ad0f9b289e4032a5881282e1abc2a8800ca942050d4ac5cb179176ad457b5bcc60746bc3a66250bd0bf6b26a96b100eb755041d89a3ad4c42414f6a86b53b061969cac16b46b5009b168dd89d8dd91cd1d81ccdcfdcc1cd9cdd7d89c9aa43d14e81cc02e9d5c142f2ab7265be45a9c3d01cc1d01b458d0d80325d90100c98710496eb0af0a156e9d482413ac0a300ca74205aa03f71d2016a823e0b54ed94c753a06131d4e8167c0b80a4ba8632906ea194a416a96aa01ce5ca1cd002a1d4414e61f296c12c2cfb7294a4100ca74404032a10012e801cc9c99c8838d4a55926329d2811806ff73072f57023972472072d7316fd72172c0e80e206106206a0606c4c438549d200c9760040326180107e0fec768042c81f17edca75904d1d9c52b89b7723a96c1dc8eb5b04e80c849ccbe9bb89d02f7b1d0ca410b200ca74604e4ed6283a9539c8dba4a0407266f66fa5666f76f37217227270755601fe2216ac0b762d6644fd6b12a5524edc8759056a19a58d82e1997ae94ca415f9987a53b07ae9482410c8731804adc06ef7206f46ff6f05606fd7216f16ed6fc06f282c9148b1212fd53a5b30b14f700edcb50401d509811fc4fea98742904321d4e011fd6e00a40a56a23aa2fa9d0ca41c8db74a057e91f0d9da902b6ea60ca41ba98529049e9acc06f76eb6e85376f46f66e76e46f30a920900b8757043dcbcd4c16a429d3b45b8329d4e0198a753a054987d41a41ac9d98e59ea6169cac167e6aeeb752090406f16e56f06e15316ee6e06e46ed6be6e26f25a40a300cba860432e1da010a05f662d4e60db75380402e1d4c10cb753804a9262dd528100dcb7705521d4e8106362e00b8723059cd6941818c51cd1e1ac18c98f01ad7ed847a5cb9406e66b86e86b76e207f079601ad662d5cd8031602ff00dca7705b75e07006601b91ad9b99b89ad5b85b81ae1ac81f41a540fdc958072550ca41440261518162700754310589d4f4ce910fdc9480403261cc10713f242f6cb521b29d68196ca74a065b29d681233061626ec8432904189a8cfdd1ac032190013fd4650fdc6480773aea281dc6e75b041b653194e8156e5f701ad1ac9a99a89aa1ac5642756996ca54a057f57f90fd9f119006b26b46a46a26ae6af6b06a36a05d7e4cb3b7261e410fdc9680401d4c94106298cba5a04032614c198ca75a04debb729ca4100dca750772badec1edc752905398cb75a07b72dca41a53b72b0463f64f72b9d6c10fdc848066329528184ca53a0579c06a066e67d67267400a872306631d528196c754a0578d7a14c999979d0b90a4067d66d67e67167967866a66e3f1391d12dc6ac3f721a0120021d50810e6278edc872907723adec1dc8ea7b05983add4ca41ea75329057810a17a96a40675665669666676671672191b0f8cea0f94f937239d6c1090990949c57e0067267366366767066e66466f6600dc9868077279d6c14abedca9790519fb72a1e415a05a1dceba9a06a550ca4100c9544056b15bbae9c8241089a0cfc594ca885ee5234a75f10199999d8ed9a46a97b81b4ba4063f66863966a63a62663d6366646656661273be4ab 0x5fc801418a1076fec98790400c187f061bdf9000c187e13e004061c08ac00ce903725da0100186606d06f061d4187624419ee402550cc122d075ec9fe5b0539c00619c1863061dc18765c1872061cd906a1e500a984705e99ff98999cc18207f90b74726275a812a6ed0b60018686b406a41f0663c1875061c41874061bc1a018615c1865061c37250ca4100ca946058dc03b724c100fec9507fa50ca4100ea946046f5aa0d999d5dc1d8c2b8884cefee90ca413b976d5bc36c4e26ef7356f000ea745056e8da018303e70a87f2a97432905b8db97a5fe96c16efdce974a05bb43710c6010a64730076a7179008060e9e9002818661bfaa61e4100a061904fda98790402c183217200b060d18dc028183076600a5003fb2d4100c4803fb294100c060a803f7294100c0609c4e802c18360609c7a402818360609879c02418260609773b2ea810070608c03b729410050608403b728c10057ec00fedc60400dfa803fb710101fedffdfe01827060a1ff0182c060ac18261e31bc7326227690e235dc10cc02a6114100b98450481b811da58c1bf999d3a46f01bc19c180dd4029480c15763e06aa6ab0875208042f1aac1a1ab19fda8407f306099fd9fe818220608c51b51be1b75fd20676b1c02a615411b90bc1badc9e54b07727f96c14730018227f67f30608dfbdfc9ff9ffc4008543305d98026151011b81b15f77661724ed36917e7e417c67c5700ef01ffdff9fbdfcdfb018207fc7f07fb7fa0b61b71b11301b05f60660f22e8376615b9416e0a20dc96380477a25354f26b37e67a41929dcc5dca5a9d4e8156d252f1d99ac46ccba9ad5adbb214ca41eb8532904372152010ac01fe1fb5fe9fa5fd1fa9fd9fd5f98180b88e07c1b11680dc9648054bdf81df86a84a5df1ab53b01a83acdbc4f87c16f5143a752a055982b82b4b982b13b0672872a76b567f754329072639d6c1eb8f75b05ab471e44a76f6c9eb84a05ccc07f27e27e67ed7ee4e71a35e95a46ab155fea16dcac100ba945050e614a815fa01ef45a3fadc82411226a501fadef5fb1ef1f81fb5fa1fa5ee5f9c51a417d5e336b7766f372a17e17b73072c0c5fd5f4fa08c43d1dc1dc8db9380fa53855f86a83dadd4c424101fa9ef9fadeedee9f99f9c5e54e42846885edbc5ca17851cc685becf9dbb04fcadd089053ab98e75b0402f17b87e56287bc7b57e87e37b97e97e41a01795bf3670677ac07f6ef7262f35361dba0b9ceedcb99943b802a1d801176621b98ea7b07727a9ec16211782d8f5daccc58fd99d9a1dc19aa5d6e8ac1668feba2090407bf7be7b27e37b67e253037a24aac1e45e8576d42f72a078077505c773eea681dc9eb7b06ea5d4a4163701ef9eb9ebdefdec81d45d85bdb95bf16d56f3ae61d641ec98759045ac5bf73fae681367017e9ee9eb9eadea9e9ded9eedea45c85ad6c4ce5977e438762a04ba1bfd8d570ae0fd72315d90ad261f2d6c10ca7648048a76b52b0402be7b27b17b07a67b57a47a57b67a87a97a216d1665ac2e46fb4d0b8cd147796310aa0f96ff49c80beae9d50e4136c07407506b2b2a75b52b04029d48c10743ff0875308058dbb72d4a4107c066065c98eb7b044dd57c80fec84807b2194a41c86eb5b07b218ca41feb531905bea532d4e816fa6ea01e91ddc49e10f2cac1a53b20b07b72c824101791e81e949f0a949fca8802ac7747a37737777a27767a077f7a4772) (cond (Nat.blt j 7) 0x11e90087310047803660c6017fb98cb53a0660f2cac1531b20b047bc01190780030659436619201007065c0e065ad7134ed9875907663a9ec1063e02f800c19680743a40020659c1d41bc00c193712300306499a0020f006b004943bc1963064dc4ec19360ec065a01ccc40036a508160183b943cb2b048c47848c253294e811b41bf002064fc18ed002064bc18a70020e606b231003064f038def0008193b6b9002064ac1922003064f83f929801019370bf5b5004064e01937628004064dc193633b0040635710040bb1f70030f1262002064cc193266901d064c82e9f064882e03e019310ff064a04a568456b91b63657b1225061e882792a1061fd0882063f5b94795b809f800649c192f701931064c0192a064a02e03d42e41935063c44a019230bc781802dd68072790d9654804036619011b46b63627ae2761871b286cb75a04ae0dfc1946d47846e03fb652011b81ba00dc942046e86f06ec05819290af063ada0f80ef0b3064bc18ff063f848818fd064ac192a0b6063ec2c580cb75280401d4c8411ac2a545e4f23363c3950f2a0a8135af1f987ca2b046b8183c060f4036615013c36614e010a21a42bc7f60d9540805521cc28100a82030437255201062aa9cec82c1531820b065729ce810d953180400a40a0063cc7062f0b0a72428818fc063ec3a418ec064803cc38818fa45394ca4037251810b743ca72a04fa8cd43b2592016332750628018e45f00d985480418a1432d9eba8a044b57bdecc00c18ea00cba760400639c18f6063dc18f40b80e20c18e8063a83ac2e838418e4063cc9b07b09b89e1fe402a5d4c1061e828818276356f25ea060fdaec6ada84495a98187c062f800e90639418e2063981e818f1063c9c66527108183a0f50f62732675e20018e10e80639018f3063c018f107c0be062c42e5b6642700ff627072109a49d5ea09801878197a12ebaa3dd6c1d9ea84a0400b2062f818e7079062b818f20b6063b82c439c18ec063b43942d0d4ef06f47007060c883f18918fc1e803655101060c48d4037258814b5d9ea75a05097b661ca4144187184ca73a05e8767a15281d9ec84a043dc03fb2141ec8f75b0767ae1281fe8532904a8d5e43e40062f018e206d062c82bc18b50a8062e01a42e418bb0638429818e606830bd85958d49857e002dd9541777632060943b4182e2302393b12b4229227166109b373adda8117316c062accc45a9dec5b58985b85c6e9cc42410018ae062f818bd062e018b10640a40a6062f02d418b7218c4039d9541dcae76b04329952012ef5f17ff343c7fa9cca41620ba65329045ab73ae9a811640018b9062ade0a307d0ac062a41ec18bb062dc18aa0ae7dbe818777418a7062d981cee0cca1f2e96811a41221ae6ea4655a6dcafe5b044a50854a0187cdcae54b05ccd9f069998dff367ae92810fe47c12196dba4a043fdffcec000629418a1062c028170770aa0790a806291c07e6517e77f5487061e1cc068dfe53060fc600ecb770403ae9c41167fec752907fa9d4a414e8060908942e48c005018ab4c18b0061b018aa07d061f01c01e418a34818a60628818a00a3061fc021d5101061c9ca85f5fcc18393e97762362253e54e64745273fd00a7525045bc3f0d7321797f7ba53109044a58f04f21b294e817fb7fc173ba765290619728ac17f284a763a07b7288241631720b04029c80c1009067078061d018a506184187f0721c1871062801941b81877061e1f943650c60167e47f52b6a16ac0619dbfc5c9fa003661101060b44dc7e4ee52e91a13ecfc45925b69d2817eb7ec0fe6311681697f1 0x10040cc13798ca53a0400c189b004201e08a8010918c61d42810040711fc00407312ea75b20b0400c19aa12e274004065dc5f0890010197717b273004065cc192c004066984a88a400c19a516562001306816422000197e48196f1270ac50196a064a0898ca73a04c080068123065f1f06684494f065bc5d16551d002dc80c1a72b50b047ebb72d4241985cb2b0479419370649c8f802c1977065a0183b45d0fe065f0d060120645bc196a0658c192106196e9c842410087214069ced4ac10b7)))

theorem ok : empty (outer blk 8 700 9 0 start).last = true := by decide +kernel

end CC8f

namespace CC8g

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,false)],[(1657,true)],[(1673,true)],[(837,false)],[(2748,true)],[(1946,false)],[(3567,true)],[(291,true)],[(1383,false)],[(564,false)],[(2765,false)],[(308,false)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8g

namespace CC8g

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x432e9da0122ca76d54b048b0023f23626600a6544048ac4bc6fc8a402361f923426326426823826223b1eb1e66f6e61ca41438721a0421c842010b71781715c3fb6da010cba63804032e99010f8b6d754a0488488819c8987d832ea5a012c21d486010ac00d532506e9f54ac163a721a065a9c868109863180432e586011b4b96d53b04258c8601008c08c88881ec6d36e9d4a411bd86a754a065a9d4e811be00a863204258c42011e0008ac7848c07f03fb6ea010fedb98076990c641643a72b043fb69a011ee6369ec100da76507b69c864100a76420590dc86c1007e07d47c48908945882a0032ea5011bb16a00987130401f21f71b31f02221f51ee12100a6540045902b03160134ed987190428c6dc01fb0701f21ff1eb1fa1b01f51ef07f1bf1e000643250432e9520107013a071db98719041bae63552c11b20098640046c0326192010cb9648046b6632e9e8100ba962043e01ec3faea601dba7659058dba652907ae994241436521a076e948641179943a52b050e1d4a81643752b041d02610c201b9d764a049066342e10860160032ea1010efcb8fd7b06ea3552c1d76fe5b0402a10c810610e3064ba4e52b041842842e80166075436210a064e9d8a81ed7621904068c098421804d006dc6cc6c06f46bc5806a43e8fed753290401d94cc117b00a86510402a594c17c02a151817c1808736e194241db86519076e194a4138f07f17d06717c43b54842410cb8438051b84d52b040000002f0468c6c05846884cc5f03b76e61d6410cb97680402e61c410a00b30a1ed8650907b6194641ed86529041fe4e994281096510804259486010710bb16f645b9085942c1fe5210906e7610e810a842180761394ac1005fc5b05d05bc6844c85c45cc5b45f419819c02ea1981133653871b044d84d42e6192010cb8648044c82c028c32ea520194a653a0432e50e01b9d864a06e75d52817f9d50c641005a45d05945905d85985885b03e45c85a01d42881cc2904e828428c1d02956dca87190429429960711305f72a61e411290a700ca964041d402a590c1442b180ef0b00f000e765504bb9d643a0430932108043ed92c016a13a1660ff0ec0ed0fb096421806d935cac10cb6438072ff9da81cbfed6a041935939cac1004e458dd07c07e4590a1c6c1652871b064e9086810f0ba4d72b043c00137404c04d45804c45884c84b84d03cc4f84981b81bc1c01c772a1c241543870b05c0fb0f50620b98548041c9c76eb61528134e3d0bad654a05c2ae1b5d6c1ba6d75b042e01801e42e4184fd86e75b0403618c81703fb58e0106d93a652a07b5948641d65e72b0438500049c48c000003c11231310e412e12f411087643804029d904100ba7440402ea1c416dc75e7c3cc03b5d4c10ee0ef493532e3f9ec100fe75505550f0cb931805593a641a07b6148641d85e72b05921c86810b3fe721090401230f40f81250f50b61201214524d459500a64320432e90e013839c32e9920106575c06a502df6e614a4100b98530432ea4e01242fee7618e810bfb86d54b0432e18e01cbfed8a072e3f96c1d86e54b07f950ca41003d43983a83dc3942ec02990d0109864380402a190c10ca643804032a1901dca87290772a1d641282e618e01dcb98790432e4c2010cb9328064e99028193a642a0592148281648752a041c0006a06106206e002e43881dee635d6c10620cb9868079d50c241cbfed9a053002c42fc2cc3843802b42d01901c82f02f43f2e8e010fcba48041f01c41cd7bad986a041c76ea1ca41079dba8659041c76ea5c64107500a9866041c82a618e0106f0740720700a96438041a03f261a0100c98640403f2e50100cb9630402e618010fcb8680450762c9303fb65a01336639d6c15f9d50ca4130007a0aaa6b854a041bf2e3b56c1ed543190400a5341e01d829828b6e90ca4106d00a643604298c8601638752a04dcb8d75b06eb5d5281543721b045754210904f0a64218065935cac100000023c107a0a32108049a3b852a0614a5c6c1001981dbb5d48241ed7521904035d4941431520b050d484281ed7210904298c4201638721a040070000007f041c018c1801b81ac1b1c0fcba88076ea1c6410fcba98076ea61e410a986480590e1c6c10fa986806a7fb5e81543871b042a615201dba8759043f2e9a01dc98519072635d6c100ed75507b550ca41ba6d54b07263552c10a64308042a610e01438510a050e1d4681ed75109040114005431504000000cf051005431304000000bf04000017c100dcba40401000000fc109865480401c8000009f05d950ca41004140150c9410000002bc1000004f040150c8c10000001bc1000001f0402a61c41 0x402ea594100ed955049d41880261d4c100a963204dc84c4cb3b658ca411ea00d9860044a8233833b13a0b90ae0bb0bd0bc00cfccc4de8ea85809906805ac5b84bc8e04c0bfca98384ce832d8c201006430204032e33c3ab3aa37737e3a637b3a737916a26116917d17e0fa168009863604d484f01d81e0b9c69cba4cfcbc0e5bb660ca416150e5c6c1639752a043f661a010a312607b00fd955042cbaea0ca41fd543290402a10c011f01bc2a006f0a1db8421904cb429084201329078a4b952a05500cbcde4df8df4db0dc4db8c84de8da84f48d05c04ecbf04c84f8aeccf85eccfcccf6ea5ca41272e7552c12d8439721a043eea2e50e813d906132532200dd4ca8de4de0db0da4bf0dd0d9cdc401cc8481a97210904c901a42d838c1b02dcad05d0adb2e75cec132bdba97590402ea5cc10b932180402a61881cb9fe7b040260c9c10f026bba8d73b046a76579cac1d98e72b042a0c86010694c1e4bd86e84b32e75d6c184b952a04ba47a002fa33936733c13b1201270b813a2750a207e1281ff13c12606f1a106c0644c22a60fd0a307200d9cce0d98d8cbe4cd8bacd90cd09b84944e8680becc882d41a4ca41a81ac1b01b48f0ab0a9f72e5ca41dcb97590471212e4839721a0402e10d01a8b843a0448c2a0c4201208d4bb49fe7520904033e32c33c3302f132e2e333b3381321780fd2f32fa0ad06132117adba8739041f0bec1881a0bb08e81f82d4039cc941cb8d73b041b76639cec10b83218058839752a0419cb92db610e810f9d84e72b04adc6d803363353233272ba32a2e832533233316f23d2ea2f10a460be05c5a6cbcc9ec3b83d400c840810e80832108043c4ac18ea10a81db983290772e0ca41689bc02ea61810b831080550e5cac126edcb971907b660c641b6d954a0496610a5c6c128190842012b62b3ed9521906ea75d6c164a952a0403253242f62f22f92b72a93213220f813e22c0e30e51bc2b92e00731cb9c580928b883901d48c9f6c3e4c3460e60a71b02a438f0602631e8265277c6d983a06db6612810c632180500790a50a8430804abc7e8ab803202ff2ed2f12ef2f42b22a42fd2fc2270be0e01b70f31392b42bb06e00ed85504b872e3552c100ba8750402ea5c4100ba873047c0ae09802e81ac8a15443bc3fb726010fedc68047b47bc88cbdb9721907ae9c8641488d46e88dc72a50aa2732a12a40a30c64308042e10c201ed985290610e5cac1c6d984a0402a32752ed0af06827c0b632180449040c500b80af0b8ca843882b9f1fc2450af0ad0ab0a427f0b98438048b01ac8badb660e81d98e54b0402bf26f2bc00986340402a18c011ef336ea0ca4112100ae8ad0b906b47b0aa08f802b32782e326a2e12e22e72b70ba0be00eda71041e81c828c3aca802945f13db987390421cc8601db98709044d42842d5206127000d732504eb98d73b0439ee9f552c10983218040218c9c1621870b0530a7c96d73b0432588601184809943b8a809c01f02a65a9d0a8196a843a076e9d42410f2421750b043bc3e8494700ac0a88ac899cab8ad8a94a98ac42a550f5cac10bb0720ba26fb6d854a0614f5cac10a50fedb88041c87b88c49b43d499ee135cac107296a853a072a35d6c140032ea1810cba848043ee10e9cac100a9ca989ec8f01f550e9cac10aeba5d72b041a019c1988908863d72b06d8f5cac12311c3fb61a010cb631804663a521a04617c009bc898a8c9cc9fc8d02a08f43d551fe863a72b041b832ea1a012c8f08d81887ba8d75b058ea14a8196a854a04722a176db852190468c32e15201009dfb5d50e4122396a754a048942590c201006cc5dc88021484201009949d458c9a08987e032e9ca01241f81b7a9c8424100a87600432618e010feda880418c84201da8632904013b26d1fe23923d2682690600643048c4f0a1eb18d) (cond (Nat.blt j 3) 0x591f41c7907f8824a53d53e313b464e20cb9548043a01b83f6e5a010e900ed757053d25add52811fc5620640ad5684fc5663332b5062167014c55cd5fd5bd6815b15ed5f148d5b95c8385737e53a53b536537507bf72a5ca411be1f80ba986807b6ea5e410fdba68043f6e8e01533534ca9db7b0538803fb6c4100edcb104b2002e55001583fad520100edb57054d9632733126c062061064a63b72b041c94e13ed0a93db2db5d6c100b865104053f53d56d00b9544047d72e7b56c14e5015b54f55b94e94dd3c54f1598536c525dca9759046f0015084414270939cb2fe1f117a015a959d4dd4e54e94f93bb72a5c6411e34f3ca9d75b047fc2a550201291d82990820154015080414b700d985507b65482417e8ee54a814e7015894f53946c52f50e5d4a814bb20056053353b53c52c52f0a17c6bc7bd2a0181478c4e0067a6b954a0494b106706aedb7519041a98e1d428106d524439751a043298c201520a6b943a041b7b6e50a4106bcafdb9a041a4194052a4a8db9e75b046c41f0052153152452846e06114efd2cd29bb6dc8641cad986a06992dcac146001481942e43f4f543ccafdb6a051a83f290e01cad754a0404fd4fb5204fc4ff3e30b64308069ad90e810b6421804032e9981cbd986a051891851e48d329b5d6c1e75210904021948c10a652180405234f64f84ef4fe4ff5224f2064ca9d54b042a5086011701b000b654404036d9141db6e54b07b6d90a41db6e75b07b6d0ca4113c47b46d3f0ca6d54b069add5281ca9fe7b043f298201edb750907b6dd4a410fca868069ad0c281438750a050a5d4281ca8d54b052d42a108201849752a0404e5eda74290769f952c10fc0b100ced2f53a93a53953993891ed2d803f6e9010fdba5806e950ca410fda548041e45cc03261d4100ca97104032a5cc100cb973040325d9012e90ca986804ff6ea61c641074ba9875907b6e61e414774740fdb9580403f6e5010c985480432590e01b954329043f655201a98b75b06dd50ca410c9754804329d520100d975106ea5d4641ba9750906ea5d4a4146f0875108051d4861d428126f46e0c9843804326086012f8a98b54b06a63552c1a98b52b07ad50c64106050036d4841d97eb5b0769fad6c10b5eda5109065d36cac13f2481982d802f247436f46d43247f4a147c4244794a007a00edb75041e90e41f00361d88100d9760041ec3f6dd20100db877072636dec10f98608041e01e41e90c8036e188100db97004f88021d8c810087642041e01e6a636dec10aa0feda9804036a588107ada8ed7b065b69d28100da76204036a1881283f6ea6010fdba7806ea61d241a96b54b06e9d8ca41ba74329047ec1f6d5084241ba97429041e003e9107e21a884281863ba2b05000cc50d918d0bd1890ed0cdf00d9862051987d54b04b265edba51907b6e94a41edba50905d0e946c1071974a52b041b795084241421a50b076eb952c10cba42804042343342f4322e95084241edba21904199d0ee8ac1974ba2b0419c042d3fe42e3a8543da2b0403b69541eda210905db695281543a21b04042b2fa27d42a42c3fc3f84283af4244273ff3bd1320fedb58047f87f76d50ca4136a0600fed758043fb5da0198fed7a04f835d50ca4100d8760040365d8810f98638043e61920100f986404ee403b65d41d864319043e590e013b333d1bf22a27133b1a6ba8ed7b047d36e61d241b98ed7b045bc5ec03b69d410feb968046aae5b552c11abda8431904db46a43e610e01cbfed5a06e9fb56c1d5421090662e9d28198cb54a0421d08601da7432904ce76e5d0a410c974380727fb5e8100df0eecef8fac6f46f84e86a03c47a86f0bdc6886a43fae9a011230ff0a20603033271e117e124da721090403bb3b83793b63e73e83b43e33e436b3e21ba1a61372f41210fd1a727e1a51e53272fb32e07407500ba9750479560773a11342a914dd03c0b884f550f9cac10f60f50f9b6d753a04cdbf9d4ca4100dd0f8ceccf88ebcefc7801c01cc6d419c0261c8c13600f300e754207f950c6412b500dc0ef8ec8ebc6c430972108045c8188bec6ec03ad36e2ab3b83b73b93b03bd0cb8768046b85e84acba03d43c45ec9c86bc5e438838f6e1c8641543872b044ff6e14ca4100985300402550d410ac0cbd06b83c43cb6e9c864116200ce0e8ced0ed4e94ea0d98ec4ec05c85d09ac48859c69c5cc490b843b83a86c8bd0ba0da99061 0x16e56bf6b16b86686bd1262780a10754220760774272280e8edb7659043cda955c43d18848a03f6e4e011274019d1492b4f1ee1a61ef6aa06b63e601b59a9b764a0590dd46c15eda86b54b05921d46815f87c25904201572418750a045edb8649043f6e0e0107376a4ed4ac156c4242a007513301a9ea6e18e815bd0ca931804ee64ee1068101a95aa1ad5a91abda9dac1a85ac49a03e7b6d4ca410f55616032a59201a96b53b048a47d19b2ea61ca410b406d0e15ee1f50fdb94806a1add6c10d1a85f250edcac1120103f861c3f54e0067c6ad6a26796a96a86a06a56300ee06974fa9e7c7bd99d4e938802610c010ca943806a6d95281a9b854a06a6dd528153275431090589550dc42c11ab0f5476173edb7109043f6d92010f5863b71b0590edcac10ca8638056b59864b72b043f2a4e01533a93b72b057f54c0066c66d67067d6696796786206750be2301f41bf6370a0654a82b56e87843ec3988cd04840fd5275fb0ec16a0ed5658edcac10ee550baa12dcac15fa4be019a99b59a59e99997f59c82ec8b5628edcb3149cd387c42f86f42a96dc6f83e06944f469998421d482015f496b843a07b6d48241429103a36e3952c1edb8429048ed2e005f767466366766c0b55210ca960804026180812253aea61ce413aeedb732906a62dcec10ca96380402618c010fca96804eb81bfb6e1824100b8635072bf6e2810ca843806a12d4ac14aa22d3b10e083b742a0406655336386600a607807a1f107b26426507d2685031f817d1fb0fda96804063f63e63253166163866362f6365e666263b6332919c1e003e618817c03ea19810fa6548048f87a81cc2853b41c15f4690698aec1bd884883b6e9964100dba75047fc88088402e9d8010cba74805198881d8e94ac15a53ed509bc8809b088488888c89004ab5eb63562963a52862663662a62d5bd06d06f1e1008760204876b540a041f01e53941a15d45f05f8acc19d7e47e01a8690a4c8d87887907946f12afb695024100ba543048a8036e958198cba5a048815f9d8ee8ac130f947f4062d5fe62e543ba2b04206d22516a1fd012853f98b97858897e58ad7fd8b17f17f98c188d8816cc1841946a81c52f41815b45d05d8aadf5f11f006217c0087540042dfb6d50641987db5b04321d520100eb7550723fade810fc854804f1af573c9fdb7a0403219441443e615201d98eb5b055d46c46caa3f6de810fa8548076a3ad6c1221558688888948803f65da014256f6ebad6c1dafdb5a043f6ea2011350fda86806ea18ca413ae017b97c16b17ad7a97d97dc7ed41fa58c858dc8eb5b0461340fdc868061b295281017953957a97b16a179d7997c97cc7dd01f61a2207c05dd22fd5371bad6c1dcaeb5b044bc0371d80176ca54a0405e05e15f24e05e55a35ed5e75be5ee5e24d1fc032ea58152e13513613a13713b00fdcb5048f9256050e0fdb758043f6dda0100fdb740663f6de8117813800b8760043f5d52011e91ea177b864329056a43e5952011eb1b916896da54a043f725a01ba54319065b2e9681016f96bd6fc8db7ed5b042bc02dd508153f016cd6bd5c56fd6b16ed6f04855e019d5e465365a000edb5504035d50810fdb548054ed50edcac10a9015b16e96ed6b96a969d6dd6d94f96cd75710fc0723b95725245755803b6e54152a00db962065ae15281267cafed9a043903fb6620100db982043fb64e0100db93205a4fb0b20e4202fd343d531db8e75b041fc3f6e12010fdb8680610edcac1863b72b055ccd82612dcac152c42b016ad5ed6b15e15fd69d4bd69085620ed0633aa5634f50601fb4d3d001d509413be52606b2d5c0cf402a50d010b50bd0a932180509c5bcbcf6df952c193b742a0405375a55755a65795a15a257252957e00a9864054ec399c3a353c4ee53f560)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x43b803f72c41c6dba4a071b6d5281c64d72b041a049e90edcac1dbfe75a05eedcdb6d79cac148ded3a72a75d2c133929a89adc60db8538056f5eb003b6e14100cb986057d1cbd3fddd56e1e9d4d15931b610e8156200182f0608818274002e148c1402a1486012a4d95210905fd93a0a9539ddb8006081ffdf84182b5b02e80fa5a22ccf4c27a3538f6539cac12a11e8a8b954a0612a54a81db9f75b04bc6db94a04c17ec6d943a0407fc0609c18257f97ba060901b51c0dc1dd16e402a614c1373a98d75b0402ea14415e73b3db8f75b071b6e1281276379984a72b058e108681006310204318c42010c96108071b690e8196a421a076939cac101f9dfe5fddfa5fe9fa9fb5fb9fd9fadeb1df9fcc1b5f4620fe0fff75431905a9029c1b572a1cadb75a041b5733a5747060bf6217643600be361364985a72b056e58902fe5929cac10b50e04fe0a5c6d854a04384319086010af77401fa9fc9f89f99fc1f81fb1fd1f8de95fbc2841a15bd149843b00b7655041f8384de474f90e219dc9d0a10e4dceb76a0439480ee7620b796d854a0437190e016a464ca72a0407e07e87bc7ec7ea7e97717ee7bd77f490d4b98cb75a042f0dcd3cc2ed206a853a72b0418159d9f8707a0bd0bfdcaeb7b0403614d0100dc836048da4f29ca8100dc9300407b47e47697b27b57b87e17e267842d2c18ea36dd681dcb7219061b2dd681eb74319042801901947a81987f44d3236dd68196cb74a0436a192010660a406456876b01eb1eb5ef1ee9ee5eb9d85ec5ef9ec002a1c8c1424ca8db7b0596aecb8db7b07aebdd6c100eba7506ea39d6c1eb72109054dd5a59a61969cac1535065210805595ae837218e01eba521904ce6e1b9d6c193ca52a055dcfeb8a0407ab77b77f77e7ad7ae7a27af7607aa7a10b20b37019084b8fdb721904a20c86db75a04bb94a01b0ce4ce969830720ca86480429c3f8077777b7aa77e7a77a673c7ab77a1052ec06a3f20ae0af4b4061060597542a0607a0d4d0cee5b29d2816fa1e507d301a0077b77972c7a773a7757a877c7a97a47a5777778dca721904032a5d412e80663ee0aa98ca75a041d428d2b01d0032a1d410ca8548042a1a63686ca75a052b184150dc82c172ea72b10b07b72c424121edcfebaa043faea2011a60fdc93806ea148641c8da75a064f214a8101de5ca8706a06c06e1e6852cb1b041bc07637676fa77777276a72877358ef9107a07b007543306e9d0c641b75431905a2bb2bf5a06d2751ef63add6817b1b69d281791f1bf8076f76176377073f6f477176c76472276d66347557500dba52061b2e968186dba5a053943fb696014e856600ba72306e9c84241a72b21b051cc036a5d41cb9da7b0430c842010feba580763ae96810da986805a87fadc8641a9872190403ae1d413a80eb85480402e615c100ba85704a9c02ea55c16190e1cac12437261a012a2dceba9a04036614410fedc38050ff1b655281c3d852a05182a61486416e101addc91c89cd1cbdb95cc1c8d7994e003261cc1404810e436615201edcb21907723adec1dceba5a07663adec1543cb2b043721520117967c96dc54a064f614a814b3543a10b05ad7b7284241852ca1b0406f97266b752e0dc86480726369ec1dceba8a050a406ee6fe6f21465ac13f6e9c6411950e9c6c152401bedbe9bbdbad7185a754319056a032e9d601dbae75b04d9d4811cc06f96ed6eb6f66ee0930c45620bd5fa47b24d9854f04e862701be1bb1ba9b99bd9bb52edba8790432ea160153f0ba5f74786761bb6e9d641edba7290538d929c868109864180406e26f36e66e96ee6ef6e36bf6766eb2c2bd01345a012363023723936e1226b42b30b84a800cba740432dd8e010cb7548076dfa96c1ea54329053c8abcac0ac82d032dd0e0147fedb742904594bf4ac806b46e66b76e70be13000db755046dc4a99a006e96e46b56e50a512a27c64512e543b21b04036dc9411b4edb21090528806b46b56e16e06bb 0x4d060e43ac0065b41963064e8193e063fc1969063c4196a006432304bc9d88186c12b643972b05fd84a47e41c00325910100c96340402a59441965b72b06a5add6c106c0c9321805dd818687eb4f30a1943a72b04384a0c94308047f8afde8f0f698a812bfa62b71b040063c8193f06584193006580193d064d01939064c4193c064b498c6cc3fd8cc6956a018fc7ee0ca95480599999c8a498c9908fc7c0598ae859dfa83f4186c6018bf7a32e6008642705a8ce4a72dc80bc8bd2a56dcac110ad019d0e548681521870b040064dc1936063b1985988e809137a94b72b0432508601639421a07276d5281c9db84a044dc3f0ea048818312ef5ff600064cc1931064c11f45e55f1813fc6da84a0458000648c4b8aadad9bd00064c0192d06494192a064b818fe0648419220638c3bd4a818bf062c4183e2342352362311e21381a4176579060906f43c8ab1ef01bc19da7e62a82b342106b0da643804183fdb8fe7b04dff29b5cac1060a8a9c183100dba92064e9886814ba0c931080403b69941c9d643a05f8c0063d418f80649c1929063dc19280649018ac0649418fb062e839d7ec5b55c1fac183c3a646d06391ed86d89ec8a03994846d03a44c1ecc8adaedeec78c194a9018b52a57e50a9009852604260842010b00ad35900b85440448990652b92725b5d6c17802594901377096210804a8e18adc6c193a862a070f618a812a27e7cafed8a040063cc18af0c9654805196a5b5d6c167f4a90a00018ea063b8187e063dc18eb063d818fb062b018a71b50609c18b67a82717a000ca9420402590c81439852a049ad0e48428100c9645061b6e5281a92b71b04032a598166ec3da92a0418207eaeda9879069b6152816e60018bd0628018bf062f82c050a8852b71b059cc999fd1fc1abdf99ee19c729b616c14357fbc9dba6a0418600018eb062e818be061f1fdc02e1914106295ddc927d1039aa76e1281c9db86a051d50c01b19ac0062dc3888fe4ea14a817e80018b40638c18e10639418e0062d418bf12952c7a742906281dc97bd4e99b9be83c02ef25b5d2c133623706b0e10094302041a18e614a810acedb85290432a4c2016a1ed8532906a6e14e810018bb062f018b9062a418ad061b81860062c018ac062e06fc7807846f05b438c4bc1ed6bc485490fdc1e92d45a01f43905a868d9b5b9418284241a20681a65e406766f17763c33038180ff8294c7260d79c2a50c2015bb22f5e90b25ea1850018a7060f818ba062dc18ab061b018ae062a8dc85d59b4389d946f48d818672370618402a1490163c0a82108059dc6d98f75b04182900fdb9504c8450fca63805edf2b6e1a810b10018a30629ce88a7e238dd836e61a010a80018ad062881835061f818a10629018ae0618c18a506f36a57e632a83b72b045af0f6dca816625a21af4a8543752b042d9ce46c5885bd81a1ef8ef032a0c20100ba651058e1eecbdf6dbdd6c17fdc3d982a04c226227183fb68e016a000dba3204036e980133537733e36e7e54260adc6c1001829061e1bb45818e369b9d6c124b390e084281308f43698c20107663a952a0654adc6c100187b5aa0084302056b56b00061a81821061b8182f061e98c17f57f84e1ca1b12b0773e907863f42bda8e75b0658e9cac1c3da82a043258c2014ef638210a047d2a0adc6c11f40018730618c1867061bc5e45e85ec5d849c1f43a47c5c8541247f64c4001865061d41869edca979044f0ed8f800061c81870061bc186e0619c1863061cc1864060951b01821482e12eceed367c1397bf3bc6240fc64380403190d0107e073864a72b041edfc97c58c9f84ef1f88ec8cff72a5c24132877e00fca64055a4cfa9935cac164a982a04dd94865c2c162a662821970b05d998e14868163a821a06a16dcac1da8e72b0436a14e010018330618c183f06190183d061841831060e01834060d5fd9fa01860d754319050f1fc5f8c5982d802a5c8c10a74aa3aa853972b057c85945985843c81a0a9d4d0df03b7b5d0c6411bb0686eb) (cond (Nat.blt j 7) 0x1067a019ba068cc1a230689c1a3733933a33b3362e723d2f10638419292a9108f89f823201a873d1f462f2e21f70bc0bb0bd067d82f83dc0068b01a32066e41a34068901a25068ac1a26068c41a29068d81a28063a1fa09e99f55c018e606406606506a2b3549fee9b9d6c17b5064d0a81ed0182a2a17e5064e819612a30ca910f8a94a88ae4a980068a81a2f068b81a20068901a33068c81a220688c1a290689c1a34066dc1a30067941a263363373383332e423a2a62780be67b56e0649818be063908ecb842ac5e0c882a878018819018fb7261e410677b84a63295281079060f829d02c28828cc7fc28193e7bb3adc9871090470638c19bd063b4c08a841b11f81bc294e8d290ec40068b01a2b067fc19fe0678418d5a81a7b6948641a52b10b07fadc424186da54a04ab5e9cad00067e41a2a068a419fb0689819fe0688019fa0689c19f7068841a23062d418bb68288ae1f2890c1939064dc1ec9bc6dd967232e32f063f5b7b0072062c039dd232060dc281e2a81af066a819c18bf23c4fadceba6a040067e019fc0689c1a23067e41a24066e819fb067dc19ac26d0b307a7f30d96538040366190154182a7fc2ec064989f02d8de5e982594820177a32406477b27347338990187b72dc241a52b70b04d2740619c18b607d0019fd067e019ff067e41a22067c81a21067bc19f6067d419f1067cc19fe066d019a62671af4418ad062cd266a326327063d537a806a7e41e16f538329952015a94edcac12282ae07848d38b06091fd8b982d993294e81060c018ff0d98648049d0372592010fdc64806e9bdd6c136e4b73eea281fdcb71905db984ddbd19c37210e015213294a81268060ec18aa0710019ed0679819f50679c19f6067c819f30678c19ea065e819e5066a018a11b56e90dc95480403259441dc6e75b048e0683b72a1e410628f72b9dac16392f52f606393b72e1e4177661eca5969cac1061d42b037250e011f67fb06400edca5049ac5cb72b9d6c152727a063e47f8977f061fc8e45c837258e0196cb75a04aedcb7190436590e01a52b71b0765b9d6c123743400dc9320400678c19e1066f419b506780197622962c2624ff06590182819ce5d95ce85d436610e01061e367aea28196ca54a04193200dc962040066ec19ac065c45e4d98de50c90e148681ba521090653294a8164ca52a046061c0796da84a04192b0019a6066d019ad066d819ac065ac19a9064f419b2066d476212374fb0641e126700ba98505490cac5c8ce48b92d43889f8cbc18e70a0141cc032a588136b5663f30f7064a08e9da8d064ddfec3650860133dd9eb84a04dbd0a00066c419a1066a819ad064e01966066900372a5c11bb0a965280436594a0100965440402594d015fd77a47f42306190192f06188ccc032a4c8100da932048c8fec8c367ae1a81eb8f75b040066a419aa065dc197b064f0197d066ac19a006698197a064b819a70ef2ad2ae2af2aa23b1b11fd16967d1ef5f21685a323616b1b22380076540049cdac14c0f390065a512fc06594186c060dd3b81ac1a9eb49bcca5f1ff48be1bf1d0a6341b4932007132100ba94504a0fe16e764210906a76d9281272b6d92810ca4308048fc2d0032509012ff0c9210804bfc2c00065f4196e065d10e594a81065060f40065d419cbdc1a03d7276d9281001978065f0196d065f4197e065a8196e065e4192f065c01921065e9a904eca807c0a84a889f48b869099c3894937261c24113b66f1e15e4064f01938060a9ec9dba8a077261c64157322613bc98d74b05a060f12f8f0db964804b9c898bac8f87b9bacc0751bb76e061e003b6dcc1653872b04bc41821061e5ff01a9e8d352400feb750403b6a141060f32761928100c9434050381a0bb82b81ccbbc5061b986b77ed067a65b72b0769b9cac10da6538040063c8196b065848a5eb818fb38182b (cond (Nat.blt j 8) 0x7276e9281066001ae906bb81af706bd01aec06be41ae806b941aeb06bd418c182233d3be06abc19a60f82270be065f86d4192167f00fdb750419fa067a84007521204192700e7525042bc196d22f0b81e706a8819f1001ae806bd41a7806bc01ae706bac18fd17b411063e019b1066fc6c019a71a35f01a2064a41928065ab275d92816c196f064bc1937065c01973001af306b981ae306bc41aee06afc1a7675ff0cdcee018e8067c818fb6cda002a1918106aa02dc19f43469bae98ca41339382f42d019212019a31f11bae9d4641094001aed06afbf9d48641069df2a3f9ec15e7238001ab806acd8a1d46817ea064a8006b981aea06af41ae806ae81ab606b941ab951fcc18bf067a42b418fa063e50c5942c1432650b042d003b6e9c132b3ac063bcf32917333c069f42b019e966ddc987590402619101060f018e932d00edb770419b60639cf996fc1a71064fc18f7ca8d72b041926117bb6dff96c1636064fa4ea08681065806d880002e9d44184b752a064e9d4a810db843804324c82011acc9d843a0419b57a3001aab27aea1964147a13d001aa706adc19a506aa81ab2061b018e10619818bfa86432904006acc1aa806ad41aa506a9c1ab006a841ab12f9060b018aa37a062e419b4069ac18bd0a107a13b43a652a041939065c05c10e948681170581a3f066b80069f81aae06aa01aac06aa81ab206ab41aa206a9c1aa106ac01a6306a90ed09bc193c42c6aa06588ec4c90bd84f01fc1e41a41a31068fc19c1dc19b4064dc5b860629cddc19b107e1630b100a865304036a19010bf1a2eda8709044eded4197613c17713d94a862a0468dfc86880069e41aa906a941aa006aac1a7c06ab41a7d06aa0188193a4bd067a81901a2c07a00ecba004ebcec0eaccf003ae94c100eca5707b150ca412b02f03ab2fb2ed6f05e3065ec1933066d4a2f711a0b70bd0773264b25f02f259ff587fe4b15fe64a9c032151810c8421804006a881a37063dc1a7906a901a74069d41aa6069d81aa12ea6ed7ac0dc976804dac2cc2d42e403261c413210732ed0639dfe018240ad7f9864a52b042ac18f1064dc3892fb723f9ec12f3065f6e139cac1001a6c069f01a31069cc1a7e069c01a7b069bc19ac5c1b4e88bc8b91b9ce8ce90dfccc16e8192a29e98d982b82d0bf43295020106e28ba2e979cac129fc9ff819795397f322ebafe75a04259082016a70bb98fe75a052d8261486010a0dcafe7b04dba1729ca81001a75069c81a730698c1a67069a81a66069dc19a33019244a7066d09f8de8decdd8c9c190af8de4ba4aedaf96c41921202ac195280329486015bdeba5209049fae639d6c10c852080773fae681dc8e75b051e40069b01a3c069801a6e068841a70373374747007210307ae9c424100a871304db08a9994be08b5dd07dc3c83c41a2c0f45f312d001a38069a81a680699c1a3f069ac1a3b067f4336e2be2b06b32295ad0689c7e00372a541068a9dc87d40069a41a36067b41a33069981a3a069a01a3c069941a3d067ec9c4db4db8da4be972b144db09c0af0ab9ac48a0193c063d0c9153337717701bb393fcad9fd419f6761084210804ad2196dcac17e80feb86804ac3aea1c241eba871907aea10a4100edb8704b81d88192a77014d76d0689c48c032a6041770eda642905db4bf8036a59c1066c00068f41a39068c41a3a068c81a3f068bca8c3a41834324064f819f50eceba65290430fb0638c18e40019e0068ec1a39068a419ee068e01a30068f41a2d068bc18e7360361064bccf0bb4cfcabca2642a421d8c18ef2a10c1832322064f019f3061949eba987904388193e063e01926001a36068e419ec066f81a370689c1a2b068e81a2a068b8cf4cf8cfcce8bac984bd418e5064b4ab482622a218c906b1fb403b6e8011f872c27e6a111fa819a55a17b94ad1bd7ba4bd57b2f72a3eba97190403b6a54117e066f819a96ad7ba5264fe001a35 0x106ec44a01868064e51060a01b2100752170401d4c54106df81b3293b752a06a2dd4e8106de818b30659c8061a9ba17f0187c068cc18b177b063a4006ecc1bb406e9c1ba406e801baf06ec01b3706e8c1b65069841863064d19a0182306bf0d8018bb63b4b65f36bf6776e00f306dd41f01b7b67906cbc1abd6b306de418b2065998b4eadca01a3015b95b8432a086015fda8b742a0765394ac1063edac4006ccdb8c02a10d01068b41864063e41876629062af1b6e4e81063897d4006e801bad06eb01ba806ea41b7906df18d1cb99910068e98a41af56610fc097b19c01b6e6726ac2c006cf41b7f06df01bab06de01bac06ea01ba706dec032a4dc1068e198819a906d941b66060e8192b63267872c3989c1af300cba92058b98f98b0a062c43e6a2dd52815221d06694fc00c943104700c6432041b34c6d754a04da0df01b2f36b5ed06cc8193100ca4340418a4062c418b2cad984a04006e8c1b2606dfdfc8ba17e88c57ec1d724f5cac106af01b2f7f2064d01b2e7fc06cac006cc803fb71014696c2001b7a06dfc1b7206df81b6e0c1a2c63606cd61ca5c6c1463001b7d06dc01b6d06da41b2006de01b2e0e70a106242d2f1066808c43b11fd6b5af90f118900b906695df019a60b872322277766a4324fc522065c9fd01a7c062fc8b18a8bb419ad2b276a0e811ce0094321040250c8c1068b032a50a0122706c993c81ac7ec1b2326cedb6509076dbf96c1066a9c9019f2067cc2f888c19ba067d8006dc41b6c06d881b271e80e04b300ba7630419784776a06380b40d2d41b3c105061d02f13ac88d2d02889a019b3722067c419f0221067d019b8001b2506dbc1b6706dd01af706da81b6006d981b6406d8dad50cd0e4197c6fa6612280be429065a41a736212234b177376e078647e42bc2c109038c8bc667f6370076503052cc1b3a0aba8b764a0402610c8126652a4e7dca8659052bc1a722700a506bf5b902b82c0006dbc1b2006d881b6406cec1b6106cf81b6a06cfc197f065901a6e57f009864204025950015ea76c767065d5bcc7c47cd2ec02e5d4410ae4be3e1181af507e7818be087b08a089819f1001b3706cec1afc065ed3848a1392a75d5281436520a041a6b6f62a4528710a048b53907e8006d881b370ab627069a52f5380006cf01b6506cec1b6406cc81b3906d981ae906cd41b3806bdc1a8b0b516500a7651042d41801a74061067c4ea81afc1ee63206bec19f20feca980489533881ff00ca93604561d1bf00a4302072b6192810fca3080419b7262001b3e06cd41b2b06cbd1f002a5d4c162166a47e6230a24b4069811f4006ccc1b3006cf41b3c06cc81b2f06cec1b2c06ca41aee06100edba3042b04ec1a6b3a16290ab5d8067a01af306bc819e91fd191e50f81943a99520100ea864046b072055fd47a0075210051e01948b003b6a1c16e5001b322fc51e001b2b06cd01b2906cd81b2506b9c1b2806c882984d41a65067881aed06bb019e31a8cada86a0402a50d8100a9431052b0784898781b806fdf066a81963001b2406cc01ae306c9c1b3134e1f30a24f34d4cae754a0403add4c10688f275d52813003290c811aa0c03250d81001b2a06af41b2106abc1afe06ca01afb06be01afc12b23a07c4ed34e068ec19b8067b079c600865250419e7652870b041ab606ad41ab7061b87fc7f325b5cac11fd439621a041a2a47e4a1001afc06c981b2206bde5e9952810097540047986f419ef1a50689d1ed1f8006be41b2206bcc1aef06bfc1af606c801af4074123068cc19b0066981c419e00c2548420106abc79878019a8066a4006bdc1b2006acc1afd06bd01af106bb81c90ea18a814e200fa86406a3fb5e810fe068b819bf06ab018631f143a621a04006be01af006bf41afb06bb419c1b0ffd706098d8418f23e2067f019256a35ea065061f4cfd0946a4b143f9d5201bae754a0419f9)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1072801cad071f41c3e070c018fc7617ee7f0069b9fd659294ac1987a52b041d01ab76bb06fa1d7e5781c8183807319243a0c64208052d819a81c848183c427510a0419f34300689158d0c70f61ca8142e24b28006dd41c770728c1ca2072941ca6071d81c7a0729c1c38070a818f673b7e87ea07006acc19aa6b706f9197e1681b8183406f069a2a61d4641341830c6d874a0490668e18e94ac1638742a04b060d43258c601429067f52858dd44281d87eb5b0419eafeb5109054e509d096a0ad46c1001c7b06dac1c2e071b41c79071e01c77071f41c7c071b01c70070801c75063b1cc5ef80294c941987a53b0419b86ab06ee0d7b5381aed069b95f418818287be068f01bac067b818e00763ea61d42416258e94ac1068ac018c848100632140419bd531b6dd2811c182f060f1085482c1b742109050dff6d48241066ea9ced4ac17a8c6da73a040070841c60071b01c6b071c01c6f070fc1c63062fdc91ec5a801bad987ba5b05ea661e952c106b801a617b1068bea61d4a41061f879c0321d101c87db5b045edb5219057d25a948681617520a051a8007189d0ed4ac1a74b52b045001c30070fc03258c8157a1a200dba7105dda5a9d0e81066a10c5d42c1437521a0419a943ffdb5219041aba460a43b52b0518518369394ac1001c3a070a81c2e070ec1c2b070e41bec062a9bbddf36a61d6417e7eda875905df019ad326eba875904193f4ff001be8070dc1c2a7b8061b1ef41ba1001c2b06f9c1c22070c8a98bb403e58d01c96d54b065bfb568106ea4006a8c1c25070881c32070b41c2e06ed41b3e534009764605de402590d010098743041b7a067e41a3916a7b552c06eabf6e9d64106d9d591ce45b5d88acc1ae2065e01b3756f93a742a07276a1a812e72b8281b34001c25070a41bae0708c1c002a1d4c198a753a045b419b1067dc1b62065acb901abb06af419f383a752a042b5fb81ba32b406cc06001a780709c1bfa070841c2206fdc1baa06ffc606ccd4637069e81a7b17600b8753047537535486067cc1ac1b3f6e60e0066981c95f0b841ab8062ed5fe0edd4a810679b276e0e81066b019f23ee06ae019ee7ea06dfc1b2cc9d863a04006ff41c2206fd4f7634e10a24e71f0068a8006ff41a7206fd01bf106ffc1c2106ec81bfc06fb45c14c94c0d398c41a7400b975304025d50812e00db754805bad2cddfdcfd2f4186506cedd894801b2a067ac197e5261c9064a062a41ec2a24e70dda55dcb855d10e5482813262e10b62e2579323001a6d06ff01bef06fb01bf706fac1b28354b54ac862c069bc1a7006a8419bd2b806691d90cc4cd5c90bb41b2a083b9bd8aa83c40d75e72b0419a006bd4006fb01be952a528141b647607617640668419ba001ba906fe01be85295271018ff00dc967047948bdcf8197f762066e0006fc41be652752500ba753041c0fac1b7f56806e895ac197b56e066d8006f881ba506fcc1bf406f8c1be406f801b7706fc01bef06f9c58d3d8ed4e801ac1aa13a56ab6766a846e67b068063ec1d018a106cf018a3067c8186d0618d1b5dd5b84abc197406eb81baf06106c70b066981b6f101b7d06ef01ba0065fc18fe063ccf3ad06484d882a14420106484cf7f6614641001bbd06dd01bf006fc41bed06f801be406e881be16a5061801a7e06ce419a306db12ac1ba786b754a05a9c19ee06ea81bab66c06ce4187f065c0186937c063dd2e59dd3c81ae5b5d528137d063e41b3f06dec1b753d0e1c428136b56a3773740c4841b3f6bc06bf29b5d52810678cdc5bd4196f066ac006ef01bea06fac1bbba9cba7a041abd2bc6f433737d001bea06f981bb606ef41ba50098703041b3106dd8c06dcc1901ba81402150981852970b06616dcac1141b7106c8cdcc18760f106b84006da01be006ec4dd018e3140210c941431870b048950861c2c16bd36f001bb006ed01baf06ec4187006585906e995ea62dd528198d754a04193106bf1ab41961061d41aed065f5a84006ee01b610b752080401d4c94106cdc01484041062e41ba3c6d753a04006ee41bac06ea41ba406e941b3c 0x106ec80076a41da5076d81da2076b01ce22f2075b01bbe1b50718dc98193c06dc41bb16f32666f572c001d66076901db30768c1db1076a01db50769c1dab076841db0074e18e01be10fc36b06aedfc18e43f725201063d4f88ff52ec18f6724063dc286ea50ca4172c7a9edcb759043901968009643604b0986428041cbc066bd89663f71e81ba8652906ea194241edc7659041bbc201bbf06f81d941be10cb7648044070f41bea93c762a07add88641001c230b606fadd880076881d2a075cc1da306dc5df42e41d3e6e806cc1c9c1d2200b7525041a3add48641074c01d3106dd57bc1d34001d720768c1c72075dc1d74076901d73075fc1da00eb776060b403fb2d4142c06f98feb7a0418297b80668419a277d7ba066945073b01bac00c985307263adec1064997a03fb25a0162106eacfa1e9419350b1001d6e06fbc1d71075f81d7d075e41a802e5d88100eb97506a7fade81074cc03fadc811c1b7e0e1c98fb7b042f98fc0326188106394c9de8025e006e917ec18bb063a81941bab063b400759c1d77075c81d6373c0feba7805576b0c87438044a461375e3001d73075c81d70075981d60071881d64075bc1d67075d01cf706f941b780bb6767f867c064d81937dbafe5b0432ea620106dbd9ec1af2071ec4941caf06ee4193a734064ec1c70071c4b8190e94ac1071801c7d06cf8591cd81b266a006dedd0e94ac1a76e54b041cb906bfda8ee63a9ec10eb00feb94041aff0fe976804193306fa0197d974e52b06dd394ac1065f82bc006ee81d35075941d3b074e41d3c070dc1cfa0b0008754405cf59a81ca506eede93a950c641064ec02e9d5c15f87a373300ea757059dee63a96c162a072b81af4065b0bcc18ee76cdc8ea7b07236e9e81069a4c985ba2b04a141cbc963ba2b07add482414e6638520a040073801a3b06bbd3b31b6dce814ffb73ea2b076ffa9681fea2109040074d01d24072ec192c63afdba219043fadd2010feb768041e9c8c18ff06b9c0074901d27074bc1cb7073941d34074801d300748c1b41b81c01be1764071c41bd0bc1ec5d41c41849c18d97dc186e0e7060069c4190c729341a3bedca7590422f8062a96d418ad72973f62473c73b001d30074881cfe074b81cb5074a81d25068d41af306cf98061eba732904988bb81bc1972e543109061b29ce81638751a041af0072a49b6e9ff96c106bf41abf063cdb064f8a9c3a439e6329d281c8db74a057c5ccf73eea681001d27074a43c8186c06cd40074981d20073e81cfd068ac1bc194700a752304194199a06ccc015080c172000c654206ea610a410c84208049f00073d01cf1073c81cfd073f81ca5073e81cb3074841d22073d41cee23e3db71e481baf732070fdd3fd5e5060f02d402150c41008653304b06716175aa01ae2071ec1aea067f81ab24af00c6534045971b69528121ea403b6d4c1db7eb5b0403ae9541dafeb5a05c9418b3a98db5b041b25067fc192a0629818b3061fc1876061dc1c635a8062f727f69e81064b00073d41ce6073dc1c7a073a81ce7072a01ce3073cc1cf22334002190cc14a5401ba3726070cd13f15b9060c02a4021d0d81068c819f8704d802a610c15f67a01bad484241072d0186a0a2061ac1ab406bfc28c18a0ba8e54b041826064cc2c88c42b41f40073901ca2073b01ced0738018ef98fed5a052072c7ad50ca41060818c19bc0073b01cee072f81cea073a41c71072f41ce11c806dedbf81c2b24fa56c41828067c4a54b181aa00d9d81c69dca5209041a7d2bc02e9d48641241a7606bdeea614a41001ce7073a41cb8072e41ce4073a01cb5073941c7a072f2a610ca410085433041b746f70709002e610c13e15a9067a4026151013049a629d52815e632706a9bae9d4a41ba75209041aee060e6ea614241060cc183b5fa008520004182d6b66eb98feb5a07f6c842410f982080727fade810678b2636cac1070940072981cb6070e08a40072e41c6a00fedb40402e9d0c15ec0618c1864da5eb2b05fabfac84241065a73b21b04006e841c7f0728c1cb1072c81ca2072981cb3071901cae06489d9dfd1fd81f15e83fb72201066e55edb881bef06c901aa55ba347b41aba060f57c8326186010087612041bfb0698040764722a10e94ac1984a52b041823001ca9072a01cab072b01c7c) (cond (Nat.blt j 12) 0x1001f2f067ac007db41e7f001f6c0cba83804007de41f69dca973904007de37261ce41001f27078fc007d941d33001f670d9863804007d941d22001f6407ae4007d8c02618c81001e3c06be0007cf41e6b001f3f079e0007ce7b72dca41001f38edca72904007d981f36067a4007d91ea8007d977261ca41001f63062cc007d881ba1001f340c9862804007cb7f72d4a41001f2bedcb52904007cabf7294a41001f28edca52904007c9b72a14a41001f24dca752904007cc81aa5001f322e6001f23076a0007c8bae194a41001f201a1001eff068a4007c8bf9d94a41001f20ba7652904007bf801d949c1001ef606bbc007be05d8007c92a61cca41001efcfeb532904007bebae94ca41001ef82a3001ef7a98532904007bd43e0007bd0cfc007bd0cd8007bcc0210c841001ef106ab8007bc001d0c841001eee073d8007bb81eed077ec007bb41eec07ac8007bb01eeb222001eeb07ba81a29001eea07ba6a150ca41001eba523001ebaedca71904007b9d294007ba15b8007ae88dc007ae43d80076cc8d8007acbf72d4641001eb0edcb51904007abfb7294641001eae0cba51804007af08dc007ab9fa0007ab41ca1001ea4fe7531904007a8eea10c641001ea16f4001ea0ea74319040079f9cf8007ab41e7d06bc8007ab01e7cfb5431904007aa81e7a068a0007aa41e79db5431904007a9c1e77fa5431904007a941e75163001ea4079d018e4001e75777001e75edca219040079d032e88601001e716fb001ea1760001e730986218040075b021d88601001e65064c40077f83e4c8601001dfc534001dfb063c00077e81b2c001df906ee00077e025cc8601001df606ec00077d41afb001df406dbc0077cc1c3a001df21f9001df11f7001e3cedca709040079a81e3a5fc001e6800a8703040079a13b00078d7f72d4241001e33edcb509040078cbb7294241001e30dca7509040078f6ea1d4241001e3d1e4001e2e072c40078c6e9d94241001e2f2e7001e27dca7209040078c81e22127001e3107886950c4241001e21dcb2109040078a7d5084241001e27067d40078981a3c001e250679800789019f7001dae6e5001dad072f00076b01bbb001c79077dc1df8073d81dfb077d01e24078a01cb5060e01d65071ec316f0a70ad670068981c32066c9bb81d720b13b7060c02061906e9ff438439c3c400789c6e82900078841e22078941df9078981c326e10658020ac0a3076f819bb001df4077e01dff078941e20077c5aa01c316a7071508c87fc1966eb753290419670f10087532043066a432614e01065dc4e41c3546407e001e21077d01df0077f41dfc076901def070b5a8c1b41b1a9101fb7f713376233e2f2062801de222e065883b8196406aa83fae8e01722329fdb73290418ec33e064ac192a06389ec41d28070c81be1074e1dd018787754e6141bb1072c41da306bd81d7a7a2428751a05df9e828ee10a81241affb86e54b041d21001dfb077b81dea0709c193ca98b72b04193d67d068c7f5c84241065b41c750098212057641b6200d7425041cab070e81d776c19ad77d75ea9eb1ec18e508281cafeb8a0418bbb84e52b069ae10e81001de0073801df1077c81dbe076ec1da3077841de5674781bfe74197d719d41a296f45b31392419330a98618041d39061cc18a5061e01a30068d01a6072706eb0187c076d8187d0c18a606ecc18fd232269063e41d2e071bc1cff074c3b6610a41062f80077a41d72076f9bc401d484c1070ec8cc1d6906ec41d68ca6d53b069add4e8132b063dc1c68618750a046488001db6077a81de5077981de9076e41bf666c59532766d0688403fae9011306eb071d9ce4192c0b606e901ba5064f89e4196f73f6ff762061d0ca018f5063d01cf206eac1d22061883dc1c65a97b52b06a52d4ac1db7e52b04025c8481a6b721a06a6dc86810ca9218043faa4601a9b742a0401d084c1d74e52b041c72070841d3eca6d74b06a5b952c1428750a04329842010ca96180586508281001da31b6 (cond (Nat.blt j 13) 0x1067b8283528e901eeb93c842a04ddc04bc0a5891d04f86d404e53c1d41b703791fe4a442b3771781631a817917c6b806a806908f88b47e86986947f4fa16981ce607c98b6afeba7509052ec4991c1acc1f3f0a3e01cf24fc07b8c19eb32d37546a4f04ab17d201ba51ee9f952c186a743a061a9d0a812e607b91bd11c3236e9281dc8e54b054d45d002e73696b6076a1bc54c51b4046d72546ab98e54b04b9401f01f322322717c17a16e13917e1a51ee1a33fec9dba7a041b7b72238b83a9d8ca4142407698da8d93ae5d0a4107688036916a13517a4b72e900a75420418002e9d5410087542044e438dadc1a7e174072d18f81b632731ee27e008753405090be800a4e9bcc00a5ab263f9ec1002937065f800a59c1a3a0029663f90029640a4d01bec0029620a4cc19a9002963073a400a5881cee002930dcafe5b0400a4fe61ff96c100292fd86fe5b0400a4c41f7600292906d9800a4e661fad6c100292dd76eb5b0400a491da400a4d261f2d6c1002932987ca5b0400a4c138800a4841aa10028fddcae54b0400a3ec1c2b0028fa070f000a4a92f400a4a52bc00a4a261facac10029220a48550facac10028f3ca8d52b0400a48a61f2cac1002920987ca2b0400a3c219728ac10028f6753ba2b0400a3d41ce70028f36f90028f40a3cc1b3d0028f7987b52b0400a39c19600028ef7b00028ee079a000a3b41ee70028f14670028ef072d400a3ba5ce94ac10028e807bfc00a39d0f800a398df000a394de800a39019ae0028e307bf000a2ce10ed46c10028e10a2c419fe0028b0643a71b0400a2ba10e946c10028ac843a21b0400a2e828aa072c800a2a590e146c10028a7643821b0400a29419f90028a407acc00a2b5949c86c10028a7865a70b0400a2bc19ab0028a45a900287d5e900287c0a2b0283b00286007fb800a0fdec000a0f81ce20028ac0a0f41ca60028ab0a1ec1eb50028797f600283aa9fed5a0400a1de5f2e968100287598cba4a0400a1f90f294a8100287c7aa00287b07db90e1d8a8100287907ac400a1e10e1d0a810028670748400a1981f68438761a0400a190283f002869658721a0400a1814e1c868100283f078b800a0f9ad000a0f50cc00a0f01ea000286b07fec007ffc03fb7181001ffd4ed001ffc3b4002838060ac00a0dc03b72d4100283506bc000a0d83fb2ea01001ff500fed9404007fcc1d6800282f00dcb9504007fc01bec00282d6ab00282c5f300282c069b000a0ac1e38001feb3a9002829076b000a0a0b9c00a09c032e9d810028250659000a0cc28237e0002832062b400a0c41ab6002830071ac00a0b81fff63e00282d064dc00a0bbf7261e4100282c5fa00282b06d9c00a0a969c00a0a41b6d002828079f000a09c1ff607ad000a0997ac007ed81d2c001fb507dd0007fcc1de4001fb3075f4007fc41da1001ff307080007fc83fa61a01001ff05f7001fef07d98007fb818e1001fed07d94007fb0a88007fadd98007fa81f34001fe907eb8007fa01b36001fe7069dc007f981ca2001fe20769c0079895b40079841e63001ebd075f8007ef8032e9581001fba23b001fba2b9001fba063b8007fa01fb8069f4007f9c02a5d5c1001fe54a9001fe33ae001fe200a875704007f80ee4007f87b661d641001fbfec9875904007ef53e0007ef3ae61d641001fba3a1001fb906bf0007ee01c27001fa6edca65904007e9fb6e19641001fa54fc001fa4077e4007e9ffadd9641001fa5fea765904007e8fae9d9641001f7b078c0007de81cfe001f78edca74904007ddc196c001f7607a94007de01dad001f7707ce8007dd92fc0079c01b2d001f7107694007dd5a90007cc01868 0x15fd1ed1ec7a006e33a1ee23633c1212252a0069c87a47ec7c8ce42bc2b02a02a551ba3c1a7813a13e4cd0dc9308043fb24e01065989a81d370a1d824200a68c292d069d50b41a79001f710a28c286a434381a78060bc022c17c1ea2323270fe3b44f61e51f73380fd06fe01aa31e91e877c06a33622122427c069b89f8af88f0cf02a0b844cc9941fae06e20706d0bc141ee617709831080431b383a721a041bbd2a953301cd9cb8af830a3f81fac069bc4ec4bc1a78009c41a6b7ee22227d07fbc4fcadc072c7340a3f06cc01e422c1fb1fe1bf23607ea018232b82bb1e31e27760643303320f7526226176069a0dc01e603028f506a902d801e322b1e21e177506332f2251be2770a11fa2752b712c0673aa1fd23507e9c182223e2ba3310f65252a31750699c7c01b5d8cb3a7015947888a8fe5ce02bc9f9dd0188cb8890280fdd2ac3d471742721bd1ef1e622e1f51b847c76000ea75105cb82854ec8cc8c81e4f07b07c1651ad36907d9cac81a6b07d0a1803fb21a0110694286a08182477b069b428f14290a1e000609321394ac10ba0a1d8023523b1f947b777069c028ad01cc9db9c32853f06fa93f87f85b89b08a07bc6f08906dc1c33069f0407d388dccf7b721d64122d06ffc1ce1b29d28113e2ab007c07cc5ac9a4d9443e70789bae9d0a4107609c948a81c01a6b13c077dc41f50b600f9428362fc078cc7908c81d610caac4ac1a682610ff2781a45ec073b801e306f901a6f26123c1ed1f01683e907eb846c1efb26a228074231084a84841a6726d260709a428311200a09c006f8c7881a6e078c4ef0a98207de41fbe5e21f106dc4e881fe1101f7a0610a5b019a806ea81cec3e8065b819c1ac052e22607ec8292908f893f81e210a2916b01a6700f981fab068a01ef800dfc6fcc988f1999eac1b6e2234680984208055ac1a2eeb742090402ec0e33791614bb7257613cbedca07987a49849bc7954c81aed07006d482a418702a76f40d3e88e5ea5107cccdf10373097a9794a801cf70a598292407ee8292227728016023e3720a0a94c4186f4f90a82a640282627e6f007cc81ba323800eba8504c886b87e8788021c840107e9001d884c1149a018f50fc963805594282e0ca6218041f029740a2e81fb427111ea2e9b94ac10a3c82860175001f7f52a6e96fd7391cbcc1ae55b0063e2e9b952c1141fa4089dc28f03e70a2f04e428b9062cc18b707a884cc006b8c3e50ac5caeb9d92812b12b50db86480418b000d99be1cd003b695c11273f00a0a828a77210ba07fb1bfd6b1bf44b418b200db59b01ff1523723061a818736ae063c5bb028f65ba2ac0a390e84ae09c5b810985b41f786e90a0dc2881fff0a0e0283b005a44f96d41ce7005e41bf5068f86ac1a37229224541f62074a09c8bc039c02610d813641c42301b90e707e983941fee26e0f616a2347a5072d0ec01ff893ca62a07ae988641001d242ec26e1a74e522400ca84204032a18810c9004d96b01b6c2384e20068c3eba85290538019fa06da81cac160001cfe2682271b00be07df42f003210c812641600fdc438041ca9dce754a0403a393ca82a064f218a810c8846a82e01f77862a71b041fbe23e07fa004b71f6eba8219041b60067f03b4192407cc002c7e9ba1adca4e41bc1bb0ca7648065b29ce81067ec329d0e010ca7428043a8cccbb88dc28fd86cb74a0428ba))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x52850f82936a62b51b0428fd84ca62a040078d45fc18e10738428fb3b4064c42933111f802bd27b2e31ae2762ed44aa01c702ec22d2e72ae27a2794af4ae4d7b4e063d01ee222c144d50dc842810cce418f106bbc60690a2bc1b743f506e9c68cb0a8c41f81b231a00e11cdac7bc28f50da7648048005b8bd01caa0a8bcf941c342804ab2772bf1aa2722a42b91c68828c2a2e0a1bc1c3308cd85b4906dc46f002b81a10a20a1b92a82a2d2e54a92282e22a9271063b64f2dca81181b6f07906e885ec1afe93d762a041cb93651e90a3bc029d9101ba762190404a44a52b322326c27e27026f2712b91743753be141d46f4ef19a428690778d8ac1c2d0ccc018e81a4f2d4a817cfac0165063a4bedce81bec1e436001285288684880187957f1713723bb00feb55041c46e41eb93b86650a194fa01dbf627724f69ca8133532b07ef001fd08743080428bb3b157b008dc294842010a2e4db01873017a8aa47e41c41c91f977e52672af3b517a071d499899498843ae0cbe81ba11e21e43e43fe1721a42265b9401bcd23506bbc8c869a61728ac106df81b711ba13c0a0ac9fc1e3200a9c7dc994ab57a01bcecc5e0021d0c813ab22422722123f06f47b51f88ad4ad81c722602b12792b02772713ea0ec30a2232304622e8edb8759042a45b3fae1d64106385885d42c107f9cbcce4373ba33f1ad3fe1b13c6dc8aea1ad4ac1062b83e0f721b50b043a06d25329ca8106c063901aab06395932dca812760a4b65b6e1281007b4d98029d49411ff06cb04224464175008d0998efc384aac9ec7ac8e08dc8e4a8453645abeda7529041807f48981ae0223a75b21b04d98fb41ae8172985cb2b046a81b6107fec4b01e2226f011a11a47e09dc79ca849a08c49ec8d49f48c07d0ae41ec4f85809bc3f7212013ad3323365f8a76b51b045e418a40eb1fd06b986a29cad46c1062981aa7272062a4ab8bc4022c23e2312792731e36cdfc5901c3f06ba8af0adcd076ecc9449920e173e13906df8c8ce89037517b2e4068984fea16dc6c11fb06b8418a51b01ea0a5e803710d01075cc1862069f018b02918d1898f294a8106ae803718c0106290bd0bb35b9d5281d9eba6a0403590901061f83588420107fb498c32a58a01076bd8a614681009a06e10221076c03ec8989b88ccdd04e41c3406afc02a615c119cc81b72376061e84b418a62f7067e85a663294e813eb1088c88819e43f43f722807f97dd48424167e062d028f3062801fe7061c48f46fc1daa007f41b6f373076b0fc8bd88889a95ec9906d0c22f061ec1bf76b623e06cf0187c0a0ac5a86a818662e133a2f3061e47bc18770619c1aae0a2850d428b9009f18d8780b881bf66b5001daa0f50639cab15e49ec8b403add5c13a36333e61829d486016331bdfeb521904af81bf206fcdba1ac4287c172feb750904bb4282506ee029b3430076b01fa24286a66a7eb7f54b040076903bc18e12ee227feb7529041ef576076806d98698bad10930a4c01fbd733233063e002ef1e2441bed2b96ac00acc39839402381a8069e87c88f07d88f87c55e41b343647a8129341da062559d8c2d95c080a49c36c4f0021d49012f50fe008d8698a902b05e0b947d08f0cc44a0ef9480d888ac8b898089c3c1ebdffc3fc1c3900dc864041a7c0dc8628046dc1ff00a6a5d901836069f0efd09837188601060d82a8032588810a1bc1f763fe07dcc2c402311a1572181d7973c27f0a71732e01e5feba759052a15a02b81b2c 0x51c806a913053d06ec09c8cf4d811d08e4cf0c9cdb01881c6447c4223f13be36a3691e547e27a3a763a063c4ee4d881d6a2776bf07add3cd3c94e9ad41af16701ec1e71e90a2b018bc1ea1eb6e633e00df91d1aa01c6354cf4ca0bd8e12f76d47310236d2381491e400de0cb825d4860142b01e3a21fc0a4801e6a01a90de91c113392f2284ad1bc8d1da4c91d070fcfb0ee4ef169c5074c828ff67c0e8079a4ab87f0bfc3a8246806fb0286706bb0bbc1b3e06fcc2aec6300c3ada8004e123307db51a10e428fe67b2ad2039d8d90a02dc6e8bb81bf20c1b3d0abad8bf21f6cac10e967e008c41ae96a263d00fa0fb0d812f81f6a4654363a13a04283372fb2e90752108058dd486815e36b66ed6f76f3079b1b94036d49412a76790873108041b366a26e5019ecc90aa8bf4be8cf01e7b33e1390f23ae9e81074a1088890b8d1956fc8a803222f833c3632a846c36136486a521a04f819e0bf41c622fa4443b12224fd2741e20a3cc03fae941208d57c0a06b9c28bb079f41b315f86fa777d75ea2b0402fe2f72a446024894034be8c88ce519d1a4a33c2fd76a521a041bf3090f8722300b20bec1bf22f82f033533c3376723ab1fc4a326e1bc0a3b403a9d541feba21907727a9ec1975ba2b041e74019b41ee8feba529046c802f133033a4a9119ac3c90d87ec1f3508db0fcc1beb2b41311a2012a0bc0cbd9a83c50d47e81f343392ed070d032f81a60a3943e8e06fab727adec13f0079bc06682e52e033132732d2f82770ef4330f01f84fc0b50618ccdccd81fc1ad04a607cc8c06fc8b3f05fb6603e9272102b018f05c1bb77b10e9843804bf41960064fd5c028f008ed41d2906db42aaf5f30ae66c1f900ac09a0fd85ec02bd3242743342e232a4301f54a307cbc8a75b52b04f858f09b97dcf94fb0cb4bd0183f332201bee064950b8ff002e94cc128193924be4193c00eb5250530a3ad99c2a41e6e5ee67d06da2132d46810748c2610420143f3ae416520a04980fbc5d0026d0a2e4a9c7905d4eedacc00e2feb742904a941c29006b8cd038028b6009a57a01f236af3b7018e4be09a03810903853b4298183407070ac4ca0ad8bf87a4b8c92108c1a82e908479474b054626e5e707c8828266ae4ae3a9d2d42c138861d028198ca42a0436608601001ca6064a869ccb4192b079841ca773b0a4c12f428370b773c001ca5062ec6ec19291a6064a82d41ca607980292f73a4bc0a0d82d9cec0073846c869418ba064a002a92f02ad2ac2fa2e16312600b83fc0b92ae2f61e14e52bb072f01b6733933407e060b01a14064b443ed28b9ca9c192a2ec0c6c86c42a6596ca53a051e802a72ee2ab2aa2f82bf62f23e0b63fa0b72ac2f41bf4e32b9072e81b6533733207c060a81992064ac2217d11d81ca12fe075d02c0fe19dc5951e42a636656664ac2e86a40a0c81ca216a0a4ac01cae01ca00719c206ee01be5337072f5dd8fe08801c2837c00bf08f018ee06ccc4364262062d56ecd946b5290fdde0ae241ef61cfd5a8928881b908742080690ad42c10682119400052103069d4842412f728fc990a96633f01b418d803b01ceaa76b54b059f11f8329d8a0107bc0029d40c107a9418a1b290a8143e00ee0dc47d47cc4e0cde9dad4ac1) (cond (Nat.blt j 17) 0x107157a314bd1b075645620e3eb7fa5b045072c8391aa438c1f3800dc86204390fa4db42b6507cfd78a612e8ac15be06307feb63add28107ed8bbc1ffc01cb963b3073e029cf84eb0fc4efcedca3a9241dbc6a033d26a4244fa07cb93ac1b15d4746753f073e54a802948441462475064c0fdc3981ce83e23ad6a5062adac02dc507ccdec045be0ad85d4ae86c10adbbfae84241060fccc828ee016e048daac1ff40acf82afc415cc1bef06476e2ea01189ca59eccf02f02b3d5725ba06dc41fac76d00ec43842070bc29f2072a1a80ea0033646f4733b03ef43a0e072707698bd8bc95c16e04241f2d0729c2e42c50c803b93a43e93b73af00dba9004e80cd02f9c9509cabd3c0ad4c4e12b656c2f0099ac9ac03ec33346c4700768d6d55b50dcbcceb42f4607293b725d641feba509041fef08bb01fec016a81fa1ebaf54b052d0066432e3bd072e8ed0dfd9c6d973a059d8187c07de99942a13982a3307dff6eb94ac14b153307df41fa867e07f9e5d368ac1d74ea2b041fe832800eb4de0ef4a91394aa8ca50bc18fd3a30708419f663e071e96a484353af72c0dcbd4cc28bd0fe00eb01c82c9be41cb41a07a54e42a906f1a9650b8ee50c57f01efa28fe8fe4ec01c793744343ae3790dc9c19a4067d476b55a80d874380428bb72a0fc53100fdcdc93a93b0edd0b10fd388a9c307c947067cc510361d0a0101380a94cc82067c5bf0b8d09403f436f5a55a30a2917bd4b5c9826fb72a3ad012f8197e00ba5230419a01733aa72c01bf5be0ea9c9d4e81b3972e06db003a3066401a5afccb01efe081f2030e9c00686ef1763a20653d0ddaf82b235a0067ad2e89fcc07ee4ae4cac1efd6fb0d842180419210a74234265f153706cd8f912e81eee3af7b34fb4fa4f82e36af075f6a63ad6c16f23682a107c8c63a200dc860048b8290e901dad07ee773faa6814afea7fb5b0763a9d281002841c304f0c6d743a041fb4d74eb2b05da406e516c4b0275081faf3786c53a542d79ad02af95310a3901f8fe8ff57a14b81b2d53057652f32107bcceed2c41ee54a20d4b05d5ea81ca077107bd41c65069c4de8d801b6106d81d85cb5ce1cb9ca4473b00ddda10e910b1d6b30abe14c028e307d3f93fc5e752d06cb15d4c801ef23ba4b007b91284021d4d8152a1736e316a4ae273071f95c15bc1ef307bd0de81c6333e37806cfdcfdcadcb3b69d424107abc28e50a388069ac1e981c7c76d07a3be36d238067fcdbd0d81d2232d072c018b9078f59fcff3fad48241060d92a0557157056f0a4d42af477842a42e074b02ab2072e82870073e55f32a3952c193a842a065aa10a81073e01a742e9062b02a7e069dc0071ddda01d419fa55aacee4be1e848cc1db44a50ace002610d014ffa83b52b0418b24a2077b1af41e7e53b36836f072a4ff1484da5cf429e007b9c29efc98d52b055ef5cf94ac15ac5b00709895210abb12e10881d242029b45b7074ac1d2a0da8438049b450c2a240aaa50956eddbdfecfd24e9c868106990073b07c9003258d813f10698818ad00c59082812bb0aa910800071b1dd818a94790778dad01e7553229a81cf41a829e50a2d11e16acfb81a3d73e32c4f24f0739735031b6a0e8106cd318f54ac14f84fa0a2b028ad0829aa0a2c56a028ae36502a1354ac10a7901cfe0a2b4ae01cfa01dc01c667376ab13210e851dc1914fd4f47a2e9fad6c108e9ccd88845e418a2 (cond (Nat.blt j 18) 0x1219750a042ab50a5e19e03c40060150cd8cddfc1a01fa6196dc4e01832060dcf77547307e9418224772ec0af841f646b4b7521090402dd48c12f32f52f42ef62c1fe072ccfe10f41fab4b8432078d41f7e364062c41a7c0a5810cc1bb32f0ba98219041bab004d02060cd3a4182e710b8fe50f90b0191ded2e10c81dc29bc3f607df0182a43b07d80bc8029a6d0b4fe10f50adde818ddc11b91c84cc1d350a7bcf8419199838085be63c060b19c92e075e30aeb828ad077985a9b752a0418aa063b0182e4b60750e35ba060bcfd01abe065e4183000fdb85051f418275f62f552d00b8644042aac0aaac2a670aabc05d0a466627d1a835bf0a2a41de277676c58ef42f16e818284b442112f07e90bb4fd10e509c1f7c7f946e092cc1c819733f15b70609418b4062e9390012e77579676b54ef01fa32ec074c0196d53d07a9c1f39428159851a425be0a2a01de10a6d9f0d8dd9b429ea46d67966f0ad9c29780ab8805509d479d11982629d4a8163566b7737693ba0b95b7060944b01fa1421428062f01da22ea46b3b80b15ba5330a7a119c1f797f600a7544041d2d061c82beb0a9e03956f029f9429076901f36065a94e82aa707a902ec38c04524243ef43442277169d9c4a91941f777f44695af1cee01f7f0a8fc18ba0ed0c2ec2a660768128480768cff10a01b429b20a5c8fb02abe7e800c9630041ab506cf81ab707cc418fb0ae882b630609d3e4e3ba4be01dbd841d9453ced81f7d0eb1ef5212625a95ad0a9ad0fc7d84a002a1094100a862104187e42606aac29f307fa3b6e98a414ba33c4a001dad431d8518cae01f721247fe5a30e707dac1f79070b4ecc047a3f528b3fd3e842d3fb76a4dd801f711233b13ad07de02a38062cc1dbc0b45bc0e6075e41d7c4a70663e506abc63b40086431050d9442814f53704f17ff4eb37206bda4ea146810b2518720a057a005a339d94673b14eb01f730e13f8062b81d74075dcff029a60aac92883f96dc7952cc1f6600c6430042af7ed86429041b3107c902b270abcc2063b81af8063c02a7606bc4dacdb40073f43edd88b0dce01f702b9064902a30090d81f687e5142ba236c7f906bc0008a0fa7614b64b84764213f84790a6899901f62003e5d80943407d99f8dfed0e0ab41cfb3b04254a94764270aed0f996bd2ccad418264783f93f54b8064888fc2ba86630aef8457e1e007c94183a061c508c2a77061acdad8a825a906fe8da82ba1060cc1839001ba70a3d018730a2d3f5d482410a2d8da00190d43d90892c12d4ac88f02bbb0608c29b23e33f24243f64a643173d073e18a53f42b7107ca56983060dc186e06188ffc2a745a006d8179828bdd98f54b0428f101084f8d2903d108018214ae4b30a6c0ac0443352f3e13f06270adbd6901cf647b5a05f64fb00b7530071b6d4e81078d189051063ef3785222e7079a55ec1be92380aedc34203f242d064c41efd5210a9b81e6b0618c18622e807bc818600a4f01861003c41cf342a0b118ff8ff4ff14b1284ffcf84f80ef92ad0a4efcab5ff8da4fc5ff5c9cfb52c10e96c419302370a6b4021c84816223765200adad3fc2a6c0aed402ea59c100dba6404b8d5f81e6700db960041e6406f90fa95d8183d060f81eed2e30a4dc183b060f000ac4294ff0ec7333e63b13fd3f63e46cef0ee0d88f073f51ecfd01f333ae4f0381de16a526f 0x400834200040c50a0e400cfe000cfe0008fe4007589e9c5801c11fd1ec1a10e9df4e060fc183a4f50a8b4d24f8c1fb52fe43507cb41f23065fd38802dd49c156e102bba0a2e41dbf077ca5a9d4a81098d01b3c065d18d41b3f076942b6607780ec4013d2c183c4f206d47c182b767a40654374780828b7077c029e50abc5de8f801fb22fb074fc1837065f15b01eb607da0a1429a767c67e004f1e8c1b0191de51ec53bf07ec4be81d3e281836065ed5ac1eb543143807d9f6dff56c1562060cd79818345ea490d51d81fa80609515eb6330afa3f5484241)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8g

namespace OMA.E107Bridge
private abbrev P := Fin 16
private abbrev Table := P → P → P → Bool
private abbrev Clause := Nat × Nat

private def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)


private theorem packet_middle {g : Table} (hp : Packet g) {a b c d : P} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> simp_all

private theorem chain_triple {g : Table} (hp : Packet g) {S : Finset P} {t : Bool}
    (hch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : P) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases hcon : ∀ x ∈ S, a < x → x < c → x = b
  · exact hch a ha b hb c hc ab bc hcon
  · push Not at hcon
    obtain ⟨x, hx, ax, xc, ne⟩ := hcon
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc (chain_triple hp hch a x b ha hx hb ax xb) (chain_triple hp hch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc (chain_triple hp hch a b x ha hb hx ab bx) (chain_triple hp hch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by
  all_goals
    first
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ax
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ab

private theorem card_cons {a : P} {S : Finset P} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun ha => (lt_irrefl a) (h a ha)

private theorem chain3_of {g : Table} {t : Bool} {a b c : P} (ab : a < b) (bc : b < c) (h1 : g a b c = t) :
    ∀ u ∈ ({a, b, c} : Finset P), ∀ v ∈ ({a, b, c} : Finset P), ∀ w ∈ ({a, b, c} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw _
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact h1 | omega

private theorem chain4_of {g : Table} {t : Bool} {a b c d : P} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset P), ∀ v ∈ ({a, b, c, d} : Finset P), ∀ w ∈ ({a, b, c, d} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  · have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; have := hcon c (by simp) (ab.trans bc) cd; exact bc.ne' this
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact h2 | omega
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of {g : Table} {t : Bool} {a b c d e : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ u ∈ ({a, b, c, d, e} : Finset P), ∀ v ∈ ({a, b, c, d, e} : Finset P), ∀ w ∈ ({a, b, c, d, e} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
  · have hv' : v ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain4_of bc cd de h2 h3 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

private theorem chain6_of {g : Table} {t : Bool} {a b c d e f : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ u ∈ ({a, b, c, d, e, f} : Finset P), ∀ v ∈ ({a, b, c, d, e, f} : Finset P), ∀ w ∈ ({a, b, c, d, e, f} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e, f} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have hef : e.val < f.val := ef
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · exact (hcon b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
  · have hv' : v ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain5_of bc cd de ef h2 h3 h4 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

end OMA.E107Bridge

open OMA.E107Bridge in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1.H4]
  intro g hp hno5 _ hno6 x0 x1 x2 x3
  by_contra hnj
  have hm5 : NoMono5 g := by
    intro a b c d e ab bc cd de ⟨h1, h2, h3⟩
    apply hno5; refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans de),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact de), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain5_of ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
  have hm6 : NoMono6 g := by
    intro a b c d e f ab bc cd de ef ⟨h1, h2, h3, h4⟩
    apply hno6; refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de)); exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de); exact bc.trans (cd.trans (de.trans ef))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact cd; exact cd.trans de; exact cd.trans (de.trans ef)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact de; exact de.trans ef),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact ef), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain6_of ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
  have hj44 : NoJoined44 g := by
    intro a b c d e f ac cd db ae ef fb ⟨t1, t2, f1, f2⟩
    apply hnj; left
    refine ⟨a, b, {a, e, f, b}, {a, c, d, b}, ac.trans (cd.trans db), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
    · exact chain4_of ae ef fb f1 f2
    · exact chain4_of ac cd db t1 t2
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ae; exact ae.trans ef; exact ae.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ac; exact ac.trans cd; exact ac.trans (cd.trans db)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans db),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact db), Finset.card_singleton]
  have hj53 : NoJoined53 g := by
    intro a b x d e f ax xb ad de ef fb ⟨t1, f1, f2, f3⟩
    apply hnj; right
    refine ⟨a, b, {a, d, e, f, b}, {a, x, b}, ax.trans xb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
    · exact chain5_of ad de ef fb f1 f2 f3
    · exact chain3_of ax xb t1
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ad; exact ad.trans de; exact ad.trans (de.trans ef); exact ad.trans (de.trans (ef.trans fb))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact de; exact de.trans ef; exact de.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl|rfl); exact ax; exact ax.trans xb),
          card_cons (by simp only [Finset.mem_singleton]; rintro y rfl; exact xb), Finset.card_singleton]
  have cube : g 5 6 7 = true ∨ (g 5 6 7 = false ∧ g 2 3 4 = true ∧ g 3 5 6 = true) ∨
      (g 5 6 7 = false ∧ g 2 3 4 = true ∧ g 3 5 6 = false) ∨
      (g 5 6 7 = false ∧ g 2 3 4 = false ∧ g 10 12 13 = true ∧ g 11 12 13 = true) ∨
      (g 5 6 7 = false ∧ g 2 3 4 = false ∧ g 10 12 13 = true ∧ g 11 12 13 = false) ∨
      (g 5 6 7 = false ∧ g 2 3 4 = false ∧ g 10 12 13 = false ∧ g 1 3 4 = true) ∨
      (g 5 6 7 = false ∧ g 2 3 4 = false ∧ g 10 12 13 = false ∧ g 1 3 4 = false) := by
    cases g 5 6 7 <;> cases g 2 3 4 <;> cases g 3 5 6 <;> cases g 10 12 13 <;> cases g 11 12 13 <;>
      cases g 1 3 4 <;> decide
  rcases cube with x4 | ⟨x4, x5, x6⟩ | ⟨x4, x5, x6⟩ | ⟨x4, x5, x6, x7⟩ | ⟨x4, x5, x6, x7⟩ | ⟨x4, x5, x6, x7⟩ |
    ⟨x4, x5, x6, x7⟩
  · refine CC8a.refute (g := g) ?_ CC8a.blk 12 700 13 CC8a.ok
    apply CC8a.premise_sat (g := g) hp
    · intro r hr
      have v291 : CC8a.value g 291 = g 1 2 3 := CC8a.value_turn g 1 2 3
      have v837 : CC8a.value g 837 = g 3 4 5 := CC8a.value_turn g 3 4 5
      have v1383 : CC8a.value g 1383 = g 5 6 7 := CC8a.value_turn g 5 6 7
      have v1656 : CC8a.value g 1656 = g 6 7 8 := CC8a.value_turn g 6 7 8
      have v1657 : CC8a.value g 1657 = g 6 7 9 := CC8a.value_turn g 6 7 9
      have v1673 : CC8a.value g 1673 = g 6 8 9 := CC8a.value_turn g 6 8 9
      have v1929 : CC8a.value g 1929 = g 7 8 9 := CC8a.value_turn g 7 8 9
      have v1946 : CC8a.value g 1946 = g 7 9 10 := CC8a.value_turn g 7 9 10
      have v2748 : CC8a.value g 2748 = g 10 11 12 := CC8a.value_turn g 10 11 12
      have v3567 : CC8a.value g 3567 = g 13 14 15 := CC8a.value_turn g 13 14 15
      simp only [CC8a.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · revert x0
        simp only [CC8a.Sat, CC8a.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1656]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8a.Sat, CC8a.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1929]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8a.Sat, CC8a.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1657]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8a.Sat, CC8a.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1673]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8a.Sat, CC8a.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v837]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x1
        simp only [CC8a.Sat, CC8a.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2748]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x1
        simp only [CC8a.Sat, CC8a.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1946]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x2
        simp only [CC8a.Sat, CC8a.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v3567]
        cases g 13 14 15 <;> decide
      · revert x3
        simp only [CC8a.Sat, CC8a.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v291]
        cases g 1 2 3 <;> decide
      · revert x4
        simp only [CC8a.Sat, CC8a.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1383]
        cases g 5 6 7 <;> decide
    · exact hm5
    · exact hm6
    · exact hj44
    · exact hj53
  · refine CC8b.refute (g := g) ?_ CC8b.blk 21 700 22 CC8b.ok
    apply CC8b.premise_sat (g := g) hp
    · intro r hr
      have v291 : CC8b.value g 291 = g 1 2 3 := CC8b.value_turn g 1 2 3
      have v564 : CC8b.value g 564 = g 2 3 4 := CC8b.value_turn g 2 3 4
      have v837 : CC8b.value g 837 = g 3 4 5 := CC8b.value_turn g 3 4 5
      have v854 : CC8b.value g 854 = g 3 5 6 := CC8b.value_turn g 3 5 6
      have v1383 : CC8b.value g 1383 = g 5 6 7 := CC8b.value_turn g 5 6 7
      have v1656 : CC8b.value g 1656 = g 6 7 8 := CC8b.value_turn g 6 7 8
      have v1657 : CC8b.value g 1657 = g 6 7 9 := CC8b.value_turn g 6 7 9
      have v1673 : CC8b.value g 1673 = g 6 8 9 := CC8b.value_turn g 6 8 9
      have v1929 : CC8b.value g 1929 = g 7 8 9 := CC8b.value_turn g 7 8 9
      have v1946 : CC8b.value g 1946 = g 7 9 10 := CC8b.value_turn g 7 9 10
      have v2748 : CC8b.value g 2748 = g 10 11 12 := CC8b.value_turn g 10 11 12
      have v3567 : CC8b.value g 3567 = g 13 14 15 := CC8b.value_turn g 13 14 15
      simp only [CC8b.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · revert x0
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1656]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1929]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1657]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1673]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v837]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x1
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2748]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x1
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1946]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x2
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v3567]
        cases g 13 14 15 <;> decide
      · revert x3
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v291]
        cases g 1 2 3 <;> decide
      · revert x4
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1383]
        cases g 5 6 7 <;> decide
      · revert x5
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v564]
        cases g 2 3 4 <;> decide
      · revert x6
        simp only [CC8b.Sat, CC8b.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v854]
        cases g 3 5 6 <;> decide
    · exact hm5
    · exact hm6
    · exact hj44
    · exact hj53
  · refine CC8c.refute (g := g) ?_ CC8c.blk 17 700 18 CC8c.ok
    apply CC8c.premise_sat (g := g) hp
    · intro r hr
      have v291 : CC8c.value g 291 = g 1 2 3 := CC8c.value_turn g 1 2 3
      have v564 : CC8c.value g 564 = g 2 3 4 := CC8c.value_turn g 2 3 4
      have v837 : CC8c.value g 837 = g 3 4 5 := CC8c.value_turn g 3 4 5
      have v854 : CC8c.value g 854 = g 3 5 6 := CC8c.value_turn g 3 5 6
      have v1383 : CC8c.value g 1383 = g 5 6 7 := CC8c.value_turn g 5 6 7
      have v1656 : CC8c.value g 1656 = g 6 7 8 := CC8c.value_turn g 6 7 8
      have v1657 : CC8c.value g 1657 = g 6 7 9 := CC8c.value_turn g 6 7 9
      have v1673 : CC8c.value g 1673 = g 6 8 9 := CC8c.value_turn g 6 8 9
      have v1929 : CC8c.value g 1929 = g 7 8 9 := CC8c.value_turn g 7 8 9
      have v1946 : CC8c.value g 1946 = g 7 9 10 := CC8c.value_turn g 7 9 10
      have v2748 : CC8c.value g 2748 = g 10 11 12 := CC8c.value_turn g 10 11 12
      have v3567 : CC8c.value g 3567 = g 13 14 15 := CC8c.value_turn g 13 14 15
      simp only [CC8c.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · revert x0
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1656]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1929]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1657]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1673]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v837]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x1
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2748]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x1
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1946]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x2
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v3567]
        cases g 13 14 15 <;> decide
      · revert x3
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v291]
        cases g 1 2 3 <;> decide
      · revert x4
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1383]
        cases g 5 6 7 <;> decide
      · revert x5
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v564]
        cases g 2 3 4 <;> decide
      · revert x6
        simp only [CC8c.Sat, CC8c.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v854]
        cases g 3 5 6 <;> decide
    · exact hm5
    · exact hm6
    · exact hj44
    · exact hj53
  · refine CC8d.refute (g := g) ?_ CC8d.blk 14 700 15 CC8d.ok
    apply CC8d.premise_sat (g := g) hp
    · intro r hr
      have v291 : CC8d.value g 291 = g 1 2 3 := CC8d.value_turn g 1 2 3
      have v564 : CC8d.value g 564 = g 2 3 4 := CC8d.value_turn g 2 3 4
      have v837 : CC8d.value g 837 = g 3 4 5 := CC8d.value_turn g 3 4 5
      have v1383 : CC8d.value g 1383 = g 5 6 7 := CC8d.value_turn g 5 6 7
      have v1656 : CC8d.value g 1656 = g 6 7 8 := CC8d.value_turn g 6 7 8
      have v1657 : CC8d.value g 1657 = g 6 7 9 := CC8d.value_turn g 6 7 9
      have v1673 : CC8d.value g 1673 = g 6 8 9 := CC8d.value_turn g 6 8 9
      have v1929 : CC8d.value g 1929 = g 7 8 9 := CC8d.value_turn g 7 8 9
      have v1946 : CC8d.value g 1946 = g 7 9 10 := CC8d.value_turn g 7 9 10
      have v2748 : CC8d.value g 2748 = g 10 11 12 := CC8d.value_turn g 10 11 12
      have v2765 : CC8d.value g 2765 = g 10 12 13 := CC8d.value_turn g 10 12 13
      have v3021 : CC8d.value g 3021 = g 11 12 13 := CC8d.value_turn g 11 12 13
      have v3567 : CC8d.value g 3567 = g 13 14 15 := CC8d.value_turn g 13 14 15
      simp only [CC8d.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · revert x0
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1656]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1929]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1657]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1673]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v837]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x1
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2748]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x1
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1946]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x2
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v3567]
        cases g 13 14 15 <;> decide
      · revert x3
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v291]
        cases g 1 2 3 <;> decide
      · revert x4
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1383]
        cases g 5 6 7 <;> decide
      · revert x5
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v564]
        cases g 2 3 4 <;> decide
      · revert x6
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2765]
        cases g 10 12 13 <;> decide
      · revert x7
        simp only [CC8d.Sat, CC8d.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v3021]
        cases g 11 12 13 <;> decide
    · exact hm5
    · exact hm6
    · exact hj44
    · exact hj53
  · refine CC8e.refute (g := g) ?_ CC8e.blk 17 700 18 CC8e.ok
    apply CC8e.premise_sat (g := g) hp
    · intro r hr
      have v291 : CC8e.value g 291 = g 1 2 3 := CC8e.value_turn g 1 2 3
      have v564 : CC8e.value g 564 = g 2 3 4 := CC8e.value_turn g 2 3 4
      have v837 : CC8e.value g 837 = g 3 4 5 := CC8e.value_turn g 3 4 5
      have v1383 : CC8e.value g 1383 = g 5 6 7 := CC8e.value_turn g 5 6 7
      have v1656 : CC8e.value g 1656 = g 6 7 8 := CC8e.value_turn g 6 7 8
      have v1657 : CC8e.value g 1657 = g 6 7 9 := CC8e.value_turn g 6 7 9
      have v1673 : CC8e.value g 1673 = g 6 8 9 := CC8e.value_turn g 6 8 9
      have v1929 : CC8e.value g 1929 = g 7 8 9 := CC8e.value_turn g 7 8 9
      have v1946 : CC8e.value g 1946 = g 7 9 10 := CC8e.value_turn g 7 9 10
      have v2748 : CC8e.value g 2748 = g 10 11 12 := CC8e.value_turn g 10 11 12
      have v2765 : CC8e.value g 2765 = g 10 12 13 := CC8e.value_turn g 10 12 13
      have v3021 : CC8e.value g 3021 = g 11 12 13 := CC8e.value_turn g 11 12 13
      have v3567 : CC8e.value g 3567 = g 13 14 15 := CC8e.value_turn g 13 14 15
      simp only [CC8e.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · revert x0
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1656]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1929]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1657]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1673]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v837]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x1
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2748]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x1
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1946]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x2
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v3567]
        cases g 13 14 15 <;> decide
      · revert x3
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v291]
        cases g 1 2 3 <;> decide
      · revert x4
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1383]
        cases g 5 6 7 <;> decide
      · revert x5
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v564]
        cases g 2 3 4 <;> decide
      · revert x6
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2765]
        cases g 10 12 13 <;> decide
      · revert x7
        simp only [CC8e.Sat, CC8e.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v3021]
        cases g 11 12 13 <;> decide
    · exact hm5
    · exact hm6
    · exact hj44
    · exact hj53
  · refine CC8f.refute (g := g) ?_ CC8f.blk 8 700 9 CC8f.ok
    apply CC8f.premise_sat (g := g) hp
    · intro r hr
      have v291 : CC8f.value g 291 = g 1 2 3 := CC8f.value_turn g 1 2 3
      have v308 : CC8f.value g 308 = g 1 3 4 := CC8f.value_turn g 1 3 4
      have v564 : CC8f.value g 564 = g 2 3 4 := CC8f.value_turn g 2 3 4
      have v837 : CC8f.value g 837 = g 3 4 5 := CC8f.value_turn g 3 4 5
      have v1383 : CC8f.value g 1383 = g 5 6 7 := CC8f.value_turn g 5 6 7
      have v1656 : CC8f.value g 1656 = g 6 7 8 := CC8f.value_turn g 6 7 8
      have v1657 : CC8f.value g 1657 = g 6 7 9 := CC8f.value_turn g 6 7 9
      have v1673 : CC8f.value g 1673 = g 6 8 9 := CC8f.value_turn g 6 8 9
      have v1929 : CC8f.value g 1929 = g 7 8 9 := CC8f.value_turn g 7 8 9
      have v1946 : CC8f.value g 1946 = g 7 9 10 := CC8f.value_turn g 7 9 10
      have v2748 : CC8f.value g 2748 = g 10 11 12 := CC8f.value_turn g 10 11 12
      have v2765 : CC8f.value g 2765 = g 10 12 13 := CC8f.value_turn g 10 12 13
      have v3567 : CC8f.value g 3567 = g 13 14 15 := CC8f.value_turn g 13 14 15
      simp only [CC8f.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · revert x0
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1656]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1929]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1657]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1673]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v837]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x1
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2748]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x1
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1946]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x2
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v3567]
        cases g 13 14 15 <;> decide
      · revert x3
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v291]
        cases g 1 2 3 <;> decide
      · revert x4
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1383]
        cases g 5 6 7 <;> decide
      · revert x5
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v564]
        cases g 2 3 4 <;> decide
      · revert x6
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2765]
        cases g 10 12 13 <;> decide
      · revert x7
        simp only [CC8f.Sat, CC8f.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v308]
        cases g 1 3 4 <;> decide
    · exact hm5
    · exact hm6
    · exact hj44
    · exact hj53
  · refine CC8g.refute (g := g) ?_ CC8g.blk 19 700 20 CC8g.ok
    apply CC8g.premise_sat (g := g) hp
    · intro r hr
      have v291 : CC8g.value g 291 = g 1 2 3 := CC8g.value_turn g 1 2 3
      have v308 : CC8g.value g 308 = g 1 3 4 := CC8g.value_turn g 1 3 4
      have v564 : CC8g.value g 564 = g 2 3 4 := CC8g.value_turn g 2 3 4
      have v837 : CC8g.value g 837 = g 3 4 5 := CC8g.value_turn g 3 4 5
      have v1383 : CC8g.value g 1383 = g 5 6 7 := CC8g.value_turn g 5 6 7
      have v1656 : CC8g.value g 1656 = g 6 7 8 := CC8g.value_turn g 6 7 8
      have v1657 : CC8g.value g 1657 = g 6 7 9 := CC8g.value_turn g 6 7 9
      have v1673 : CC8g.value g 1673 = g 6 8 9 := CC8g.value_turn g 6 8 9
      have v1929 : CC8g.value g 1929 = g 7 8 9 := CC8g.value_turn g 7 8 9
      have v1946 : CC8g.value g 1946 = g 7 9 10 := CC8g.value_turn g 7 9 10
      have v2748 : CC8g.value g 2748 = g 10 11 12 := CC8g.value_turn g 10 11 12
      have v2765 : CC8g.value g 2765 = g 10 12 13 := CC8g.value_turn g 10 12 13
      have v3567 : CC8g.value g 3567 = g 13 14 15 := CC8g.value_turn g 13 14 15
      simp only [CC8g.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · revert x0
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1656]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1929]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1657]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1673]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x0
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v837]
        cases g 6 7 8 <;> cases g 7 8 9 <;> cases g 6 7 9 <;> cases g 6 8 9 <;> cases g 3 4 5 <;> decide
      · revert x1
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2748]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x1
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1946]
        cases g 10 11 12 <;> cases g 7 9 10 <;> decide
      · revert x2
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v3567]
        cases g 13 14 15 <;> decide
      · revert x3
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v291]
        cases g 1 2 3 <;> decide
      · revert x4
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1383]
        cases g 5 6 7 <;> decide
      · revert x5
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v564]
        cases g 2 3 4 <;> decide
      · revert x6
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2765]
        cases g 10 12 13 <;> decide
      · revert x7
        simp only [CC8g.Sat, CC8g.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v308]
        cases g 1 3 4 <;> decide
    · exact hm5
    · exact hm6
    · exact hj44
    · exact hj53
