import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Binomial graphs on Z/NZ (MathOverflow 518368)

A term is a product of variables and constants, including zero. Repeated
multiplication encodes powers. An equation of two terms is a binomial.
The graph property is stated using odd closed walks, allowing repetitions.
-/

namespace BinomialGraphs

variable {N k : ℕ}

/-- Two visible variables and k hidden variables. -/
inductive Term (N k : ℕ) where
  | u | v | aux (i : Fin k) | const (r : ZMod N)
  | mul (s t : Term N k)

def Term.eval (a b : ZMod N) (y : Fin k → ZMod N) : Term N k → ZMod N
  | .u => a
  | .v => b
  | .aux i => y i
  | .const r => r
  | .mul s t => s.eval a b y * t.eval a b y

abbrev System (N k : ℕ) := List (Term N k × Term N k)

def Edge (S : System N k) (a b : ZMod N) : Prop :=
  ∃ y : Fin k → ZMod N, ∀ e ∈ S, e.1.eval a b y = e.2.eval a b y

/-- All walks with 1,3,5,... edges, by prepending two edges at a time. -/
inductive OddWalk {V : Type} (J : V → V → Prop) : V → V → Prop
  | one {a b} : J a b → OddWalk J a b
  | step {a b c d} : J a b → J b c → OddWalk J c d → OddWalk J a d

def Good {V : Type} (J : V → V → Prop) : Prop :=
  (∀ a b, J a b → J b a) ∧ (∀ a, ¬ J a a) ∧ ∃ a, OddWalk J a a

/-! ## Squarefree moduli -/

private theorem reduce_zero [NeZero N] (hs : Squarefree N) (x : ZMod N)
    (h : ∀ p : ℕ, ∀ d : p ∣ N, p.Prime → ZMod.castHom d (ZMod p) x = 0) :
    x = 0 := by
  by_cases hx : x.val = 0
  · rw [← ZMod.natCast_zmod_val x, hx, Nat.cast_zero]
  rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
  conv => lhs; rw [← Nat.prod_primeFactors_of_squarefree hs]
  rw [Nat.prod_primeFactors_dvd_iff hx]
  intro p hp
  obtain ⟨hp', d, _⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨hp', ?_, hx⟩
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom d (ZMod p)),
    ZMod.natCast_zmod_val]
  exact h p d hp'

private theorem period [NeZero N] (hs : Squarefree N) (x : ZMod N) :
    x ^ N.factorial * x = x := by
  apply sub_eq_zero.mp
  apply reduce_zero hs
  intro p d hp
  let _ : Fact p.Prime := ⟨hp⟩
  rw [map_sub, map_mul, map_pow, sub_eq_zero]
  let z := ZMod.castHom d (ZMod p) x
  change z ^ N.factorial * z = z
  by_cases hz : z = 0
  · rw [hz, mul_zero]
  have hle := Nat.le_of_dvd (NeZero.pos N) d
  have hgt := hp.one_lt
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (m := p - 1) (n := N) (by omega) (by omega)
  rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul]

/-- Combine three directed edges with powers of a cancelling pair. -/
private def combine (x y z w : ZMod N) :=
  x * y * z * (x * w) ^ (N.factorial - 1)

private theorem fixed [NeZero N] (hs : Squarefree N) (x : ZMod N) :
    combine x x x x = x := by
  have h := Nat.factorial_pos N
  unfold combine
  calc
    _ = (x * x) ^ (N.factorial - 1 + 1) * x := by rw [pow_succ]; ring
    _ = x := by
      rw [Nat.sub_add_cancel h, mul_pow, mul_assoc, period hs, period hs]

private theorem eval_combine [NeZero N] (hs : Squarefree N) (s : Term N k)
    (a b c d e f g h : ZMod N) (i j l m : Fin k → ZMod N) :
    s.eval (combine a c e g) (combine b d f h) (fun r => combine (i r) (j r) (l r) (m r)) =
    combine (s.eval a b i) (s.eval c d j) (s.eval e f l) (s.eval g h m) := by
  induction s with
  | const x => exact (fixed hs x).symm
  | mul s t ihs iht =>
    simp only [Term.eval, ihs, iht]
    simp only [combine, mul_pow]
    ring
  | _ => rfl

private theorem combine_edges [NeZero N] (hs : Squarefree N) {S : System N k}
    {a b c d e f g h : ZMod N} (ab : Edge S a b) (cd : Edge S c d)
    (ef : Edge S e f) (gh : Edge S g h) : Edge S (combine a c e g) (combine b d f h) := by
  obtain ⟨i, hi⟩ := ab
  obtain ⟨j, hj⟩ := cd
  obtain ⟨l, hl⟩ := ef
  obtain ⟨m, hm⟩ := gh
  refine ⟨fun r => combine (i r) (j r) (l r) (m r), ?_⟩
  intro q hq
  rw [eval_combine hs, eval_combine hs, hi q hq, hj q hq, hl q hq, hm q hq]

/-- Compress an odd walk to an edge, multiplying both ends by the same scalar.
No cancellation by a possibly zero scalar is needed. -/
theorem compress [NeZero N] (hs : Squarefree N) {S : System N k}
    (symm : ∀ a b, Edge S a b → Edge S b a)
    {a b : ZMod N} (w : OddWalk (Edge S) a b) : ∃ t, Edge S (a * t) (b * t) := by
  induction w with
  | one h => exact ⟨1, by simpa using h⟩
  | @step a b c d ab bc _ ih =>
    obtain ⟨t, ht⟩ := ih
    have hh := combine_edges hs ab bc ht (symm a b ab)
    use b * c * t * (a * b) ^ (N.factorial - 1)
    convert hh using 1 <;> unfold combine <;> ring

theorem squarefree_obstruction [NeZero N] (hs : Squarefree N) (S : System N k) :
    ¬ Good (Edge S) := by
  rintro ⟨symm, irr, a, w⟩
  obtain ⟨t, ht⟩ := compress hs symm w
  exact irr _ ht

/-! ## A uniform two-equation system for every p² dividing N -/

/-- The equations are u v w = p and b (u v)² u = -b (u v)² v. -/
def triangleSystem (N p b : ℕ) : System N 1 :=
  let t : Term N 1 := .mul .u .v
  let s : Term N 1 := .mul t t
  [(.mul t (.aux 0), .const p),
   (.mul (.mul (.const b) s) .u, .mul (.mul (.const (-(b : ZMod N))) s) .v)]

def TriangleRel (p b : ℕ) (u v : ZMod N) : Prop :=
  (∃ w, u * v * w = (p : ZMod N)) ∧ (b : ZMod N) * (u * v)^2 * (u + v) = 0

theorem triangle_iff {p b : ℕ} (u v : ZMod N) :
    Edge (triangleSystem N p b) u v ↔ TriangleRel p b u v := by
  simp only [Edge, triangleSystem, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, Term.eval, TriangleRel, pow_two, mul_add, ← eq_neg_iff_add_eq_zero,
    neg_mul]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨⟨y 0, hy⟩, h⟩
  · rintro ⟨⟨w, hw⟩, h⟩
    exact ⟨fun _ => w, hw, h⟩

private theorem no_loop [NeZero N] {p b : ℕ} (hp : p.Prime) (hn : N = b * (p * p))
    (u : ZMod N) : ¬ TriangleRel p b u u := by
  rintro ⟨⟨w, hw⟩, h⟩
  have hb : 0 < b := Nat.pos_of_ne_zero fun hz => NeZero.ne N (by rw [hn, hz, zero_mul])
  have hh : p * p ∣ N := hn.symm ▸ dvd_mul_left _ _
  have hu : ¬ p ∣ u.val := by
    intro he
    have hw' : u.val * u.val * w.val ≡ p [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hw
    have hd : p * p ∣ p :=
      (hw'.dvd_iff hh).mp (dvd_mul_of_dvd_left (mul_dvd_mul he he) _)
    exact hp.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa using hd : p*p ∣ p*1))
  have hd : N ∣ b * (2 * u.val ^ 5) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_mul, Nat.cast_two, Nat.cast_pow,
      ZMod.natCast_zmod_val]
    convert h using 1
    ring
  conv at hd => lhs; rw [hn]
  have hc := ((hp.coprime_iff_not_dvd.mpr hu).pow_left 2).pow_right 5
  have h2 : p * p ∣ 2 := by
    rw [← pow_two]
    exact hc.dvd_of_dvd_mul_right (by rw [pow_two]; exact Nat.dvd_of_mul_dvd_mul_left hb hd)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
  have hge := Nat.mul_le_mul hp.two_le hp.two_le
  omega

theorem triangle_good [NeZero N] {p b : ℕ} (hp : p.Prime) (hn : N = b * (p * p)) :
    Good (Edge (triangleSystem N p b)) := by
  have hz : (b : ZMod N) * ((p : ZMod N) * p) = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← hn, ZMod.natCast_self]
  refine ⟨?_, ?_, 1, OddWalk.step (b := -1) (c := (p : ZMod N)) ?_ ?_ (OddWalk.one ?_)⟩
  · intro u v
    rw [triangle_iff, triangle_iff, TriangleRel, TriangleRel, mul_comm v u, add_comm v u]
    exact id
  · intro u
    rw [triangle_iff]
    exact no_loop hp hn u
  · rw [triangle_iff]
    exact ⟨⟨-(p : ZMod N), by ring⟩, by ring⟩
  · rw [triangle_iff]
    exact ⟨⟨-1, by ring⟩, by rw [neg_mul, one_mul, neg_sq, pow_two, hz, zero_mul]⟩
  · rw [triangle_iff]
    exact ⟨⟨1, by ring⟩, by simp only [mul_one, pow_two, hz, zero_mul]⟩

/-- Main classification. The forward direction covers every finite number
of witnesses and equations. The reverse direction needs just one witness. -/
theorem classification (N : ℕ) [NeZero N] :
    (∃ k, ∃ S : System N k, Good (Edge S)) ↔ ¬ Squarefree N := by
  constructor
  · rintro ⟨k, S, h⟩ hs
    exact squarefree_obstruction hs S h
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro h
    by_contra hnone
    apply h
    intro p hp hd
    obtain ⟨b, hb⟩ := hd
    exact hnone ⟨1, triangleSystem N p b, triangle_good hp (hb.trans (mul_comm _ _))⟩

/-! ## The two-colouring formulation -/

def TwoColourable {V : Type} (J : V → V → Prop) : Prop :=
  ∃ colour : V → Bool, ∀ a b, J a b → colour a ≠ colour b

/-- Across an edge the odd and positive even reachability sets swap.
Order these two sets to choose a colour. Isolated vertices need no special case. -/
theorem twoColourable_iff {V : Type} (J : V → V → Prop) (symm : ∀ x y, J x y → J y x) :
    TwoColourable J ↔ ¬ ∃ x, OddWalk J x x := by
  classical
  constructor
  · rintro ⟨f, hf⟩ ⟨x, w⟩
    have opp : ∀ {a b}, OddWalk J a b → f a ≠ f b := by
      intro a b t
      induction t with
      | one h => exact hf _ _ h
      | step h g _ ih =>
        rw [Bool.eq_not_of_ne (hf _ _ h), Bool.eq_not_of_ne (hf _ _ g), Bool.not_not]
        exact ih
    exact opp w rfl
  · intro no
    let O : V → Set V := fun x => {z | OddWalk J x z}
    let E : V → Set V := fun x => {z | ∃ y, J x y ∧ OddWalk J y z}
    have swap (a b : V) (h : J a b) : E a = O b := by
      ext z
      exact ⟨fun ⟨_, g, w⟩ => OddWalk.step (symm _ _ h) g w, fun w => ⟨b, h, w⟩⟩
    refine ⟨fun a => decide (WellOrderingRel (O a) (E a)), ?_⟩
    intro a b h he
    have hne : O a ≠ O b := by
      intro eq
      have hb : b ∈ O a := OddWalk.one h
      rw [eq] at hb
      exact no ⟨b, hb⟩
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
      swap a b h, swap b a (symm a b h)] at he
    rcases trichotomous (r := WellOrderingRel) (O a) (O b) with hl | heq | hr
    · exact asymm hl (he.mp hl)
    · exact hne heq
    · exact asymm hr (he.mpr hr)

/-- The original question with bipartiteness stated as a Boolean colouring. -/
theorem main (N : ℕ) [NeZero N] :
    (∃ k, ∃ S : System N k, (∀ u v, Edge S u v → Edge S v u) ∧
      (∀ u, ¬ Edge S u u) ∧ ¬ TwoColourable (Edge S)) ↔ ¬ Squarefree N := by
  rw [← classification]
  constructor
  · rintro ⟨k, S, symm, irr, h⟩
    rw [twoColourable_iff _ symm, not_not] at h
    exact ⟨k, S, symm, irr, h⟩
  · rintro ⟨k, S, symm, irr, h⟩
    exact ⟨k, S, symm, irr, fun col => (twoColourable_iff _ symm).mp col h⟩

#print axioms main

end BinomialGraphs
