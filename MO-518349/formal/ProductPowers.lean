import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Product powers and bipartiteness (MathOverflow 518349)

A loopless factor over a prime power has a rectangular relation. The
Chinese remainder theorem allows its colouring to be pulled back.
-/
namespace ProductPowers

variable {N p e : ℕ}

def Rel (k : ℕ) (t u v : ZMod N) : Prop := u ^ k * v ^ k = t

def Colourable {V : Type} (J : V → V → Prop) : Prop :=
  ∃ colour : V → Bool, ∀ a b, J a b → colour a ≠ colour b

/-- On a loopless symmetric rectangular relation, the neighbour set and
the two-step neighbour set switch roles as one crosses any edge. -/
theorem rectangular_colour {V : Type} (J : V → V → Prop)
    (symm : ∀ a b, J a b → J b a) (irr : ∀ a, ¬ J a a)
    (rect : ∀ a b c d, J a b → J c b → J c d → J a d) : Colourable J := by
  classical
  let O : V → Set V := fun x => {z | J x z}
  let E : V → Set V := fun x => {z | ∃ y, J x y ∧ J y z}
  have swap (a b : V) (h : J a b) : E a = O b := by
    ext z
    exact ⟨fun ⟨y, g, w⟩ => rect b a y z (symm _ _ h) (symm _ _ g) w,
      fun w => ⟨b, h, w⟩⟩
  refine ⟨fun a => decide (WellOrderingRel (O a) (E a)), ?_⟩
  intro a b h he
  have hne : O a ≠ O b := by
    intro eq
    have hb : b ∈ O a := h
    rw [eq] at hb
    exact irr b hb
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    swap a b h, swap b a (symm a b h)] at he
  rcases trichotomous (r := WellOrderingRel) (O a) (O b) with hl | heq | hr
  · exact asymm hl (he.mp hl)
  · exact hne heq
  · exact asymm hr (he.mpr hr)

/-- Divisors of a prime power are totally ordered by divisibility. -/
private theorem cross (hp : p.Prime) {a b c d : ℕ} (h : p^e ∣ a*b) (g : p^e ∣ c*d) :
    p^e ∣ a*d ∨ p^e ∣ c*b := by
  obtain ⟨i,j,hi,hj,ij⟩ := Nat.dvd_mul.mp h
  obtain ⟨s,t,hs,ht,st⟩ := Nat.dvd_mul.mp g
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp (m := e)).mp (show i ∣ p^e from ⟨j,ij.symm⟩)
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow hp (m := e)).mp (show s ∣ p^e from ⟨t,st.symm⟩)
  rcases le_total r l with hrl | hlr
  · have his : i ∣ s := by rw [hr,hl]; exact Nat.pow_dvd_pow _ hrl
    exact Or.inr (ij ▸ mul_dvd_mul (his.trans hs) hj)
  · have hsi : s ∣ i := by rw [hr,hl]; exact Nat.pow_dvd_pow _ hlr
    exact Or.inl (st ▸ mul_dvd_mul (hsi.trans hi) ht)

private theorem zero_iff [NeZero N] (a b : ZMod N) : a*b = 0 ↔ N ∣ a.val*b.val := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem rectangle (hp : p.Prime) {a b c d t : ZMod (p^e)} (ht : t ≠ 0)
    (hab : a*b = t) (hcb : c*b = t) (hcd : c*d = t) : a*d = t := by
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h : (a-c)*b = 0 := by rw [sub_mul, hab, hcb, sub_self]
  have g : c*(d-b) = 0 := by rw [mul_sub, hcd, hcb, sub_self]
  have hcross := cross hp ((zero_iff _ _).mp h) ((zero_iff _ _).mp g)
  have z : (a-c)*(d-b) = 0 :=
    (zero_iff _ _).mpr (hcross.resolve_right fun bad => ht (hcb.symm.trans ((zero_iff _ _).mpr bad)))
  calc
    _ = (a-c)*(d-b) + a*b + c*d - c*b := by ring
    _ = t := by rw [z, hab, hcd, hcb]; ring

theorem local_colour (hp : p.Prime) (k : ℕ) (t : ZMod (p^e))
    (irr : ∀ a, ¬ Rel k t a a) : Colourable (Rel k t) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨fun _ => false, fun a b h => False.elim (irr a ?_)⟩
    simpa only [Rel, pow_zero] using h
  have ht : t ≠ 0 := by
    intro he
    exact irr 0 (by simp [Rel, zero_pow hk, he])
  refine rectangular_colour _ ?_ irr ?_
  · intro a b h
    simpa only [Rel, mul_comm (b^k) (a^k)] using h
  · intro a b c d ab cb cd
    exact rectangle hp ht ab cb cd

private theorem pullback {m : ℕ} (f : ZMod N →+* ZMod m) {k : ℕ} {t : ZMod N}
    (h : Colourable (Rel k (f t))) : Colourable (Rel k t) := by
  obtain ⟨col, hc⟩ := h
  refine ⟨fun u => col (f u), fun u v huv => hc _ _ ?_⟩
  simpa only [Rel, map_mul, map_pow] using congrArg f (show u^k * v^k = t from huv)

/-- Either a loop or a Boolean colouring exists, for every positive modulus. -/
theorem alternative (k N : ℕ) (hn : N ≠ 0) (t : ZMod N) :
    (∃ u, Rel k t u u) ∨ Colourable (Rel k t) := by
  induction N using Nat.recOnPrimeCoprime with
  | zero => exact False.elim (hn rfl)
  | prime_pow p e hp =>
    by_cases h : ∃ u, Rel k t u u
    · exact Or.inl h
    · exact Or.inr (local_colour hp k t (fun u hu => h ⟨u,hu⟩))
  | coprime m n hm hn' hcop im inn =>
    let f := ZMod.chineseRemainder hcop
    let L := (RingHom.fst (ZMod m) (ZMod n)).comp f.toRingHom
    let R := (RingHom.snd (ZMod m) (ZMod n)).comp f.toRingHom
    rcases im (by omega) (L t) with ⟨x,hx⟩ | col
    · rcases inn (by omega) (R t) with ⟨y,hy⟩ | col
      · left
        use f.symm (x,y)
        apply f.injective
        rw [map_mul, map_pow, f.apply_symm_apply]
        exact Prod.ext hx hy
      · exact Or.inr (pullback R col)
    · exact Or.inr (pullback L col)

def Original (D D₂ : ℕ) (A u v : ZMod N) : Prop :=
  ∃ w : ZMod N, (u*v)^D - w = 0 ∧ w^D₂ + A = 0

theorem eliminate (D D₂ : ℕ) (A : ZMod N) : Original D D₂ A = Rel (D*D₂) (-A) := by
  funext u v
  apply propext
  unfold Original Rel
  rw [← mul_pow, pow_mul, eq_neg_iff_add_eq_zero]
  constructor
  · rintro ⟨w,h,hw⟩
    rwa [sub_eq_zero.mp h]
  · intro h
    exact ⟨_, sub_self _, h⟩

theorem main (N D D₂ A : ℕ) (hn : N ≠ 0)
    (irr : ∀ u, ¬ Original D D₂ (A : ZMod N) u u) :
    Colourable (Original D D₂ (A : ZMod N)) := by
  rw [eliminate] at irr ⊢
  exact (alternative _ N hn _).resolve_left (fun ⟨u,h⟩ => irr u h)

#print axioms main

end ProductPowers
