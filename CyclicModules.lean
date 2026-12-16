import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Cyclic modules over a fixed metabelian group

The group is the restricted wreath product of two copies of the integers.
The main declarations are `Five.embedding_theorem` and `Five.realization_iff`.
The last section proves that the construction preserves and reflects
isomorphisms of finite powers. Search for `Five.transfer_type` at the end
to see precisely where an external ring of prescribed module type enters.

Lean 4.19.0 and Mathlib v4.19.0.
-/

/-!
# Recording a word in five-site blocks

A tape stores distance from an endpoint, measured in blocks from right to left.
At each block zero is blank. The letters 1,...,5 count from the right, so the
offset i in the note has letter 5-i. Reduction is a function, with no quotient
or presentation left to verify.
-/

noncomputable section
namespace Five
open Finsupp
universe u v

abbrev Tape := ℕ →₀ Fin 6
abbrev Index := ℤ × {s : Tape // s 0 = 0}
abbrev Space (W : Type u) [AddCommGroup W] := Index →₀ W
abbrev Ops (W : Type u) [AddCommGroup W] := Fin 6 → AddMonoid.End W

def depth (s : Tape) : ℕ := s.support.sup Nat.succ

lemma depth_le (s : Tape) (n : ℕ) : depth s ≤ n ↔ ∀ k, n ≤ k → s k = 0 := by
  simp only [depth, Finset.sup_le_iff, mem_support_iff]
  constructor
  · intro h k hk
    by_contra hn
    have hx := h k hn
    omega
  · intro h k hk
    by_contra hn
    exact hk (h k (by omega))

def tail (s : Tape) : Tape := comapDomain Nat.succ s Nat.succ_injective.injOn

@[simp] lemma tail_get (s : Tape) (k : ℕ) : tail s k = s (k+1) := rfl

lemma shorter (s : Tape) (h : s ≠ 0) : depth (tail s) < depth s := by
  have H := (depth_le s (depth s)).mp le_rfl
  have p : depth s ≠ 0 := by
    intro e
    apply h
    apply Finsupp.ext
    intro k
    exact H k (by omega)
  have : depth (tail s) ≤ depth s - 1 := by
    rw [depth_le]
    intro k hk
    exact H (k+1) (by omega)
  omega

lemma different {s : Tape} (h : s 0 ≠ 0) : s ≠ 0 := by
  rintro rfl
  exact h rfl

@[simp] lemma tail_zero : tail 0 = 0 := by ext; rfl

lemma tail_put (s : Tape) (k : ℕ) (c : Fin 6) :
    tail (s.update (k+1) c) = (tail s).update k c := by
  ext a
  simp [Function.update_apply]

lemma tail_put_zero (s : Tape) (c : Fin 6) :
    tail (s.update 0 c) = tail s := by
  ext a
  simp

def block (q j : ℤ) := (q - 1 - j).toNat / 5
def letter (q j : ℤ) : Fin 6 :=
  ⟨(q - 1 - j).toNat % 5 + 1, by omega⟩

lemma occupied (q j : ℤ) : letter q j ≠ 0 := by
  simp only [letter, ne_eq, Fin.ext_iff, Fin.val_zero]
  omega

variable {W : Type u} [AddCommGroup W] {Y : Type v} [AddCommGroup Y]

lemma onCells {A C : Space W →+ Y}
    (h : ∀ (q : ℤ) (s : Tape) (hs : s 0 = 0) (w : W),
      A (single (q, ⟨s, hs⟩) w) = C (single (q, ⟨s, hs⟩) w)) :
    A = C := by
  apply Finsupp.addHom_ext
  rintro ⟨q, s, hs⟩ w
  exact h q s hs w

def readWord (B : Ops W) (q : ℤ) (s : Tape) : W →+ Space W :=
  if h : s 0 = 0 then singleAddHom (q, ⟨s, h⟩)
  else (readWord B (q-5) (tail s)).comp (B (s 0))
termination_by depth s
decreasing_by exact shorter s (different h)

lemma blank (B : Ops W) (q : ℤ) (s : Tape) (h : s 0 = 0) (w : W) :
    readWord B q s w = single (q, ⟨s, h⟩) w := by
  rw [readWord, dif_pos h]
  rfl

lemma pop (B : Ops W) (q : ℤ) (s : Tape) (h : s 0 ≠ 0) (w : W) :
    readWord B q s w = readWord B (q-5) (tail s) (B (s 0) w) := by
  rw [readWord, dif_neg h]
  rfl

def shift (n : ℤ) : AddMonoid.End (Space W) :=
  liftAddHom fun p => singleAddHom (n + p.1, p.2)

@[simp] lemma shift_cell (n : ℤ) (p : Index) (w : W) :
    shift n (single p w) = single (n+p.1, p.2) w := by
  rw [shift, liftAddHom_apply_single]
  rfl

def ins (B : Ops W) (j : ℤ) : AddMonoid.End (Space W) :=
  liftAddHom fun p =>
    if j < p.1 ∧ p.2.val (block p.1 j) = 0 then
      readWord B p.1 (p.2.val.update (block p.1 j) (letter p.1 j))
    else 0

lemma shift_read (B : Ops W) (n q : ℤ) (s : Tape) (w : W) :
    shift n (readWord B q s w) = readWord B (n+q) s w := by
  by_cases h : s 0 = 0
  · rw [blank B q s h, shift_cell, blank B _ s h]
  · rw [pop B q s h, pop B (n+q) s h, shift_read B n (q-5) (tail s)]
    rw [show n + (q-5) = n + q - 5 by omega]
termination_by depth s
decreasing_by exact shorter s (different h)

lemma ins_read (B : Ops W) (j q : ℤ) (s : Tape) (w : W) :
    ins B j (readWord B q s w) =
    if j < q ∧ s (block q j) = 0 then
      readWord B q (s.update (block q j) (letter q j)) w else 0 := by
  by_cases h : s 0 = 0
  · rw [blank B q s h]
    rw [ins, liftAddHom_apply_single]
    dsimp only
    split <;> rfl
  rw [pop B q s h, ins_read B j (q-5) (tail s)]
  by_cases hj : j < q-5
  · have bk : block q j = block (q-5) j + 1 := by unfold block; omega
    have ck : letter q j = letter (q-5) j := by
      apply Fin.ext
      simp only [letter]
      omega
    have z : (s.update (block (q-5) j + 1) (letter (q-5) j)) 0 = s 0 := by simp
    rw [bk, ck, tail_get]
    simp only [hj, show j < q by omega, true_and]
    split
    · rw [pop B q _ (show (s.update (block (q-5) j + 1) (letter (q-5) j)) 0 ≠ 0 by rw [z]; exact h),
        z, tail_put]
    · rfl
  · have bk : block q j = 0 := by unfold block; omega
    simp [hj, bk, h]
termination_by depth s
decreasing_by exact shorter s (different h)

lemma ins_cell (B : Ops W) (j q : ℤ) (s : Tape) (hs : s 0 = 0) (w : W) :
    ins B j (single (q, ⟨s, hs⟩) w) =
    if j < q ∧ s (block q j) = 0 then
      readWord B q (s.update (block q j) (letter q j)) w else 0 := by
  rw [← blank B q s hs, ins_read]

lemma emul (A B : AddMonoid.End W) (x : W) : (A * B) x = A (B x) := rfl

lemma shift_add (m n : ℤ) :
    shift (m+n) = (shift m * shift n : AddMonoid.End (Space W)) := by
  apply onCells
  intro q s h w
  rw [emul, shift_cell, shift_cell, shift_cell]
  simp [add_assoc]

@[simp] lemma shift_zero : shift 0 = (1 : AddMonoid.End (Space W)) := by
  apply onCells
  intro q s h w
  rw [shift_cell, zero_add]
  rfl

lemma shift_ins (B : Ops W) (m j : ℤ) :
    shift m * ins B j = ins B (m+j) * shift m := by
  apply onCells
  intro q s hs w
  have bk : block (m+q) (m+j) = block q j := by unfold block; congr 2; omega
  have ck : letter (m+q) (m+j) = letter q j := by
    apply Fin.ext
    simp only [letter]
    rw [show m+q-1-(m+j)=q-1-j by omega]
  rw [emul, emul, shift_cell, ins_cell, ins_cell, bk, ck]
  simp only [add_lt_add_iff_left, add_lt_add_iff_right]
  split
  · exact shift_read _ _ _ _ _
  · exact map_zero _

lemma ins_same (B : Ops W) (q i j : ℤ) (s : Tape) (hs : s 0 = 0) (w : W)
    (h : block q j = block q i) :
    ins B i (ins B j (single (q, ⟨s, hs⟩) w)) = 0 := by
  rw [ins_cell]
  split
  · rw [ins_read]
    simp [h, occupied]
  · exact map_zero _

lemma ins_square (B : Ops W) (i : ℤ) : ins B i * ins B i = 0 := by
  apply onCells
  exact fun q s hs w => ins_same B q i i s hs w rfl

lemma ins_comm (B : Ops W) (i j : ℤ) : ins B i * ins B j = ins B j * ins B i := by
  apply onCells
  intro q s hs w
  rw [emul, emul]
  by_cases h : block q j = block q i
  · rw [ins_same B q i j s hs w h, ins_same B q j i s hs w h.symm]
  rw [ins_cell, ins_cell]
  have hh : block q j ≠ block q i := h
  by_cases u : j < q ∧ s (block q j) = 0
  · rw [if_pos u, ins_read]
    simp only [coe_update, Function.update_of_ne hh.symm]
    by_cases v : i < q ∧ s (block q i) = 0
    · rw [if_pos v, if_pos v, ins_read]
      simp only [coe_update, Function.update_of_ne hh, if_pos u]
      rw [update_comm s hh]
    · rw [if_neg v, if_neg v, map_zero]
  · rw [if_neg u, map_zero]
    split
    · rw [ins_read]
      simp only [coe_update, Function.update_of_ne hh, if_neg u]
    · rw [map_zero]

end Five
end

/-! # The two simultaneous fixed point equations -/

noncomputable section
namespace Five
open Finsupp
universe u v
variable {W : Type u} [AddCommGroup W]

def root : Index := (0, ⟨0, rfl⟩)
def seed : W →+ Space W := singleAddHom root

@[simp] lemma seed_root (x : W) : (seed x) root = x := by
  change (single root x : Space W) root = x
  exact single_eq_same

lemma seed_inj : Function.Injective (seed : W → Space W) := by
  intro x y h
  simpa only [seed_root] using congrArg (fun a : Space W => a root) h

def op (B : Ops W) (j : ℤ) : AddMonoid.End (Space W) := ins B j * shift 5

lemma op_low (B : Ops W) (i q : ℤ) (s : Tape) (w : W) (h : q+5 ≤ i) :
    op B i (readWord B q s w) = 0 := by
  rw [op, emul, shift_read, ins_read, if_neg (fun a => by omega)]

lemma op_at (B : Ops W) (i q : ℤ) (s : Tape) (w : W) (hs : s 0 = 0)
    (hi : q ≤ i) (hj : i < q+5) :
    op B i (readWord B q s w) =
      readWord B q (tail s) (B (letter (5+q) i) w) := by
  have k : block (5+q) i = 0 := by unfold block; omega
  rw [op, emul, shift_read, ins_read, k, if_pos ⟨by omega, hs⟩]
  have hc : (s.update 0 (letter (5+q) i)) 0 = letter (5+q) i := by simp
  rw [pop B _ _ (by rw [hc]; exact occupied _ _), hc, tail_put_zero,
    show 5+q-5 = q by omega]

lemma op_seed (B : Ops W) (i : ℤ) (w : W) (hi : 0 ≤ i) (hj : i < 5) :
    op B i (seed w) = seed (B (letter 5 i) w) := by
  have e (x : W) : seed x = readWord B 0 0 x := (blank B _ _ rfl x).symm
  rw [e, op_at B i _ _ w rfl hi (by omega), tail_zero, add_zero, e]

/-- Restrict the induction to cells actually in the support. -/
lemma bySupport (x : Space W) (P : Space W → Prop) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (atom : ∀ p : Index, x p ≠ 0 → P (single p (x p))) : P x := by
  have f (s : Finset Index) (h : s ⊆ x.support) : P (∑ i ∈ s, single i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact add _ _ (atom i (mem_support_iff.mp (h (Finset.mem_insert_self _ _))))
        (ih (fun a ha => h (Finset.mem_insert_of_mem ha)))
  have hv := f x.support (fun _ h => h)
  change P (x.sum single) at hv
  rwa [Finsupp.sum_single] at hv

def Gap (n : ℕ) (x : Space W) : Prop :=
  ∀ p : Index, 0 < p.1 → p.1 ≤ (n:ℤ) → x p = 0

lemma gapCell (n : ℕ) (p : Index) (h : p.1 ≤ 0 ∨ (n:ℤ) < p.1) (w : W) :
    Gap n (single p w) := by
  intro i hi ha
  have hn : p ≠ i := by intro e; subst p; omega
  exact Finsupp.single_eq_of_ne hn

lemma gapRead (B : Ops W) (n : ℕ) (q : ℤ) (s : Tape) (w : W) (h : q ≤ 0) :
    Gap n (readWord B q s w) := by
  by_cases h0 : s 0 = 0
  · rw [blank B q s h0]
    exact gapCell _ _ (.inl h) _
  · rw [pop B q s h0]
    exact gapRead B n (q-5) (tail s) _ (by omega)
termination_by depth s
decreasing_by exact shorter s (different h0)

lemma advance (B : Ops W) (n : ℕ) (x : Space W) (hx : Gap n x) :
    Gap (n+1) (op B 0 x) := by
  refine bySupport x (fun z => Gap (n+1) (op B 0 z)) ?_ ?_ ?_
  · intro p _ _
    rw [map_zero, zero_apply]
  · intro a b h k p hp hn
    rw [map_add, add_apply, h p hp hn, k p hp hn, add_zero]
  rintro ⟨q,s,hs⟩ hn
  rw [← blank B q s hs]
  by_cases h : q ≤ 0
  · by_cases lo : q+5 ≤ 0
    · rw [op_low _ _ _ _ _ lo]
      exact fun _ _ _ => rfl
    rw [op_at _ _ _ _ _ hs h (by omega)]
    exact gapRead _ _ _ _ _ h
  have big : (n:ℤ) < q :=
    lt_of_not_ge fun hq => hn (hx _ (by change 0 < q; omega) hq)
  rw [op, emul, shift_read, ins_read]
  split
  · have z : (s.update (block (5+q) 0) (letter (5+q) 0)) 0 = 0 := by
      have hn : 0 ≠ block (5+q) 0 := by unfold block; omega
      simp [hn, hs]
    rw [blank B _ _ z]
    exact gapCell _ _ (.inr (by change ((n+1 : ℕ) : ℤ) < 5+q; omega)) _
  · exact fun _ _ _ => rfl

inductive Reaches (B : Ops W) : Space W → Prop where
  | here (w : W) : Reaches B (seed w)
  | step {x} : Reaches B (op B 4 x) → Reaches B x

lemma fixed4 (B : Ops W) (h : B 1 = 1) (w : W) : op B 4 (seed w) = seed w := by
  rw [op_seed B 4 w (by decide) (by decide), show letter 5 4 = 1 by decide, h]
  rfl

lemma reaches_zero (B : Ops W) : Reaches B 0 := by
  simpa only [map_zero] using (Reaches.here (B := B) (0:W))

lemma reaches_next (B : Ops W) (h : B 1 = 1) {x : Space W} (hx : Reaches B x) :
    Reaches B (op B 4 x) := by
  cases hx with
  | here w => rw [fixed4 B h]; exact .here _
  | step ht => exact ht

lemma reaches_add (B : Ops W) (h : B 1 = 1) {x : Space W} (hx : Reaches B x) :
    ∀ {y}, Reaches B y → Reaches B (x+y) := by
  induction hx with
  | here w =>
    intro y hy
    induction hy with
    | here v => rw [← map_add]; exact .here _
    | step _ ih =>
      apply Reaches.step
      rw [map_add, fixed4 B h]
      exact ih
  | step _ ih =>
    intro y hy
    apply Reaches.step
    rw [map_add]
    exact ih (reaches_next B h hy)

lemma reaches_read (B : Ops W) (q : ℤ) (s : Tape) (w : W) (h : q ≤ 0) :
    Reaches B (readWord B q s w) := by
  by_cases neg : q < 0
  · apply Reaches.step
    rw [op_low _ _ _ _ _ (by omega)]
    exact reaches_zero _
  have eq : q = 0 := by omega
  subst q
  by_cases hs : s = 0
  · subst s
    rw [blank B 0 0 rfl]
    exact .here _
  by_cases hz : s 0 = 0
  · apply Reaches.step
    rw [op_at _ _ _ _ _ hz (by decide) (by decide)]
    exact reaches_read B 0 (tail s) _ le_rfl
  · rw [pop B _ _ hz]
    apply Reaches.step
    rw [op_low _ _ _ _ _ (by decide)]
    exact reaches_zero _
termination_by depth s
decreasing_by exact shorter s hs

lemma fixed_reaches (B : Ops W) {x : Space W} (hx : Reaches B x)
    (h : op B 4 x = x) : ∃ w, x = seed w := by
  induction hx with
  | here w => exact ⟨w, rfl⟩
  | step _ ih =>
    obtain ⟨w, hw⟩ := ih (congrArg (op B 4) h)
    exact ⟨w, h.symm.trans hw⟩

theorem recover (B : Ops W) (h : B 1 = 1) (x : Space W)
    (h0 : op B 0 x = x) (h4 : op B 4 x = x) : x = seed (x root) := by
  have gaps (n : ℕ) : Gap n x := by
    induction n with
    | zero => intro p hp hn; omega
    | succ n ih => simpa only [h0] using advance B n x ih
  have ev : Reaches B x := by
    apply bySupport x (Reaches B) (reaches_zero B) (fun _ _ hu hv => reaches_add B h hu hv)
    rintro ⟨q,s,hs⟩ hn
    have nq : q ≤ 0 := by
      by_contra hq
      exact hn (gaps q.toNat _ (show 0 < q by omega) (show q ≤ (q.toNat:ℤ) by omega))
    rw [← blank B q s hs]
    exact reaches_read _ _ _ _ nq
  obtain ⟨w,rfl⟩ := fixed_reaches _ ev h4
  rw [seed_root]

end Five
end

/-! # The restricted wreath product and its integral group ring -/

noncomputable section
namespace Five
open Finsupp Multiplicative

abbrev Base := ℤ →₀ ℤ

def translate (n : ℤ) (b : Base) := mapDomain (n + ·) b

lemma translate_add (n m : ℤ) (b : Base) :
    translate (n+m) b = translate n (translate m b) := by
  unfold translate
  rw [← mapDomain_comp]
  simp [Function.comp_def, add_assoc]

@[simp] lemma translate_zero (b : Base) : translate 0 b = b := by
  unfold translate
  rw [show (0 + · : ℤ → ℤ) = id by funext; simp, mapDomain_id]

def transEquiv (n : ℤ) : Base ≃+ Base where
  toFun := translate n
  invFun := translate (-n)
  left_inv x := by rw [← translate_add, neg_add_cancel, translate_zero]
  right_inv x := by rw [← translate_add, add_neg_cancel, translate_zero]
  map_add' _ _ := mapDomain_add

def action : Multiplicative ℤ →* MulAut (Multiplicative Base) where
  toFun n := AddEquiv.toMultiplicative (transEquiv n.toAdd)
  map_one' := by
    apply MulEquiv.ext
    intro b
    exact congrArg ofAdd (translate_zero b.toAdd)
  map_mul' m n := by
    apply MulEquiv.ext
    intro b
    exact congrArg ofAdd (translate_add m.toAdd n.toAdd b.toAdd)

abbrev G := SemidirectProduct (Multiplicative Base) (Multiplicative ℤ) action
abbrev ZG := MonoidAlgebra ℤ G

instance countableG : Countable G := by
  have : Countable (Multiplicative Base) := inferInstanceAs (Countable Base)
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  exact Countable.of_equiv _ (SemidirectProduct.equivProd (φ := action)).symm

def base (b : Base) : G := SemidirectProduct.inl (ofAdd b)
def tr (n : ℤ) : G := SemidirectProduct.inr (ofAdd n)
def lamp (j : ℤ) : G := base (single j 1)

lemma tr_add (n m : ℤ) : tr (n+m) = tr n * tr m :=
  map_mul (SemidirectProduct.inr (φ := action)) (ofAdd n) (ofAdd m)

lemma base_add (a b : Base) : base (a+b) = base a * base b :=
  map_mul (SemidirectProduct.inl (φ := action)) (ofAdd a) (ofAdd b)

@[simp] lemma tr_zero : tr 0 = 1 := map_one (SemidirectProduct.inr (φ := action))
@[simp] lemma base_zero : base 0 = 1 := map_one (SemidirectProduct.inl (φ := action))

lemma factor (x : G) : base x.left.toAdd * tr x.right.toAdd = x :=
  SemidirectProduct.inl_left_mul_inr_right x

lemma move_lamp (n j : ℤ) : lamp (n+j) = tr n * lamp j * (tr n)⁻¹ := by
  have h := SemidirectProduct.inl_aut (φ := action) (ofAdd n) (ofAdd (single j 1 : Base))
  rw [map_inv] at h
  change base (translate n (single j 1)) = _ at h
  rw [translate, mapDomain_single] at h
  exact h

lemma integer_mem (H : Subgroup G) (f : ℤ → G)
    (m : ∀ n k, f (n+k) = f n * f k) (z : f 0 = 1) (h : f 1 ∈ H) (n : ℤ) :
    f n ∈ H := by
  have inv : f (-1) = (f 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← m, show (-1:ℤ)+1 = 0 by decide, z]
  induction n using Int.induction_on with
  | hz => rw [z]; exact H.one_mem
  | hp _ ih => rw [m]; exact H.mul_mem ih h
  | hn _ ih => rw [sub_eq_add_neg, m, inv]; exact H.mul_mem ih (H.inv_mem h)

theorem two_generators : Subgroup.closure ({tr 1, lamp 0} : Set G) = ⊤ := by
  let H := Subgroup.closure ({tr 1, lamp 0} : Set G)
  have ht : ∀ n, tr n ∈ H :=
    integer_mem H tr tr_add tr_zero (Subgroup.subset_closure (by simp))
  have ha : ∀ j, lamp j ∈ H := by
    intro j
    have h : lamp 0 ∈ H := Subgroup.subset_closure (by simp)
    have := H.mul_mem (H.mul_mem (ht j) h) (H.inv_mem (ht j))
    rwa [← move_lamp, add_zero] at this
  have hb (b : Base) : base b ∈ H := by
    induction b using Finsupp.induction_linear with
    | zero => rw [base_zero]; exact H.one_mem
    | add a b h k => rw [base_add]; exact H.mul_mem h k
    | single j m =>
      exact integer_mem H (fun c => base (single j c))
        (fun a b => by dsimp only; rw [single_add, base_add]) (by simp) (ha j) m
  apply top_unique
  intro x _
  exact factor x ▸ H.mul_mem (hb x.left.toAdd) (ht x.right.toAdd)

theorem metabelian (x y a b : G) : Commute (x*y*x⁻¹*y⁻¹) (a*b*a⁻¹*b⁻¹) := by
  have h (g k : G) : ∃ c, g*k*g⁻¹*k⁻¹ = base c := by
    let z := g*k*g⁻¹*k⁻¹
    have hr : z.right = 1 := by
      simp only [z, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      rw [mul_comm g.right k.right, mul_assoc k.right, mul_inv_cancel, mul_one, mul_inv_cancel]
    have hz := factor z
    rw [hr] at hz
    change base z.left.toAdd * tr 0 = z at hz
    rw [tr_zero, mul_one] at hz
    exact ⟨_, hz.symm⟩
  obtain ⟨r, hr⟩ := h x y
  obtain ⟨s, hs⟩ := h a b
  rw [hr, hs]
  show base r * base s = base s * base r
  rw [← base_add, ← base_add, add_comm]

universe u
variable {W : Type u} [AddCommGroup W]

def localRing (B : Ops W) := Subring.closure (Set.range (ins B))

instance commLocal (B : Ops W) : CommRing (localRing B) :=
  Subring.closureCommRingOfComm (s := Set.range (ins B)) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ins_comm B i j)

def d (B : Ops W) (j : ℤ) : localRing B :=
  ⟨ins B j, Subring.subset_closure (Set.mem_range_self j)⟩

lemma d_square (B : Ops W) (j : ℤ) : d B j * d B j = 0 :=
  Subtype.ext (ins_square B j)

def actBase (B : Ops W) (b : Base) : AddMonoid.End (Space W) :=
  (b.prod fun j c => (1 + c • d B j : localRing B)).val

@[simp] lemma act_zero (B : Ops W) : actBase B 0 = 1 := by
  unfold actBase
  rw [Finsupp.prod_zero_index]
  rfl

lemma act_single (B : Ops W) (j c : ℤ) :
    actBase B (single j c) = 1 + c • ins B j := by
  unfold actBase
  rw [prod_single_index (by simp)]
  rfl

lemma act_add (B : Ops W) (b b' : Base) :
    actBase B (b+b') = actBase B b * actBase B b' := by
  unfold actBase
  rw [prod_add_index' (by intros; simp) (by
    intro j x y
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, d_square,
      smul_zero, smul_zero, add_zero, add_smul]
    abel)]
  rfl

lemma tr_act (B : Ops W) (n : ℤ) (b : Base) :
    shift n * actBase B b = actBase B (translate n b) * shift n := by
  induction b using Finsupp.induction_linear with
  | zero => simp [translate]
  | add x y hx hy =>
    rw [act_add, show translate n (x+y) = translate n x + translate n y from mapDomain_add,
      act_add, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | single i c =>
    rw [act_single, translate, mapDomain_single, act_single, mul_add, mul_one, add_mul, one_mul,
      mul_smul_comm, smul_mul_assoc, shift_ins]

def rho (B : Ops W) : G →* AddMonoid.End (Space W) where
  toFun g := actBase B g.left.toAdd * shift g.right.toAdd
  map_one' := by
    change actBase B 0 * shift 0 = 1
    simp
  map_mul' g h := by
    change actBase B (g.left.toAdd + translate g.right.toAdd h.left.toAdd) *
      shift (g.right.toAdd+h.right.toAdd) = _
    rw [act_add, shift_add, mul_assoc, ← mul_assoc _ (shift _) (shift _), ← tr_act]
    simp only [mul_assoc]

@[simp] lemma rho_tr (B : Ops W) (n : ℤ) : rho B (tr n) = shift n := by
  change actBase B 0 * shift n = _
  rw [act_zero, one_mul]

@[simp] lemma rho_lamp (B : Ops W) (j : ℤ) : rho B (lamp j) = 1 + ins B j := by
  change actBase B (single j 1) * shift 0 = _
  rw [shift_zero, mul_one, act_single, one_smul]

def rep (B : Ops W) : ZG →ₐ[ℤ] AddMonoid.End (Space W) :=
  MonoidAlgebra.lift ℤ G _ (rho B)

abbrev unitG := MonoidAlgebra.of ℤ G

lemma rep_unit (B : Ops W) (g : G) : rep B (unitG g) = rho B g :=
  MonoidAlgebra.lift_of _ _

def Model (_B : Ops W) := Space W
instance (B : Ops W) : AddCommGroup (Model B) :=
  inferInstanceAs (AddCommGroup (Space W))
instance (B : Ops W) : Module ZG (Model B) :=
  Module.compHom (Space W) (rep B).toRingHom

def put (B : Ops W) : Space W ≃+ Model B := AddEquiv.refl _
lemma smul_put (B : Ops W) (r : ZG) (x : Space W) :
    r • put B x = put B (rep B r x) := rfl

def word (i : ℤ) : ZG := (unitG (lamp i) - 1) * unitG (tr 5)
lemma rep_ins (B : Ops W) (i : ℤ) : rep B (unitG (lamp i) - 1) = ins B i := by
  rw [map_sub, map_one, rep_unit, rho_lamp, add_sub_cancel_left]

lemma rep_word (B : Ops W) (i : ℤ) : rep B (word i) = ins B i * shift 5 := by
  rw [word, map_mul, rep_ins, rep_unit, rho_tr]

end Five
end

/-! # Full faithfulness of the five-site construction -/

noncomputable section
namespace Five
open Finsupp
universe u v
variable {W : Type u} {Y : Type v} [AddCommGroup W] [AddCommGroup Y]
variable {B : Ops W} {C : Ops Y}

lemma buildCell (B : Ops W) (P : Space W → Prop)
    (start : ∀ w, P (seed w)) (trans : ∀ n x, P x → P (shift n x))
    (step : ∀ i x, P x → P (ins B i x))
    (q : ℤ) (s : Tape) (hs : s 0 = 0) (w : W) :
    P (readWord B q s w) := by
  by_cases h : s.support.Nonempty
  · obtain ⟨k,hk⟩ := h
    have hn : s k ≠ 0 := mem_support_iff.mp hk
    have p : 0 < (s k).val := Fin.pos_of_ne_zero hn
    have b := (s k).isLt
    let j : ℤ := q - 5 * k - (s k).val
    have hj : j < q := by unfold j; omega
    have bq : block q j = k := by unfold block j; omega
    have lq : letter q j = s k := by
      apply Fin.ext
      simp only [letter]
      unfold j
      omega
    have h0 : (s.erase k) 0 = 0 := by
      have nk : 0 ≠ k := by intro e; apply hn; rw [← e, hs]
      simp [nk, hs]
    have IH := buildCell B P start trans step q (s.erase k) h0 w
    have hh := step j _ IH
    rw [ins_read, bq, lq, if_pos ⟨hj, erase_same⟩, update_erase_eq_update, update_self] at hh
    exact hh
  · have eq : s = 0 := by
      apply Finsupp.ext
      intro k
      by_contra hn
      exact h ⟨k, mem_support_iff.mpr hn⟩
    subst s
    have hh := trans q _ (start w)
    change P (shift q (single root w)) at hh
    rw [shift_cell] at hh
    rw [blank B _ _ hs]
    simpa only [root, add_zero] using hh
termination_by s.support.card
decreasing_by rw [support_erase]; exact Finset.card_erase_lt_of_mem hk

theorem generate (B : Ops W) (P : Space W → Prop)
    (start : ∀ w, P (seed w)) (add : ∀ x y, P x → P y → P (x+y))
    (trans : ∀ n x, P x → P (shift n x)) (step : ∀ i x, P x → P (ins B i x))
    (x : Space W) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using start 0
  | add a b ha hb => exact add _ _ ha hb
  | single p w =>
    obtain ⟨q,s,h⟩ := p
    rw [← blank B _ _ h]
    exact buildCell B P start trans step q s h w

def Respects (B : Ops W) (C : Ops Y) (f : Space W →+ Space Y) : Prop :=
  (∀ n x, f (shift n x) = shift n (f x)) ∧
  (∀ i x, f (ins B i x) = ins C i (f x))

def Intertwines (B : Ops W) (C : Ops Y) (h : W →+ Y) : Prop :=
  ∀ i w, h (B i w) = C i (h w)

abbrev push {ι : Type*} (h : W →+ Y) : (ι →₀ W) →+ (ι →₀ Y) :=
  mapRange.addMonoidHom h

@[simp] lemma push_single {ι : Type*} (h : W →+ Y) (p : ι) (x : W) :
    push h (single p x) = single p (h x) :=
  Finsupp.mapRange_single (hf := h.map_zero)

@[simp] lemma push_seed (h : W →+ Y) (x : W) : push h (seed x) = seed (h x) :=
  push_single h root x

lemma push_read (h : W →+ Y) (hh : Intertwines B C h) (q : ℤ) (s : Tape) (w : W) :
    push h (readWord B q s w) = readWord C q s (h w) := by
  by_cases hz : s 0 = 0
  · rw [blank B q s hz, blank C q s hz, push_single]
  · rw [pop B q s hz, pop C q s hz, push_read h hh (q-5) (tail s), hh]
termination_by depth s
decreasing_by exact shorter s (different hz)

lemma push_ok (h : W →+ Y) (hh : Intertwines B C h) : Respects B C (push h) := by
  constructor
  · intro n
    have e : (push h).comp (shift n) = (shift n).comp (push h) := by
      apply onCells
      intro q s hs w
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_single, shift_cell,
        push_single, shift_cell]
    exact fun x => DFunLike.congr_fun e x
  · intro i
    have e : (push h).comp (ins B i) = (ins C i).comp (push h) := by
      apply onCells
      intro q s hs w
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_single, ins_cell, ins_cell]
      split
      · exact push_read h hh _ _ _
      · exact map_zero _
    exact fun x => DFunLike.congr_fun e x

lemma respect_base (f : Space W →+ Space Y) (hf : Respects B C f) (b : Base) :
    ∀ x, f (actBase B b x) = actBase C b (f x) := by
  induction b using Finsupp.induction_linear with
  | zero => intro x; rw [act_zero, act_zero]; rfl
  | add b c hb hc =>
    intro x
    rw [act_add, act_add, emul, emul, hb, hc]
  | single j c =>
    intro x
    rw [act_single, act_single]
    change f (x + c • ins B j x) = f x + c • ins C j (f x)
    rw [map_add, map_zsmul, hf.2]

lemma respect_ring (f : Space W →+ Space Y) (hf : Respects B C f)
    (r : ZG) (x : Space W) : f (rep B r x) = rep C r (f x) := by
  induction r using MonoidAlgebra.induction_on with
  | hM g =>
    rw [rep_unit, rep_unit]
    exact (respect_base f hf g.left.toAdd (shift g.right.toAdd x)).trans
      (congrArg (actBase C g.left.toAdd) (hf.1 g.right.toAdd x))
  | hadd a b ha hb =>
    rw [map_add, map_add]
    change f (rep B a x + rep B b x) = rep C a (f x) + rep C b (f x)
    rw [map_add, ha, hb]
  | hsmul r a ha =>
    rw [map_zsmul, map_zsmul]
    change f (r • rep B a x) = r • rep C a (f x)
    rw [map_zsmul, ha]

def liftMap (h : W →+ Y) (hh : Intertwines B C h) : Model B →ₗ[ZG] Model C where
  toFun := push h
  map_add' := map_add (push h)
  map_smul' r x := respect_ring (push h) (push_ok h hh) r x

def forgetMap (f : Model B →ₗ[ZG] Model C) : Space W →+ Space Y :=
  (put C).symm.toAddMonoidHom.comp (f.toAddMonoidHom.comp (put B).toAddMonoidHom)

lemma forget_respects (f : Model B →ₗ[ZG] Model C) : Respects B C (forgetMap f) := by
  have e (r : ZG) (x : Space W) :
      forgetMap f (rep B r x) = rep C r (forgetMap f x) :=
    congrArg (put C).symm (map_smul f r (put B x))
  constructor
  · intro n x
    have h := e (unitG (tr n)) x
    rwa [rep_unit, rep_unit, rho_tr, rho_tr] at h
  · intro i x
    have h := e (unitG (lamp i)-1) x
    rwa [rep_ins, rep_ins] at h

def Framed (B : Ops W) := B 0 = 0 ∧ B 1 = 1 ∧ B 5 = 1

lemma natural_op {f : Space W →+ Space Y} (hf : Respects B C f) (i : ℤ) (x : Space W) :
    f (op B i x) = op C i (f x) := by
  rw [op, op, emul, emul, hf.2, hf.1]

def restrict (f : Space W →+ Space Y) : W →+ Y where
  toFun w := f (seed w) root
  map_zero' := by rw [map_zero, map_zero, zero_apply]
  map_add' x y := by rw [map_add, map_add, add_apply]

lemma on_seed (hb : Framed B) (hc : Framed C)
    {f : Space W →+ Space Y} (hf : Respects B C f) (w : W) :
    f (seed w) = seed (restrict f w) := by
  apply recover C hc.2.1
  · rw [← natural_op hf, op_seed _ _ _ le_rfl (by decide), show letter 5 0 = 5 by decide,
      hb.2.2]
    rfl
  · rw [← natural_op hf, fixed4 B hb.2.1]

lemma restriction_ok (hb : Framed B) (hc : Framed C)
    {f : Space W →+ Space Y} (hf : Respects B C f) :
    Intertwines B C (restrict f) := by
  intro i w
  by_cases hi : i = 0
  · rw [hi, hb.1, hc.1]
    exact map_zero _
  let k : ℤ := 5 - i.val
  have hn := Fin.pos_of_ne_zero hi
  have ht := i.isLt
  have hk : 0 ≤ k := by unfold k; omega
  have hl : k < 5 := by unfold k; omega
  have eq : letter 5 k = i := by
    apply Fin.ext
    simp only [letter]
    unfold k
    omega
  have e := natural_op hf k (seed w)
  rw [op_seed _ _ _ hk hl, on_seed hb hc hf, on_seed hb hc hf,
    op_seed _ _ _ hk hl, eq] at e
  exact seed_inj e

theorem full_blocks (hb : Framed B) (hc : Framed C)
    (f : Model B →ₗ[ZG] Model C) :
    ∃ h : W →+ Y, Intertwines B C h ∧ forgetMap f = push h := by
  have hf := forget_respects f
  let h := restrict (forgetMap f)
  have hi : Intertwines B C h := restriction_ok hb hc hf
  refine ⟨h, hi, AddMonoidHom.ext fun x => ?_⟩
  refine generate B (fun v => forgetMap f v = push h v) ?_ ?_ ?_ ?_ x
  · intro w
    rw [push_seed]
    exact on_seed hb hc hf w
  · intro a b ha hb'
    rw [map_add, map_add, ha, hb']
  · intro n y hy
    rw [hf.1, (push_ok h hi).1, hy]
  · intro i y hy
    rw [hf.2, (push_ok h hi).2, hy]

end Five
end

/-!
# Three operators for a countable ring

S is the scalar ring acting on the left. To encode right R-modules we take S = Rᵐᵒᵖ.
The slot operators are additive, including multiplication by a possibly noncentral scalar.
-/

noncomputable section
namespace Five
open Finsupp
universe u v w
variable {S : Type u} [Ring S] {X : Type v} {Y : Type w}
  [AddCommGroup X] [AddCommGroup Y]

abbrev Slots (X : Type*) [AddCommGroup X] := ℕ →₀ X

def up : AddMonoid.End (Slots X) := liftAddHom fun i => singleAddHom (i+1)
def down : AddMonoid.End (Slots X) :=
  liftAddHom fun i => match i with
    | 0 => 0
    | n+1 => singleAddHom n

lemma up_single (i : ℕ) (x : X) : up (single i x) = single (i+1) x := by
  rw [up, liftAddHom_apply_single]; rfl
lemma down_zero (x : X) : down (single 0 x) = 0 := by
  rw [down, liftAddHom_apply_single]; rfl
lemma down_single (i : ℕ) (x : X) : down (single (i+1) x) = single i x := by
  rw [down, liftAddHom_apply_single]; rfl

lemma proj (v : Slots X) : v - up (down v) = single 0 (v 0) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, add_apply, single_add, ← ha, ← hb]
    abel
  | single i x =>
    cases i with
    | zero => rw [down_zero, map_zero, sub_zero, single_eq_same]
    | succ i => rw [down_single, up_single, sub_self, single_eq_of_ne (Nat.succ_ne_zero _),
        single_zero]

lemma down_eval (v : Slots X) (i : ℕ) : (down v) i = v (i+1) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add a b ha hb => rw [map_add, add_apply, add_apply, ha, hb]
  | single n x =>
    cases n with
    | zero => rw [down_zero, zero_apply, single_eq_of_ne (Nat.succ_ne_zero i).symm]
    | succ n => rw [down_single]; simp [single_apply]

variable [Module S X] [Module S Y]

def diag (r : ℕ → S) (X : Type v) [AddCommGroup X] [Module S X] : AddMonoid.End (Slots X) :=
  liftAddHom fun i => (singleAddHom i).comp (DistribSMul.toAddMonoidHom X (r i))

lemma diag_single (r : ℕ → S) (i : ℕ) (x : X) :
    diag r X (single i x) = single i (r i • x) := by
  rw [diag, liftAddHom_apply_single]; rfl

def machine (r : ℕ → S) (X : Type v) [AddCommGroup X] [Module S X] : Ops (Slots X)
  | 0 => 0
  | 1 => 1
  | 2 => diag r X
  | 3 => down
  | 4 => up
  | _ => 1

lemma framed (r : ℕ → S) (X : Type v) [AddCommGroup X] [Module S X] :
    Framed (machine r X) := ⟨rfl,rfl,rfl⟩

lemma push_up (h : X →+ Y) (z : Slots X) : push h (up z) = up (push h z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single n x => rw [up_single, push_single, push_single, up_single]

lemma push_down (h : X →+ Y) (z : Slots X) : push h (down z) = down (push h z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single n x =>
    cases n with
    | zero => rw [down_zero, push_single, down_zero, map_zero]
    | succ n => rw [down_single, push_single, push_single, down_single]

lemma push_diag (r : ℕ → S) (h : X →ₗ[S] Y) (z : Slots X) :
    push h.toAddMonoidHom (diag r X z) = diag r Y (push h.toAddMonoidHom z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single n x =>
    rw [diag_single, push_single, push_single, diag_single]
    exact congrArg (single n) (map_smul h (r n) x)

lemma respects_machine (r : ℕ → S) (f : X →ₗ[S] Y) :
    Intertwines (machine r X) (machine r Y) (push f.toAddMonoidHom) := by
  intro i z
  match i with
  | 0 => exact map_zero _
  | 1 => rfl
  | 2 => exact push_diag r f z
  | 3 => exact push_down f.toAddMonoidHom z
  | 4 => exact push_up f.toAddMonoidHom z
  | ⟨n+5,h⟩ => rfl

def slotMap (h : Slots X →+ Slots Y) : X →+ Y where
  toFun x := h (single 0 x) 0
  map_zero' := by rw [single_zero, map_zero h]; rfl
  map_add' a b := by rw [single_add, map_add, add_apply]

lemma full_machine (r : ℕ → S) (hr : Function.Surjective r) (h : Slots X →+ Slots Y)
    (hh : Intertwines (machine r X) (machine r Y) h) :
    ∃ f : X →ₗ[S] Y, h = push f.toAddMonoidHom := by
  have hb (z : Slots X) : h (down z) = down (h z) := hh 3 z
  have hu (z : Slots X) : h (up z) = up (h z) := hh 4 z
  have hd (z : Slots X) : h (diag r X z) = diag r Y (h z) := hh 2 z
  have ht (i : ℕ) (x : X) : h (single i x) = single i (slotMap h x) := by
    induction i with
    | zero =>
      have hc := proj (h (single 0 x))
      rw [← hb, down_zero, map_zero, map_zero, sub_zero] at hc
      exact hc
    | succ i ih =>
      rw [← up_single, hu, ih, up_single]
  have smul (a : S) (x : X) : slotMap h (a • x) = a • slotMap h x := by
    obtain ⟨i,rfl⟩ := hr a
    have hc := hd (single i x)
    rw [diag_single, ht, ht, diag_single] at hc
    exact single_injective i hc
  let f : X →ₗ[S] Y := { slotMap h with map_smul' := smul }
  refine ⟨f, Finsupp.addHom_ext fun i x => ?_⟩
  rw [push_single]
  exact ht i x

abbrev SpaceOf (r : ℕ → S) (X : Type v) [AddCommGroup X] [Module S X] :=
  Model (machine r X)

def induced (r : ℕ → S) (f : X →ₗ[S] Y) : SpaceOf r X →ₗ[ZG] SpaceOf r Y :=
  liftMap _ (respects_machine r f)

lemma induced_val (r : ℕ → S) (f : X →ₗ[S] Y) (x : SpaceOf r X) (p : Index) (n : ℕ) :
    (put (machine r Y)).symm (induced r f x) p n = f ((put (machine r X)).symm x p n) := rfl

theorem full (r : ℕ → S) (hr : Function.Surjective r) :
    Function.Surjective (induced (X := X) (Y := Y) r) := by
  intro a
  obtain ⟨h, hh, eq⟩ := full_blocks (framed r X) (framed r Y) a
  obtain ⟨f, rfl⟩ := full_machine r hr h hh
  exact ⟨f, LinearMap.ext fun z => DFunLike.congr_fun eq.symm ((put _).symm z)⟩

theorem faithful (r : ℕ → S) : Function.Injective (induced (X := X) (Y := Y) r) := by
  intro f g e
  apply LinearMap.ext
  intro x
  have he := DFunLike.congr_fun e (put (machine r X) (seed (single 0 x)))
  change push (push f.toAddMonoidHom) (seed (single 0 x)) =
    push (push g.toAddMonoidHom) (seed (single 0 x)) at he
  rw [push_seed, push_seed, push_single, push_single] at he
  exact single_injective 0 (seed_inj he)

end Five
end

/-! # Putting finitely many generators into one element -/

noncomputable section
namespace Five
open Finsupp
universe u v
variable {S : Type u} [Ring S] {X : Type v} [AddCommGroup X] [Module S X]

def pack {n : ℕ} (g : Fin n → X) : Slots X :=
  onFinset (Finset.range n) (fun i => if h : i < n then g ⟨i,h⟩ else 0) (by
    intro i hi
    by_contra hn
    exact hi (dif_neg (mt Finset.mem_range.mpr hn)))

lemma pack_get {n : ℕ} (g : Fin n → X) (i : Fin n) : pack g i.val = g i := by
  simp [pack, i.isLt]

lemma all_slots (r : ℕ → S) (hr : Function.Surjective r) {n : ℕ} (g : Fin n → X)
    (hg : Submodule.span S (Set.range g) = ⊤)
    (P : Slots X → Prop) (hp : P (pack g)) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ x y, P x → P y → P (x-y))
    (hu : ∀ x, P x → P (up x)) (hd : ∀ x, P x → P (down x))
    (ht : ∀ x, P x → P (diag r X x)) (z : Slots X) : P z := by
  have extract (w : Slots X) (hw : P w) (i : ℕ) : P (single 0 (w i)) := by
    induction i generalizing w with
    | zero => rw [← proj]; exact hs _ _ hw (hu _ (hd _ hw))
    | succ i ih => rw [← down_eval]; exact ih _ (hd _ hw)
  have move (x : X) (hx : P (single 0 x)) (i : ℕ) : P (single i x) := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [← up_single]; exact hu _ ih
  have first (x : X) : P (single 0 x) := by
    have hx : x ∈ Submodule.span S (Set.range g) := by rw [hg]; trivial
    refine Submodule.span_induction (p := fun y _ => P (single 0 y)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i,rfl⟩
      rw [← pack_get g i]
      exact extract _ hp i.val
    · change P (single 0 (0 : X)); rw [single_zero]; exact hz
    · intro x y _ _ hx hy
      rw [single_add]; exact ha _ _ hx hy
    · intro a x _ hx
      obtain ⟨i,rfl⟩ := hr a
      have h := extract _ (ht _ (move x hx i)) i
      rwa [diag_single, single_eq_same] at h
  induction z using Finsupp.induction_linear with
  | zero => exact hz
  | add x y hx hy => exact ha _ _ hx hy
  | single i x => exact move x (first x) i

theorem cyclic (r : ℕ → S) (hr : Function.Surjective r)
    (X : Type v) [AddCommGroup X] [Module S X] [Module.Finite S X] :
    ∃ x : SpaceOf r X, Submodule.span ZG ({x} : Set (SpaceOf r X)) = ⊤ := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := S) (M := X)
  let B := machine r X
  let v := put B (seed (pack g))
  let N : Submodule ZG (SpaceOf r X) := Submodule.span ZG {v}
  let P := fun w : Slots X => put B (seed w) ∈ N
  have step (i : ℤ) (hi : 0 ≤ i) (hj : i < 5) (w : Slots X) (hw : P w) :
      P (B (letter 5 i) w) := by
    have h := N.smul_mem (word i) (show put B (seed w) ∈ N from hw)
    rw [smul_put, rep_word] at h
    change put B (op B i (seed w)) ∈ N at h
    rw [op_seed B i w hi hj] at h
    exact h
  have start (z : Slots X) : P z := by
    refine all_slots r hr g hg P (Submodule.subset_span (Set.mem_singleton v)) ?_ ?_ ?_
      (step 1 (by decide) (by decide)) (step 2 (by decide) (by decide))
      (step 3 (by decide) (by decide)) z
    · unfold P; rw [map_zero, map_zero]; exact N.zero_mem
    · intro x y hx hy; unfold P; rw [map_add, map_add]; exact N.add_mem hx hy
    · intro x y hx hy; unfold P; rw [map_sub, map_sub]; exact N.sub_mem hx hy
  refine ⟨v, top_unique ?_⟩
  intro x _
  refine generate B (fun w => put B w ∈ N) start ?_ ?_ ?_ ((put B).symm x)
  · intro a b ha hb; rw [map_add]; exact N.add_mem ha hb
  · intro n a ha
    have h := N.smul_mem (unitG (tr n)) (show put B a ∈ N from ha)
    rwa [smul_put, rep_unit, rho_tr] at h
  · intro i a ha
    have h := N.smul_mem (unitG (lamp i) - 1) (show put B a ∈ N from ha)
    rwa [smul_put, rep_ins] at h

end Five
end

/-! # The endomorphism ring, with multiplication given by composition -/

noncomputable section
namespace Five
open Finsupp
universe u v

lemma space_ext {S : Type u} [Ring S] {r : ℕ → S} {X : Type v} [AddCommGroup X] [Module S X]
    {x y : SpaceOf r X}
    (h : ∀ p i, (put (machine r X)).symm x p i = (put (machine r X)).symm y p i) : x = y :=
  (put (machine r X)).symm.injective (Finsupp.ext fun p => Finsupp.ext (h p))

variable {R : Type u} [Ring R]

def left (a : R) : R →ₗ[Rᵐᵒᵖ] R where
  toFun x := a * x
  map_add' := mul_add a
  map_smul' b x := (mul_assoc a x b.unop).symm

def ringAction (r : ℕ → Rᵐᵒᵖ) : R →+* Module.End ZG (SpaceOf r R) where
  toFun a := induced r (left a)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply space_ext
    intro p i
    exact one_mul _
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply space_ext
    intro p i
    exact mul_assoc a b _
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply space_ext
    intro p i
    exact zero_mul _
  map_add' a b := by
    apply LinearMap.ext
    intro x
    apply space_ext
    intro p i
    exact add_mul a b _

theorem action_bijective (r : ℕ → Rᵐᵒᵖ) (hr : Function.Surjective r) :
    Function.Bijective (ringAction r) := by
  constructor
  · intro a b h
    have eq : left a = left b := faithful r h
    have he : a * 1 = b * 1 := DFunLike.congr_fun eq 1
    simpa using he
  · intro g
    obtain ⟨f,rfl⟩ := full r hr g
    refine ⟨f 1, congrArg (induced r) ?_⟩
    apply LinearMap.ext
    intro x
    have eq := (map_smul f (MulOpposite.op x) (1 : R)).symm
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] using eq

def ringEquiv (r : ℕ → Rᵐᵒᵖ) (hr : Function.Surjective r) :
    R ≃+* Module.End ZG (SpaceOf r R) :=
  RingEquiv.ofBijective _ (action_bijective r hr)

theorem right_finite (R : Type u) [Ring R] : Module.Finite Rᵐᵒᵖ R := by
  classical
  refine ⟨⟨{1}, ?_⟩⟩
  rw [Finset.coe_singleton]
  apply top_unique
  intro x _
  exact Submodule.mem_span_singleton.mpr ⟨MulOpposite.op x, one_mul x⟩

lemma countable_end {M : Type v} [AddCommGroup M] [Module ZG M]
    (v : M) (hv : Submodule.span ZG ({v} : Set M) = ⊤) :
    Countable (Module.End ZG M) := by
  haveI : Countable ZG := inferInstanceAs (Countable (G →₀ ℤ))
  have sur : Function.Surjective (fun a : ZG => a • v) := by
    intro x
    apply Submodule.mem_span_singleton.mp
    rw [hv]
    trivial
  haveI : Countable M := sur.countable
  have inj : Function.Injective (fun f : Module.End ZG M => f v) := by
    intro f g h
    change f v = g v at h
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := sur x
    rw [map_smul, map_smul, h]
  exact inj.countable

/-- Countability is the only restriction, even for this one integral group ring. -/
theorem realization_iff (R : Type u) [Ring R] :
    Countable R ↔ ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ZG M) (v : M),
      Submodule.span ZG ({v} : Set M) = ⊤ ∧ Nonempty (R ≃+* Module.End ZG M) := by
  constructor
  · intro h
    haveI : Countable Rᵐᵒᵖ := Countable.of_equiv R MulOpposite.opEquiv
    haveI := right_finite R
    obtain ⟨r,hr⟩ := exists_surjective_nat Rᵐᵒᵖ
    obtain ⟨v,hv⟩ := cyclic r hr R
    exact ⟨SpaceOf r R, inferInstance, inferInstance, v, hv, ⟨ringEquiv r hr⟩⟩
  · rintro ⟨M,_,_,v,hv,⟨e⟩⟩
    haveI := countable_end v hv
    exact e.injective.countable

end Five
end

/-! # The exact embedding of module categories -/

noncomputable section
namespace Five
open Finsupp CategoryTheory
universe u v
variable {S : Type u} [Ring S]

theorem copies (r : ℕ → S) (X : Type v) [AddCommGroup X] [Module S X] :
    Nonempty (SpaceOf r X ≃+ (ℕ →₀ X)) := by
  haveI : Nonempty Index := ⟨root⟩
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := Index × ℕ) (β := ℕ)
  let a : (Index × ℕ →₀ X) ≃ₗ[ℤ] (Index →₀ ℕ →₀ X) := finsuppProdLEquiv ℤ
  let b : (Index × ℕ →₀ X) ≃ₗ[ℤ] (ℕ →₀ X) := Finsupp.domLCongr e
  exact ⟨((put (machine r X)).symm.trans a.symm.toAddEquiv).trans b.toAddEquiv⟩

def embedding (r : ℕ → S) : ModuleCat.{v} S ⥤ ModuleCat.{v} ZG where
  obj X := ModuleCat.of ZG (SpaceOf r X)
  map f := ModuleCat.ofHom (induced r f.hom)
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply space_ext (r := r) (X := X)
    intro p i
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply space_ext (r := r)
    intro p i
    rfl

instance embedding_additive (r : ℕ → S) : (embedding.{u,v} r).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply space_ext (r := r) (X := Y)
    intro p i
    rfl

theorem embedding_full (r : ℕ → S) (hr : Function.Surjective r) :
    (embedding.{u,v} r).Full where
  map_surjective := by
    intro X Y a
    obtain ⟨f, hf⟩ := full (X := X) (Y := Y) r hr a.hom
    exact ⟨ModuleCat.ofHom f, ModuleCat.hom_ext hf⟩

instance embedding_faithful (r : ℕ → S) : (embedding.{u,v} r).Faithful where
  map_injective := by
    intro X Y f g h
    exact ModuleCat.hom_ext (faithful (X := X) (Y := Y) r
      (congrArg (fun k => ModuleCat.Hom.hom k) h))

lemma push_lift {ι X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : Y →+ Z) (hex : ∀ y, g y = 0 → ∃ x, f x = y)
    (y : ι →₀ Y) (hy : push g y = 0) : ∃ x, push f x = y := by
  classical
  have pre (p : ι) : ∃ x, f x = y p := hex (y p) (DFunLike.congr_fun hy p)
  choose x hx using pre
  refine ⟨∑ p ∈ y.support, single p (x p), ?_⟩
  rw [map_sum]
  simp only [push_single, hx]
  exact Finsupp.sum_single y

theorem embedding_exact (r : ℕ → S) (c : ShortComplex (ModuleCat.{v} S)) (h : c.Exact) :
    (c.map (embedding r)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  have h0 := (ShortComplex.moduleCat_exact_iff c).mp h
  let f := c.f.hom.toAddMonoidHom
  let g := c.g.hom.toAddMonoidHom
  intro y hy
  exact push_lift (push f) (push g) (push_lift f g h0) ((put (machine r c.X₂)).symm y) hy

lemma push_surj {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (hf : Function.Surjective f) : Function.Surjective (push (ι := ι) f) := by
  intro y
  apply push_lift f (0 : Y →+ Y) (fun y _ => hf y)
  exact Finsupp.ext fun _ => rfl

theorem embedding_short_exact (r : ℕ → S) (c : ShortComplex (ModuleCat.{v} S))
    (h : c.ShortExact) : (c.map (embedding r)).ShortExact := by
  haveI : Mono (c.map (embedding r)).f := by
    have hf := (ModuleCat.mono_iff_injective c.f).mp h.mono_f
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y e
    apply space_ext (r := r) (X := c.X₁)
    intro p i
    apply hf
    exact congrArg (fun z : SpaceOf r c.X₂ => (put (machine r c.X₂)).symm z p i) e
  haveI : Epi (c.map (embedding r)).g := by
    have hg := (ModuleCat.epi_iff_surjective c.g).mp h.epi_g
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    let g := c.g.hom.toAddMonoidHom
    exact push_surj (push g) (push_surj g hg) ((put (machine r c.X₃)).symm z)
  exact ⟨embedding_exact r c h.exact⟩

/-- A single group works for right modules over every countable ring. -/
theorem embedding_theorem (R : Type u) [Ring R] [Countable R] :
    ∃ (F : ModuleCat.{v} Rᵐᵒᵖ ⥤ ModuleCat.{v} ZG) (_ : F.Additive),
      F.Full ∧ F.Faithful ∧
      (∀ c : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ), c.ShortExact → (c.map F).ShortExact) ∧
      (∀ X : ModuleCat.{v} Rᵐᵒᵖ, Module.Finite Rᵐᵒᵖ X →
        ∃ x : F.obj X, Submodule.span ZG ({x} : Set (F.obj X)) = ⊤) ∧
      (∀ X : ModuleCat.{v} Rᵐᵒᵖ, Nonempty ((F.obj X) ≃+ (ℕ →₀ X))) := by
  haveI : Countable Rᵐᵒᵖ := Countable.of_equiv R MulOpposite.opEquiv
  obtain ⟨r,hr⟩ := exists_surjective_nat Rᵐᵒᵖ
  exact ⟨embedding r, inferInstance, embedding_full r hr, inferInstance, embedding_short_exact r,
    fun X _ => cyclic r hr X, fun X => copies r X⟩

end Five
end

/-! # Transfer of direct-sum isomorphisms -/

noncomputable section
namespace Five
open Finsupp
universe u v
variable {S : Type u} [Ring S] {X Y : Type v}
  [AddCommGroup X] [AddCommGroup Y] [Module S X] [Module S Y]

def split (r : ℕ → S) (X : Type v) [AddCommGroup X] [Module S X] (n : ℕ) :
    SpaceOf r (Fin n → X) →ₗ[ZG] (Fin n → SpaceOf r X) :=
  LinearMap.pi fun i => induced r (LinearMap.proj i)

theorem split_bijective (r : ℕ → S) (X : Type v) [AddCommGroup X] [Module S X] (n : ℕ) :
    Function.Bijective (split r X n) := by
  constructor
  · intro x y h
    apply space_ext
    intro p i
    funext j
    exact congrArg (fun z : Fin n → SpaceOf r X => (put (machine r X)).symm (z j) p i) h
  · intro y
    refine ⟨∑ i : Fin n, induced r (LinearMap.single S (fun _ => X) i) (y i), ?_⟩
    rw [map_sum]
    funext j
    rw [Finset.sum_apply]
    apply space_ext
    intro p k
    rw [map_sum, Finsupp.finset_sum_apply, Finsupp.finset_sum_apply]
    change (∑ i : Fin n,
      (LinearMap.single S (fun _ : Fin n => X) i ((put (machine r X)).symm (y i) p k)) j) = _
    simp only [LinearMap.single_apply, Pi.single_apply]
    exact Fintype.sum_ite_eq j _

def splitEquiv (r : ℕ → S) (X : Type v) [AddCommGroup X] [Module S X] (n : ℕ) :
    SpaceOf r (Fin n → X) ≃ₗ[ZG] (Fin n → SpaceOf r X) :=
  LinearEquiv.ofBijective _ (split_bijective r X n)

lemma inv_iff (r : ℕ → S) (f : X →ₗ[S] Y) (g : Y →ₗ[S] X) :
    (induced r g).comp (induced r f) = LinearMap.id ↔ g.comp f = LinearMap.id := by
  have c : (induced r g).comp (induced r f) = induced r (g.comp f) :=
    LinearMap.ext fun _ => space_ext fun _ _ => rfl
  have d : (LinearMap.id : SpaceOf r X →ₗ[ZG] SpaceOf r X) = induced r (LinearMap.id : X →ₗ[S] X) :=
    LinearMap.ext fun _ => space_ext fun _ _ => rfl
  rw [c,d]
  exact (faithful r).eq_iff

theorem iso_iff (r : ℕ → S) (hr : Function.Surjective r) :
    Nonempty (SpaceOf r X ≃ₗ[ZG] SpaceOf r Y) ↔ Nonempty (X ≃ₗ[S] Y) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f,hf⟩ := full r hr e.toLinearMap
    obtain ⟨g,hg⟩ := full r hr e.symm.toLinearMap
    refine ⟨LinearEquiv.ofLinear f g ((inv_iff r g f).mp ?_) ((inv_iff r f g).mp ?_)⟩
    · rw [hf,hg]; exact LinearMap.ext fun x => e.apply_symm_apply x
    · rw [hf,hg]; exact LinearMap.ext fun x => e.symm_apply_apply x
  · rintro ⟨e⟩
    refine ⟨LinearEquiv.ofLinear (induced r e.toLinearMap) (induced r e.symm.toLinearMap)
      ((inv_iff r _ _).mpr ?_) ((inv_iff r _ _).mpr ?_)⟩
    · exact LinearMap.ext fun x => e.apply_symm_apply x
    · exact LinearMap.ext fun x => e.symm_apply_apply x

theorem power_iff (r : ℕ → S) (hr : Function.Surjective r)
    (X : Type v) [AddCommGroup X] [Module S X] (m n : ℕ) :
    Nonempty ((Fin m → SpaceOf r X) ≃ₗ[ZG] (Fin n → SpaceOf r X)) ↔
      Nonempty ((Fin m → X) ≃ₗ[S] (Fin n → X)) := by
  rw [← iso_iff r hr]
  constructor
  · rintro ⟨e⟩
    exact ⟨((splitEquiv r X m).trans e).trans (splitEquiv r X n).symm⟩
  · rintro ⟨e⟩
    exact ⟨((splitEquiv r X m).symm.trans e).trans (splitEquiv r X n)⟩

theorem power_cyclic (r : ℕ → S) (hr : Function.Surjective r)
    (X : Type v) [AddCommGroup X] [Module S X] [Module.Finite S X] (n : ℕ) :
    ∃ x : Fin n → SpaceOf r X, Submodule.span ZG ({x} : Set (Fin n → SpaceOf r X)) = ⊤ := by
  obtain ⟨x,hx⟩ := cyclic r hr (Fin n → X)
  let e := splitEquiv r X n
  refine ⟨e x, top_unique ?_⟩
  intro y _
  obtain ⟨z,rfl⟩ := e.surjective y
  have hz : z ∈ Submodule.span ZG ({x} : Set (SpaceOf r (Fin n → X))) := by rw [hx]; trivial
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact Submodule.mem_span_singleton.mpr ⟨a, (map_smul e a x).symm⟩

/-- Transfer a module type from a countable ring. The existence of rings of a
given type is the separate, classical theorem of Leavitt. -/
theorem transfer_type (m n : ℕ) (S : Type u) [Ring S] [Countable S] [Nontrivial S]
    (ht : ∀ a b : ℕ, 0 < a → 0 < b →
      (Nonempty ((Fin a → S) ≃ₗ[S] (Fin b → S)) ↔
        a = b ∨ (m ≤ a ∧ m ≤ b ∧ a ≡ b [MOD n-m]))) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ZG M), Nontrivial M ∧
      (∃ v : M, Submodule.span ZG ({v} : Set M) = ⊤) ∧
      (∀ k : ℕ, ∃ v : Fin k → M, Submodule.span ZG ({v} : Set (Fin k → M)) = ⊤) ∧
      (∀ a b : ℕ, 0 < a → 0 < b →
        (Nonempty ((Fin a → M) ≃ₗ[ZG] (Fin b → M)) ↔
          a = b ∨ (m ≤ a ∧ m ≤ b ∧ a ≡ b [MOD n-m]))) := by
  obtain ⟨r,hr⟩ := exists_surjective_nat S
  obtain ⟨e⟩ := copies r S
  exact ⟨SpaceOf r S, inferInstance, inferInstance, e.symm.injective.nontrivial, cyclic r hr S,
    power_cyclic r hr S, fun a b ha hb => (power_iff r hr S a b).trans (ht a b ha hb)⟩

end Five
end

#print axioms Five.two_generators
#print axioms Five.metabelian
#print axioms Five.recover
#print axioms Five.embedding_theorem
#print axioms Five.realization_iff
#print axioms Five.power_iff
#print axioms Five.power_cyclic
#print axioms Five.transfer_type
