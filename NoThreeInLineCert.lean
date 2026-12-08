namespace NoThreeInLineCert

structure Point where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- Standard collinearity predicate on grid points using exact `Int` cross product. -/
def Collinear (p q r : Point) : Prop :=
  ((q.x : Int) - (p.x : Int)) * ((r.y : Int) - (p.y : Int)) =
  ((q.y : Int) - (p.y : Int)) * ((r.x : Int) - (p.x : Int))

/-- All points lie in the `n × n` grid `{0, ..., n - 1}^2`. -/
def InGrid (n : Nat) (pts : List Point) : Prop :=
  ∀ p ∈ pts, p.x < n ∧ p.y < n

/-- All points in the list are pairwise distinct (`Nodup`). -/
def PairwiseDistinct : List Point → Prop
  | [] => True
  | p :: ps => (∀ q ∈ ps, p ≠ q) ∧ PairwiseDistinct ps

/-- Textbook order-independent no-three-in-line property. -/
def NoThreeCollinear (pts : List Point) : Prop :=
  ∀ p ∈ pts, ∀ q ∈ pts, ∀ r ∈ pts,
    p ≠ q → p ≠ r → q ≠ r → ¬ Collinear p q r

/-- Strict lexicographic order on points. -/
def LexLt (p q : Point) : Prop :=
  p.x < q.x ∨ (p.x = q.x ∧ p.y < q.y)

/-- Exact signed cross product `(q - p) × (r - p)`. -/
def crossInt (p q r : Point) : Int :=
  ((q.x : Int) - (p.x : Int)) * ((r.y : Int) - (p.y : Int)) -
  ((q.y : Int) - (p.y : Int)) * ((r.x : Int) - (p.x : Int))

/-- Strict radial order around `p`: `(q - p) × (r - p) > 0`. -/
def CrossPos (p q r : Point) : Prop :=
  0 < crossInt p q r

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem int_mul_nonneg_nat (m : Nat) {b : Int} (hb : 0 ≤ b) :
    0 ≤ (m : Int) * b := by
  induction m with
  | zero =>
    change (0 : Int) ≤ (0 : Int) * b
    rw [Int.zero_mul]
    omega
  | succ m ih =>
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hsucc, Int.add_mul, Int.one_mul]
    omega

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | ofNat m =>
    change 0 ≤ (m : Int) * b
    exact int_mul_nonneg_nat m hb
  | negSucc _ => omega

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ha1 : 0 ≤ a - 1 := by omega
  have hmul : 0 ≤ (a - 1) * b := int_mul_nonneg ha1 (by omega)
  rw [Int.sub_mul, Int.one_mul] at hmul
  omega

private theorem int_pos_of_mul_pos_right {a b : Int} (ha : 0 < a) (hab : 0 < a * b) : 0 < b :=
  if hb : 0 < b then hb
  else False.elim (by
    have hneg : 0 ≤ -b := by omega
    have hmul : 0 ≤ a * (-b) := int_mul_nonneg (by omega) hneg
    rw [Int.mul_neg] at hmul
    omega)

theorem lexLt_trans {p q r : Point} (hpq : LexLt p q) (hqr : LexLt q r) : LexLt p r := by
  rcases hpq with hx1 | ⟨hx1, hy1⟩ <;> rcases hqr with hx2 | ⟨hx2, hy2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

theorem lexLt_ne {p q : Point} (h : LexLt p q) : p ≠ q := by
  intro heq
  subst heq
  rcases h with hx | ⟨_, hy⟩ <;> omega

private theorem lexLt_to_int {p q : Point} (h : LexLt p q) :
    0 < (q.x : Int) - (p.x : Int) ∨
    ((q.x : Int) - (p.x : Int) = 0 ∧ 0 < (q.y : Int) - (p.y : Int)) := by
  rcases h with hx | ⟨hx, hy⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem int_crossPos_trans {a1 b1 a2 b2 a3 b3 : Int}
    (h1 : 0 < a1 ∨ (a1 = 0 ∧ 0 < b1))
    (h2 : 0 < a2 ∨ (a2 = 0 ∧ 0 < b2))
    (h3 : 0 < a3 ∨ (a3 = 0 ∧ 0 < b3))
    (h12 : 0 < a1 * b2 - b1 * a2)
    (h23 : 0 < a2 * b3 - b2 * a3) :
    0 < a1 * b3 - b1 * a3 := by
  have ha2_nn : 0 ≤ a2 := by rcases h2 with h | ⟨h, _⟩ <;> omega
  have ha3_nn : 0 ≤ a3 := by rcases h3 with h | ⟨h, _⟩ <;> omega
  have ha1_pos : 0 < a1 := by
    rcases h1 with hx | ⟨hx, hy⟩
    · exact hx
    · have hle : 0 ≤ b1 * a2 := int_mul_nonneg (by omega) ha2_nn
      rw [hx, Int.zero_mul] at h12
      omega
  have ha2_pos : 0 < a2 := by
    rcases h2 with hx | ⟨hx, hy⟩
    · exact hx
    · have hle : 0 ≤ b2 * a3 := int_mul_nonneg (by omega) ha3_nn
      rw [hx, Int.zero_mul] at h23
      omega
  have hid : a2 * (a1 * b3 - b1 * a3) =
      a3 * (a1 * b2 - b1 * a2) + a1 * (a2 * b3 - b2 * a3) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have e1 : a2 * (a1 * b3) = a1 * (a2 * b3) := by
      rw [← Int.mul_assoc, Int.mul_comm a2 a1, Int.mul_assoc]
    have e2 : a2 * (b1 * a3) = a2 * (a3 * b1) := by
      rw [Int.mul_comm b1 a3]
    have e3 : a3 * (a1 * b2) = a1 * (a3 * b2) := by
      rw [← Int.mul_assoc, Int.mul_comm a3 a1, Int.mul_assoc]
    have e4 : a3 * (b1 * a2) = a2 * (a3 * b1) := by
      rw [Int.mul_comm b1 a2, ← Int.mul_assoc, Int.mul_comm a3 a2, Int.mul_assoc]
    have e5 : a1 * (b2 * a3) = a1 * (a3 * b2) := by
      rw [Int.mul_comm b2 a3]
    rw [e1, e2, e3, e4, e5]
    omega
  have ht1 : 0 ≤ a3 * (a1 * b2 - b1 * a2) := int_mul_nonneg ha3_nn (by omega)
  have ht2 : 0 < a1 * (a2 * b3 - b2 * a3) := int_mul_pos ha1_pos h23
  have hlhs : 0 < a2 * (a1 * b3 - b1 * a3) := by omega
  exact int_pos_of_mul_pos_right ha2_pos hlhs

/-- **Core Algebraic Theorem (Half-Plane Radial Transitivity):**
For points strictly after `p` in lexicographic order, positive cross product is transitive. -/
theorem crossPos_trans {p q r s : Point}
    (hpq : LexLt p q) (hpr : LexLt p r) (hps : LexLt p s)
    (hqr : CrossPos p q r) (hrs : CrossPos p r s) :
    CrossPos p q s :=
  int_crossPos_trans (lexLt_to_int hpq) (lexLt_to_int hpr) (lexLt_to_int hps) hqr hrs

theorem not_collinear_of_crossPos {p q r : Point} (h : CrossPos p q r) :
    ¬ Collinear p q r := by
  intro hcol
  unfold CrossPos crossInt at h
  unfold Collinear at hcol
  omega

theorem collinear_swap_23 {p q r : Point} (h : Collinear p q r) : Collinear p r q := by
  unfold Collinear at *
  rw [Int.mul_comm ((r.x : Int) - (p.x : Int)), Int.mul_comm ((r.y : Int) - (p.y : Int))]
  exact h.symm

private theorem int_collinear_swap_12 {px py qx qy rx ry : Int}
    (h : (qx - px) * (ry - py) = (qy - py) * (rx - px)) :
    (px - qx) * (ry - qy) = (py - qy) * (rx - qx) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub] at h ⊢
  rw [Int.mul_comm qy rx, Int.mul_comm qy px, Int.mul_comm py rx, Int.mul_comm py px] at h
  rw [Int.mul_comm py rx, Int.mul_comm py qx, Int.mul_comm qy rx, Int.mul_comm qy qx]
  omega

theorem collinear_swap_12 {p q r : Point} (h : Collinear p q r) : Collinear q p r :=
  int_collinear_swap_12 h

/-- Binary search tree ordered strictly by radial slope around a pivot point. -/
inductive SlopeTree where
  | empty : SlopeTree
  | node (pt : Point) (left : SlopeTree) (right : SlopeTree) : SlopeTree
  deriving Repr

def InTree (q : Point) : SlopeTree → Prop
  | .empty => False
  | .node u l r => q = u ∨ InTree q l ∨ InTree q r

def ptEqBool (p q : Point) : Bool :=
  decide (p = q)

def lexLtBool (p q : Point) : Bool :=
  decide (p.x < q.x ∨ (p.x = q.x ∧ p.y < q.y))

def crossPosBool (p q r : Point) : Bool :=
  decide (0 < crossInt p q r)

private theorem of_ptEqBool {p q : Point} (h : ptEqBool p q = true) : p = q := by
  unfold ptEqBool at h
  exact of_decide_eq_true h

private theorem of_lexLtBool {p q : Point} (h : lexLtBool p q = true) : LexLt p q := by
  unfold lexLtBool at h
  unfold LexLt
  exact of_decide_eq_true h

private theorem of_crossPosBool {p q r : Point} (h : crossPosBool p q r = true) :
    CrossPos p q r := by
  unfold crossPosBool at h
  unfold CrossPos
  exact of_decide_eq_true h

def optCrossLo (p : Point) (lo : Option Point) (u : Point) : Bool :=
  match lo with
  | none => true
  | some a => crossPosBool p a u

def optCrossHi (p : Point) (hi : Option Point) (u : Point) : Bool :=
  match hi with
  | none => true
  | some b => crossPosBool p u b

/-- Verifies in `O(|t|)` cross products that `t` is strictly radially ordered around `p`. -/
def checkSlopeTree (p : Point) (lo hi : Option Point) : SlopeTree → Bool
  | .empty => true
  | .node u l r =>
    lexLtBool p u &&
    optCrossLo p lo u &&
    optCrossHi p hi u &&
    checkSlopeTree p lo (some u) l &&
    checkSlopeTree p (some u) hi r

/-- Verifies membership in `O(depth t)` cross products via radial binary search. -/
def memSlopeTree (p q : Point) : SlopeTree → Bool
  | .empty => false
  | .node u l r =>
    match ptEqBool q u with
    | true => true
    | false =>
      match crossPosBool p q u with
      | true => memSlopeTree p q l
      | false => memSlopeTree p q r

theorem memSlopeTree_sound (p q : Point) : ∀ t : SlopeTree,
    memSlopeTree p q t = true → InTree q t
  | .empty, h => by cases h
  | .node u l r, h => by
    dsimp only [memSlopeTree] at h
    cases h1 : ptEqBool q u
    · rw [h1] at h
      dsimp only at h
      cases h2 : crossPosBool p q u
      · rw [h2] at h
        dsimp only at h
        exact Or.inr (Or.inr (memSlopeTree_sound p q r h))
      · rw [h2] at h
        dsimp only at h
        exact Or.inr (Or.inl (memSlopeTree_sound p q l h))
    · exact Or.inl (of_ptEqBool h1)

theorem checkSlopeTree_bounds (p : Point) :
    ∀ (lo hi : Option Point) (t : SlopeTree),
      (∀ a, lo = some a → LexLt p a) →
      (∀ b, hi = some b → LexLt p b) →
      checkSlopeTree p lo hi t = true →
      ∀ q, InTree q t →
        LexLt p q ∧
        (∀ a, lo = some a → CrossPos p a q) ∧
        (∀ b, hi = some b → CrossPos p q b)
  | _, _, .empty, _, _, _, _, hq => by cases hq
  | lo, hi, .node u l r, hlo_lex, hhi_lex, h, q, hq => by
    dsimp only [checkSlopeTree] at h
    have hr := bool_and_right h
    have h4 := bool_and_left h
    have hl := bool_and_right h4
    have h3 := bool_and_left h4
    have hhi := bool_and_right h3
    have h2 := bool_and_left h3
    have hlo := bool_and_right h2
    have hlex := bool_and_left h2
    have hlex_u : LexLt p u := of_lexLtBool hlex
    rcases hq with hqu_eq | hql | hqr
    · rw [hqu_eq]
      refine ⟨hlex_u, ?_, ?_⟩
      · intro a ha
        subst ha
        dsimp only [optCrossLo] at hlo
        exact of_crossPosBool hlo
      · intro b hb
        subst hb
        dsimp only [optCrossHi] at hhi
        exact of_crossPosBool hhi
    · have hhi_l : ∀ b, some u = some b → LexLt p b := fun b hb => by cases hb; exact hlex_u
      have ⟨hql_lex, hql_lo, hql_u⟩ := checkSlopeTree_bounds p lo (some u) l hlo_lex hhi_l hl q hql
      refine ⟨hql_lex, hql_lo, ?_⟩
      intro b hb
      have hub : CrossPos p u b := by
        subst hb
        dsimp only [optCrossHi] at hhi
        exact of_crossPosBool hhi
      exact crossPos_trans hql_lex hlex_u (hhi_lex b hb) (hql_u u rfl) hub
    · have hlo_r : ∀ a, some u = some a → LexLt p a := fun a ha => by cases ha; exact hlex_u
      have ⟨hqr_lex, hqr_u, hqr_hi⟩ := checkSlopeTree_bounds p (some u) hi r hlo_r hhi_lex hr q hqr
      refine ⟨hqr_lex, ?_, hqr_hi⟩
      intro a ha
      have hau : CrossPos p a u := by
        subst ha
        dsimp only [optCrossLo] at hlo
        exact of_crossPosBool hlo
      exact crossPos_trans (hlo_lex a ha) hlex_u hqr_lex hau (hqr_u u rfl)

theorem checkSlopeTree_noCollinear (p : Point) :
    ∀ (lo hi : Option Point) (t : SlopeTree),
      (∀ a, lo = some a → LexLt p a) →
      (∀ b, hi = some b → LexLt p b) →
      checkSlopeTree p lo hi t = true →
      ∀ q r, InTree q t → InTree r t → q ≠ r → ¬ Collinear p q r
  | _, _, .empty, _, _, _, _, _, hq, _, _ => by cases hq
  | lo, hi, .node u l r, hlo_lex, hhi_lex, h, q, w, hq, hw, hne => by
    dsimp only [checkSlopeTree] at h
    have hr := bool_and_right h
    have h4 := bool_and_left h
    have hl := bool_and_right h4
    have h3 := bool_and_left h4
    have h2 := bool_and_left h3
    have hlex := bool_and_left h2
    have hlex_u : LexLt p u := of_lexLtBool hlex
    have hhi_l : ∀ b, some u = some b → LexLt p b := fun b hb => by cases hb; exact hlex_u
    have hlo_r : ∀ a, some u = some a → LexLt p a := fun a ha => by cases ha; exact hlex_u
    rcases hq with hqu_eq | hql | hqr
    · rw [hqu_eq] at hne ⊢
      rcases hw with hwu_eq | hwl | hwr
      · exact absurd hwu_eq.symm hne
      · have ⟨_, _, hwu⟩ := checkSlopeTree_bounds p lo (some u) l hlo_lex hhi_l hl w hwl
        intro hcol
        exact not_collinear_of_crossPos (hwu u rfl) (collinear_swap_23 hcol)
      · have ⟨_, huw, _⟩ := checkSlopeTree_bounds p (some u) hi r hlo_r hhi_lex hr w hwr
        exact not_collinear_of_crossPos (huw u rfl)
    · rcases hw with hwu_eq | hwl | hwr
      · rw [hwu_eq]
        have ⟨_, _, hqu⟩ := checkSlopeTree_bounds p lo (some u) l hlo_lex hhi_l hl q hql
        exact not_collinear_of_crossPos (hqu u rfl)
      · exact checkSlopeTree_noCollinear p lo (some u) l hlo_lex hhi_l hl q w hql hwl hne
      · have ⟨hql_lex, _, hqu⟩ := checkSlopeTree_bounds p lo (some u) l hlo_lex hhi_l hl q hql
        have ⟨hwr_lex, huw, _⟩ := checkSlopeTree_bounds p (some u) hi r hlo_r hhi_lex hr w hwr
        exact not_collinear_of_crossPos (crossPos_trans hql_lex hlex_u hwr_lex (hqu u rfl) (huw u rfl))
    · rcases hw with hwu_eq | hwl | hwr
      · rw [hwu_eq]
        have ⟨_, huq, _⟩ := checkSlopeTree_bounds p (some u) hi r hlo_r hhi_lex hr q hqr
        intro hcol
        exact not_collinear_of_crossPos (huq u rfl) (collinear_swap_23 hcol)
      · have ⟨hqr_lex, huq, _⟩ := checkSlopeTree_bounds p (some u) hi r hlo_r hhi_lex hr q hqr
        have ⟨hwl_lex, _, hwu⟩ := checkSlopeTree_bounds p lo (some u) l hlo_lex hhi_l hl w hwl
        intro hcol
        exact not_collinear_of_crossPos
          (crossPos_trans hwl_lex hlex_u hqr_lex (hwu u rfl) (huq u rfl))
          (collinear_swap_23 hcol)
      · exact checkSlopeTree_noCollinear p (some u) hi r hlo_r hhi_lex hr q w hqr hwr hne

def checkInGrid (n : Nat) : List Point → Bool
  | [] => true
  | p :: ps => decide (p.x < n ∧ p.y < n) && checkInGrid n ps

theorem checkInGrid_sound (n : Nat) : ∀ pts : List Point,
    checkInGrid n pts = true → InGrid n pts
  | [], _, _, hp => by cases hp
  | p :: ps, h, q, hq => by
    dsimp only [checkInGrid] at h
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact of_decide_eq_true (bool_and_left h)
    · exact checkInGrid_sound n ps (bool_and_right h) q hq'

def checkLexSorted : List Point → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => lexLtBool p q && checkLexSorted (q :: rest)

theorem checkLexSorted_mem_lt : ∀ (p : Point) (ps : List Point),
    checkLexSorted (p :: ps) = true → ∀ q ∈ ps, LexLt p q
  | _, [], _, _, hq => by cases hq
  | p, r :: rest, h, q, hq => by
    dsimp only [checkLexSorted] at h
    have hpr : LexLt p r := of_lexLtBool (bool_and_left h)
    have hrest : checkLexSorted (r :: rest) = true := bool_and_right h
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hpr
    · exact lexLt_trans hpr (checkLexSorted_mem_lt r rest hrest q hq')

theorem checkLexSorted_distinct : ∀ pts : List Point,
    checkLexSorted pts = true → PairwiseDistinct pts
  | [], _ => trivial
  | [_], _ => ⟨(fun _ h => nomatch h), trivial⟩
  | p :: q :: rest, h => by
    have hlt := checkLexSorted_mem_lt p (q :: rest) h
    dsimp only [checkLexSorted] at h
    have hrest := bool_and_right h
    exact ⟨fun r hr => lexLt_ne (hlt r hr), checkLexSorted_distinct (q :: rest) hrest⟩

def checkMemList (p : Point) (t : SlopeTree) : List Point → Bool
  | [] => true
  | q :: qs => memSlopeTree p q t && checkMemList p t qs

theorem checkMemList_sound (p : Point) (t : SlopeTree) : ∀ ps : List Point,
    checkMemList p t ps = true → ∀ q ∈ ps, InTree q t
  | [], _, _, hq => by cases hq
  | r :: rest, h, q, hq => by
    dsimp only [checkMemList] at h
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact memSlopeTree_sound p q t (bool_and_left h)
    · exact checkMemList_sound p t rest (bool_and_right h) q hq'

def NoTwoCollinearWith (p : Point) : List Point → Prop
  | [] => True
  | q :: qs => (∀ r ∈ qs, ¬ Collinear p q r) ∧ NoTwoCollinearWith p qs

def NoThreeCollinearList : List Point → Prop
  | [] => True
  | p :: ps => NoTwoCollinearWith p ps ∧ NoThreeCollinearList ps

private theorem noTwoCollinearWith_of_tree (p : Point) (t : SlopeTree) :
    ∀ ps : List Point,
      checkSlopeTree p none none t = true →
      (∀ q ∈ ps, InTree q t) →
      PairwiseDistinct ps →
      NoTwoCollinearWith p ps
  | [], _, _, _ => trivial
  | q :: qs, htree, hmem, hdist => by
    refine ⟨?_, noTwoCollinearWith_of_tree p t qs htree
      (fun r hr => hmem r (List.Mem.tail q hr)) hdist.2⟩
    intro r hr
    have hqt : InTree q t := hmem q (List.Mem.head qs)
    have hrt : InTree r t := hmem r (List.Mem.tail q hr)
    have hne : q ≠ r := hdist.1 r hr
    exact checkSlopeTree_noCollinear p none none t
      (fun _ h => by cases h) (fun _ h => by cases h) htree q r hqt hrt hne

private theorem noTwoCollinearWith_unordered {p : Point} :
    ∀ {ps : List Point},
      NoTwoCollinearWith p ps →
      ∀ q ∈ ps, ∀ r ∈ ps, q ≠ r → ¬ Collinear p q r
  | [], _, _, hq, _, _, _ => by cases hq
  | x :: xs, ⟨hx, hxs⟩, q, hq, r, hr, hqr => by
    rcases List.mem_cons.mp hq with rfl | hq'
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact absurd rfl hqr
      · exact hx r hr'
    · rcases List.mem_cons.mp hr with rfl | hr'
      · intro hcol
        exact hx q hq' (collinear_swap_23 hcol)
      · exact noTwoCollinearWith_unordered hxs q hq' r hr' hqr

theorem noThreeCollinear_of_list : ∀ {pts : List Point},
    NoThreeCollinearList pts → NoThreeCollinear pts
  | [], _, _, hp, _, _, _, _, _, _, _ => by cases hp
  | x :: xs, ⟨hx, hxs⟩, p, hp, q, hq, r, hr, hpq, hpr, hqr => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd rfl hpq
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact absurd rfl hpr
        · exact noTwoCollinearWith_unordered hx q hq' r hr' hqr
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact absurd rfl hqr
        · intro hcol
          exact noTwoCollinearWith_unordered hx p hp' r hr' hpr (collinear_swap_12 hcol)
      · rcases List.mem_cons.mp hr with rfl | hr'
        · intro hcol
          exact noTwoCollinearWith_unordered hx p hp' q hq' hpq
            (collinear_swap_12 (collinear_swap_23 hcol))
        · exact noThreeCollinear_of_list hxs p hp' q hq' r hr' hpq hpr hqr

def checkAllPivots : List Point → List SlopeTree → Bool
  | [], _ => true
  | [_], _ => true
  | p :: q :: rest, t :: ts =>
    checkSlopeTree p none none t &&
    checkMemList p t (q :: rest) &&
    checkAllPivots (q :: rest) ts
  | _ :: _ :: _, [] => false

theorem checkAllPivots_cons {p q : Point} {rest : List Point}
    {t : SlopeTree} {ts : List SlopeTree}
    (ht : checkSlopeTree p none none t = true)
    (hm : checkMemList p t (q :: rest) = true)
    (hrest : checkAllPivots (q :: rest) ts = true) :
    checkAllPivots (p :: q :: rest) (t :: ts) = true := by
  dsimp only [checkAllPivots]
  rw [ht, hm, hrest]
  rfl

theorem checkAllPivots_sound : ∀ (pts : List Point) (trees : List SlopeTree),
    checkLexSorted pts = true →
    checkAllPivots pts trees = true →
    NoThreeCollinearList pts
  | [], _, _, _ => trivial
  | [_], _, _, _ => ⟨trivial, trivial⟩
  | _ :: _ :: _, [], _, h => by cases h
  | p :: q :: rest, t :: ts, hlex, hall => by
    dsimp only [checkAllPivots] at hall
    have hts := bool_and_right hall
    have h12 := bool_and_left hall
    have hmem := bool_and_right h12
    have htree := bool_and_left h12
    have hmem_fn := checkMemList_sound p t (q :: rest) hmem
    have hdist := checkLexSorted_distinct (p :: q :: rest) hlex
    have hrest_lex : checkLexSorted (q :: rest) = true := by
      dsimp only [checkLexSorted] at hlex
      exact bool_and_right hlex
    have hno2 := noTwoCollinearWith_of_tree p t (q :: rest) htree hmem_fn hdist.2
    exact ⟨hno2, checkAllPivots_sound (q :: rest) ts hrest_lex hts⟩

/-- Top-level executable certificate checker (`O(m^2 log m)` integer cross products). -/
def checkNoThreeInLine (n : Nat) (pts : List Point) (trees : List SlopeTree) : Bool :=
  checkInGrid n pts && checkLexSorted pts && checkAllPivots pts trees

theorem checkNoThreeInLine_intro {n : Nat} {pts : List Point} {trees : List SlopeTree}
    (hgrid : checkInGrid n pts = true)
    (hlex : checkLexSorted pts = true)
    (hall : checkAllPivots pts trees = true) :
    checkNoThreeInLine n pts trees = true := by
  dsimp only [checkNoThreeInLine]
  rw [hgrid, hlex, hall]
  rfl

/-- **Flagship Soundness Theorem:**
Any certificate accepted by `checkNoThreeInLine` yields a mathematically valid
no-three-in-line configuration in `{0, ..., n - 1}^2`. -/
theorem checkNoThreeInLine_sound {n : Nat} {pts : List Point} {trees : List SlopeTree}
    (h : checkNoThreeInLine n pts trees = true) :
    InGrid n pts ∧ PairwiseDistinct pts ∧ NoThreeCollinear pts := by
  dsimp only [checkNoThreeInLine] at h
  have hall := bool_and_right h
  have h12 := bool_and_left h
  have hlex := bool_and_right h12
  have hgrid := bool_and_left h12
  exact ⟨checkInGrid_sound n pts hgrid,
         checkLexSorted_distinct pts hlex,
         noThreeCollinear_of_list (checkAllPivots_sound pts trees hlex hall)⟩

/-! ### End-to-End Smoke-Test Witness (Known Classic `4 × 4` with `8` Points) -/

private def mkLeaf (p : Point) : SlopeTree := .node p .empty .empty

private def p0 : Point := ⟨0, 1⟩
private def p1 : Point := ⟨0, 2⟩
private def p2 : Point := ⟨1, 0⟩
private def p3 : Point := ⟨1, 3⟩
private def p4 : Point := ⟨2, 0⟩
private def p5 : Point := ⟨2, 3⟩
private def p6 : Point := ⟨3, 1⟩
private def p7 : Point := ⟨3, 2⟩

def witness4_pts : List Point := [p0, p1, p2, p3, p4, p5, p6, p7]

def witness4_trees : List SlopeTree :=
  [ .node p7 (.node p4 (mkLeaf p2) (mkLeaf p6)) (.node p3 (mkLeaf p5) (mkLeaf p1)),
    .node p7 (.node p4 (mkLeaf p2) (mkLeaf p6)) (.node p5 .empty (mkLeaf p3)),
    .node p7 (.node p4 .empty (mkLeaf p6)) (.node p5 .empty (mkLeaf p3)),
    .node p6 (mkLeaf p4) (.node p7 .empty (mkLeaf p5)),
    .node p7 (mkLeaf p6) (mkLeaf p5),
    .node p6 .empty (mkLeaf p7),
    mkLeaf p7 ]

theorem witness4_check : checkNoThreeInLine 4 witness4_pts witness4_trees = true := by
  decide

theorem exists_noThreeInLine_4_8 :
    ∃ pts : List Point,
      pts.length = 8 ∧ InGrid 4 pts ∧ PairwiseDistinct pts ∧ NoThreeCollinear pts :=
  ⟨witness4_pts, rfl, checkNoThreeInLine_sound witness4_check⟩

end NoThreeInLineCert

#print axioms NoThreeInLineCert.lexLt_trans
#print axioms NoThreeInLineCert.lexLt_ne
#print axioms NoThreeInLineCert.crossPos_trans
#print axioms NoThreeInLineCert.not_collinear_of_crossPos
#print axioms NoThreeInLineCert.collinear_swap_23
#print axioms NoThreeInLineCert.collinear_swap_12
#print axioms NoThreeInLineCert.memSlopeTree_sound
#print axioms NoThreeInLineCert.checkSlopeTree_bounds
#print axioms NoThreeInLineCert.checkSlopeTree_noCollinear
#print axioms NoThreeInLineCert.checkInGrid_sound
#print axioms NoThreeInLineCert.checkLexSorted_mem_lt
#print axioms NoThreeInLineCert.checkLexSorted_distinct
#print axioms NoThreeInLineCert.checkMemList_sound
#print axioms NoThreeInLineCert.noThreeCollinear_of_list
#print axioms NoThreeInLineCert.checkAllPivots_cons
#print axioms NoThreeInLineCert.checkAllPivots_sound
#print axioms NoThreeInLineCert.checkNoThreeInLine_intro
#print axioms NoThreeInLineCert.checkNoThreeInLine_sound
#print axioms NoThreeInLineCert.witness4_check
#print axioms NoThreeInLineCert.exists_noThreeInLine_4_8
