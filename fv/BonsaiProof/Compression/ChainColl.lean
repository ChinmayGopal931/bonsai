import BonsaiProof.Compression.LeafWin

/-!
# The chain collisions of `game3`: the memo class, the class and the hit of the twin

The twin of `plantRed` (`plantTwin`) with the memo class `clsC mode`: F at the chain steps of the
one-time keys in the built slice of the mode. Its second stage answers every such call from the
trace of the first stage, so its honest hashes make no final compression of F with the block of
such an address. A chain step of a one-time key outside the built slice is an honest call that
`allStructure` does not evaluate, so the memo class depends on the mode, and so does the memo
condition (`MemoOkAt`, in the place of `MemoOk`).

A win of the twin shows, in the trace of the logged verification, an evaluation of F at a live
chain address and a node that the first stage did not evaluate, with the value of the first
evaluation of F at that address in the first stage. As for the FORS leaves
(`BonsaiProof/Compression/LeafHit.lean`), its final compression is in the table after the second
stage and not after the first, and its answer hits that value.

- `LiveChain mode A`: `A` is the address of a chain step of a one-time key in the built slice.
- `chain_evaluated`, `clsC`, `memoOkAt_clsC`: the memo class.
- `MemoOkAt`, `simulateQ_evalAt_plantTwin_at`, `prEvent_outP_eq_at`, `plantCountW_le_at`: the
  twin under a table and its count, for a memo class of one mode.
- `cShape`, `udShape_of_cShape`, `safePtC_of_clsC`: the class of the hit, inside
  `udShape chainK`; every call outside the memo class is at a safe point of it.
- `hitC`, `prEvent_hitC_le`, `PWinC`, `prEvent_pWinC_le`: **a win of the twin has probability at
  most `2^-160` times the class count of the twin.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The live chain addresses -/

/-- The address of a chain step of a one-time key in the built slice of the mode. -/
def LiveChain (mode : Mode) (A : Address) : Prop :=
  ∃ (p : Position) (i s : ℕ), A = p.chainStep i s ∧ p.leaf.toNat < 2 ^ builtHeight mode p.layer

theorem chainK_of_liveChain {mode : Mode} {A : Address} (h : LiveChain mode A) : chainK A := by
  obtain ⟨p, i, s, rfl, -⟩ := h
  rfl

/-- The address of a chain step determines the layer and the leaf of the position. -/
theorem chainStep_layer_leaf {p p' : Position} {i i' s s' : ℕ}
    (h : p.chainStep i s = p'.chainStep i' s') : p.layer = p'.layer ∧ p.leaf = p'.leaf := by
  have h1 := congrArg (fun A : Address => A.layer.toNat) h
  have h2 := congrArg Address.a h
  simp only [Position.chainStep, Position.address] at h1 h2
  refine ⟨Fin.ext ?_, h2⟩
  have hp := p.layer.isLt
  have hp' := p'.layer.isLt
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at h1
  simp only [numLayers] at hp hp'
  omega

/-- A chain step of a live chain address is live. -/
theorem live_of_liveChain {mode : Mode} {p : Position} {i s : ℕ}
    (h : LiveChain mode (p.chainStep i s)) : p.leaf.toNat < 2 ^ builtHeight mode p.layer := by
  obtain ⟨p', i', s', e, hl⟩ := h
  obtain ⟨e1, e2⟩ := chainStep_layer_leaf e
  rw [e1, e2]
  exact hl

/-! ## The memo class -/

/-- **`allStructure` evaluates every chain step of a one-time key in the built slice.** -/
theorem chain_evaluated (H : Hashes Id) (k : Seeds) (p : Position) {i s : ℕ} (hi : i < 53)
    (hs : s < chainSteps) (hl : p.leaf.toNat < 2 ^ builtHeight k.mode p.layer) :
    Evaluated (trace (allStructure H.logging k))
      (.F k.S (p.chainStep i s) (Honest.chainValue H k p i s)) := by
  refine (runs_allStructure H k).evaluated ⟨p, Or.inr (Or.inl ⟨p.leaf.toNat, hl, ?_⟩)⟩
  have hp : ({ p with leaf := p.leaf.toNat.toUInt32 } : Position) = p := by
    cases p
    simp
  rw [hp]
  exact Or.inr ⟨⟨i, hi⟩, s, hs, rfl⟩

/-- **The memo class**: the points of the calls of F at a live chain address of the mode. -/
noncomputable def clsC (mode : Mode) (p : Point) : Bool :=
  @decide (∃ c : Call, p = c.point ∧ ∃ S A X, c = .F S A X ∧ LiveChain mode A)
    (Classical.propDecidable _)

theorem clsC_F (mode : Mode) (S : Node) {A : Address} (X : Node) (h : LiveChain mode A) :
    clsC mode (Call.F S A X).point = true :=
  @decide_eq_true _ (Classical.propDecidable _) ⟨_, rfl, S, A, X, rfl, h⟩

theorem clsC_tweaked (mode : Mode) (p : Point) (h : clsC mode p = true) :
    ∃ c : Call, p = c.point ∧ IsTweaked c := by
  obtain ⟨c, e, S, A, X, rfl, -⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact ⟨_, e, Or.inl rfl⟩

theorem clsC_evaluated (mode : Mode) (H : Hashes Id) (S : Node) (c : Call)
    (h : clsC mode c.point = true) (hc : HonestCall H (seeds0 mode S) c) :
    Evaluated (trace (allStructure H.logging (seeds0 mode S))) c := by
  obtain ⟨c', e, S', A, X, rfl, hA⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  obtain rfl := Encodings.point_injective e
  obtain ⟨p', i', s', hA', -⟩ := id hA
  cases hc with
  | otsSecret p i hi =>
    exact absurd (congrArg Address.type hA') (by simp [Position.otsSecret, Position.chainStep,
      Position.address])
  | chainStep p i s hi hs => exact chain_evaluated H _ p hi hs (live_of_liveChain hA)
  | forsSecret p x hx =>
    exact absurd (congrArg Address.type hA') (by simp [Position.forsSecret, Position.chainStep,
      Position.address])
  | forsLeaf p x hx =>
    exact absurd (congrArg Address.type hA') (by simp [Position.forsNode, Position.chainStep,
      Position.address])

/-! ## A memo class of one mode -/

/-- **A memo class of one mode**: a class of tweaked calls whose honest calls `allStructure`
evaluates for the keys of the mode. `MemoOk` asks it for every key. -/
structure MemoOkAt (mode : Mode) (cls : Point → Bool) : Prop where
  tweaked : ∀ p, cls p = true → ∃ c : Call, p = c.point ∧ IsTweaked c
  evaluated : ∀ (H : Hashes Id) (S : Node) (c : Call), cls c.point = true →
    HonestCall H (seeds0 mode S) c → Evaluated (trace (allStructure H.logging (seeds0 mode S))) c

theorem memoOkAt_clsC (mode : Mode) : MemoOkAt mode (clsC mode) :=
  ⟨clsC_tweaked mode, clsC_evaluated mode⟩

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- `simulateQ_evalAt_plantTwin` for a memo class of one mode. -/
theorem simulateQ_evalAt_plantTwin_at {cls : Point → Bool} (hm : MemoOkAt mode cls) :
    simulateQ (evalAt g) (plantTwin cls mode A) = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      (fun b => (((S, sec, sib, trOf g mode S sec sib) : PFirst), b)) <$>
        simulateQ (evalAt g) (recd (g3Stage mode A sec sib S))) := by
  unfold plantTwin
  simp only [simulateQ_bind, simulateQ_map, simulateQ_evalAt_plantFirst, bind_assoc, pure_bind]
  refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
  rw [simulateQ_evalAt_recd_plantStage g mode A hm.tweaked
    (fun S sec sib c h hc => hm.evaluated _ S c h hc) S sec sib]

end Table

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- `prEvent_outP_eq` for a memo class of one mode. -/
theorem prEvent_outP_eq_at {mc : Point → Bool} (hm : MemoOkAt mode mc) (E : RecL → Prop) :
    Pr{let z ← outP mode A mc}[E z.2.2] = Pr{let z ← out3 mode A}[E z.2] := by
  rw [outP, out3, ← avg_evalAt, ← avg_evalAt]
  refine avg_congr fun g => ?_
  rw [simulateQ_evalAt_plantTwin_at g mode A hm]
  unfold g3O
  simp only [simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind]
  have e1 : ∀ (X : ProbComp (Node × (Address → Node) × (Address → Vector UInt8 64)))
      (Y : Node × (Address → Node) × (Address → Vector UInt8 64) → ProbComp (Stage2Out × RecL)),
      Pr{let z ← X >>= fun x => (fun b => (((x.1, x.2.1, x.2.2, trOf g mode x.1 x.2.1 x.2.2) :
        PFirst), b)) <$> Y x}[E z.2.2] = Pr{let z ← X >>= Y}[E z.2] := fun X Y => by
    rw [← prEvent_map (X >>= Y) Prod.snd]
    rw [← prEvent_map (X >>= fun x => (fun b => (((x.1, x.2.1, x.2.2, trOf g mode x.1 x.2.1 x.2.2) :
        PFirst), b)) <$> Y x) (fun z => z.2.2)]
    simp only [map_bind, Functor.map_map]
  have e2 := e1 (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      pure (S, sec, sib)) fun x => simulateQ (evalAt g) (recd (g3Stage mode A x.2.1 x.2.2 x.1))
  simp only [bind_assoc, pure_bind] at e2
  exact e2

/-- `plantCountW_le` for a memo class of one mode. -/
theorem plantCountW_le_at {mc : Point → Bool} (hm : MemoOkAt mode mc) {q qs : ℕ}
    (hA : A.QueryBound q qs) {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    plantCountW mode A mc wt ≤ g3CountW mode A wt := by
  have h := tsum_mul_le_add_of_prEvent_le (outP mode A mc) (out3 mode A) (fun z => wtSum wt z.2.2)
    (fun z => wtSum wt z.2) (W * q)
    (fun z hz => (wtSum_le hW z.2.2).trans (Nat.mul_le_mul_left W (length_outP_le mode A mc hA hz)))
    0 fun j => by
      rw [prEvent_outP_eq_at mode A hm (fun L => j < wtSum wt L), add_zero]
  rw [mul_zero, add_zero] at h
  exact h

/-! ## The class -/

/-- **The class of the chain collisions of the mode**: the final compressions of BLAKE2s with the
counter 106 whose block is that of a live chain address and a node. -/
noncomputable def cShape (mode : Mode) : Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter 106) &&
      @decide (∃ (A : Address) (X : Node), LiveChain mode A ∧ x.m = fBlock A X)
        (Classical.propDecidable _)
  | .blake2b _ => false

theorem cShape_blake2b (y : Input UInt64) : cShape mode (.blake2b y) = false := rfl

theorem cShape_of_not_final {x : Input UInt32} (h : x.f = false) :
    cShape mode (.blake2s x) = false := by
  simp [cShape, h]

theorem cShape_of_counter_ne {x : Input UInt32} (h : x.t ≠ counter 106) :
    cShape mode (.blake2s x) = false := by
  simp [cShape, h]

theorem cShape_of_block {x : Input UInt32}
    (h : ∀ (A : Address) (X : Node), LiveChain mode A → x.m ≠ fBlock A X) :
    cShape mode (.blake2s x) = false := by
  unfold cShape
  rw [Bool.and_eq_false_iff]
  right
  exact @decide_eq_false _ (Classical.propDecidable _) fun ⟨A, X, hA, hm⟩ => h A X hA hm

/-- The class is inside the class of F at the chain addresses. -/
theorem udShape_of_cShape (x : Security.Compression.Query) (h : cShape mode x = true) :
    udShape chainK x = true := by
  cases x with
  | blake2b y => exact absurd h (by rw [cShape_blake2b]; simp)
  | blake2s x =>
    unfold cShape at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hf, ht⟩, hm⟩ := h
    obtain ⟨A, X, hA, hm⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hm
    exact udShape_of_block hf (of_decide_eq_true ht) (chainK_of_liveChain hA) hm

theorem safePtC_blake2b (p : Point) (hp : ∀ person input, p ≠ .blake2s person input) :
    SafePt (cShape mode) p := safePt_blake2b (cShape_blake2b mode) p hp

/-- Every call outside `clsC mode` is at a safe point of `cShape mode`. -/
theorem safePtC_of_clsC (c : Call) (h : clsC mode c.point = false) :
    SafePt (cShape mode) c.point := by
  cases c with
  | F S A X =>
    have hA : ¬ LiveChain mode A := fun hA => by
      rw [clsC_F mode S X hA] at h
      cases h
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
    rw [F_compression]
    refine safe_two _ _ _ (cShape_of_not_final mode rfl) fun _ =>
      cShape_of_block mode fun A' X' hA' e => ?_
    obtain ⟨rfl, -⟩ := fBlock_inj e
    exact hA hA'
  | G S A V c =>
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
    rw [G_compression]
    exact safe_two _ _ _ (cShape_of_not_final mode rfl) fun _ =>
      cShape_of_counter_ne mode counter_66_ne
  | H S A L R =>
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
    rw [H_compression]
    exact safe_two _ _ _ (cShape_of_not_final mode rfl) fun _ =>
      cShape_of_counter_ne mode counter_126_ne
  | T S A X => exact safePtC_blake2b mode _ fun _ _ e => by cases e
  | I R pk M => exact safePtC_blake2b mode _ fun _ _ e => by cases e
  | D R S d => exact safePtC_blake2b mode _ fun _ _ e => by cases e
  | paramHash =>
    rw [show Call.paramHash.point = Point.blake2b noPersonalization parameterBlock from rfl]
    generalize parameterBlock = b
    exact safePt_blake2b (cShape_blake2b mode) _ fun _ _ e => Point.noConfusion e
  | seed K mode' role hashP => exact safePtC_blake2b mode _ fun _ _ e => by cases e
  | randomizer prf S M c => exact safePtC_blake2b mode _ fun _ _ e => by cases e
  | sibling prf S A => exact safePtC_blake2b mode _ fun _ _ e => by cases e

/-! ## The hit -/

/-- **The hit**: the answer of a final compression of F with the block of a live chain address
and a node is the value of the first evaluation of F at that address in the first stage. -/
def hitC (a : PFirst) : (x : Security.Compression.Query) → x.Out → Prop
  | .blake2s q, u => q.f = true ∧ q.t = counter 106 ∧ ∃ (A : Address) (X : Node),
      LiveChain mode A ∧ q.m = fBlock A X ∧ first20s u = tvF a.2.2.2 a.1 A
  | .blake2b _, _ => False

theorem prEvent_hitC_le (a : PFirst) (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hitC mode a x u] ≤
      1 / 2 ^ 160 := by
  cases x with
  | blake2b q =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2s q =>
    by_cases hex : ∃ (A : Address) (X : Node), q.m = fBlock A X
    · obtain ⟨A₀, X₀, hm₀⟩ := hex
      refine (prEvent_mono _ _ (fun u : Vector UInt32 8 => first20s u = tvF a.2.2.2 a.1 A₀)
        fun u hu => ?_).trans (prEvent_first20s_le _)
      obtain ⟨-, -, A, X, -, hm, hd⟩ := hu
      obtain ⟨rfl, -⟩ := fBlock_inj (hm.symm.trans hm₀)
      exact hd
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
      obtain ⟨-, -, A, X, -, hm, -⟩ := hu
      exact hex ⟨A, X, hm⟩

theorem cShape_of_hitC (a : PFirst) (x : Security.Compression.Query) (u : x.Out)
    (h : hitC mode a x u) : cShape mode x = true := by
  cases x with
  | blake2b q => exact h.elim
  | blake2s q =>
    obtain ⟨hf, ht, A, X, hA, hm, -⟩ := h
    unfold cShape
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hf, decide_eq_true ht⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨A, X, hA, hm⟩⟩

/-- **A win of the twin**: the trace of the logged verification holds an evaluation of F at a live
chain address and a node that the trace of the first stage does not evaluate under any seed, with
the value of the first evaluation of F at that address in the first stage. -/
def PWinC (a : PFirst) (b : Stage2Out × RecL) : Prop :=
  ∃ (A : Address) (X : Node), LiveChain mode A ∧
    (∀ q ∈ a.2.2.2, ∀ S', q.point ≠ (Call.F S' A X).point) ∧
    (⟨(Call.F a.1 A X).point, tvF a.2.2.2 a.1 A⟩ : Scheme.Query) ∈ b.1.2.2.2

/-- **The bound of a win of the twin**: `2^-160` times the class count of the twin. -/
theorem prEvent_pWinC_le :
    Pr{let z ← runO (plantTwin (clsC mode) mode A) OwnedCache.empty}[PWinC mode z.1.1 z.1.2] ≤
      1 / 2 ^ 160 * classCount (cShape mode) (plantTwin (clsC mode) mode A) := by
  refine prEvent_win_le (plantFirst mode) (fun a => recd (plantStage (clsC mode) mode A a))
    (hit := fun a _ => hitC mode a) (fun a _ x => prEvent_hitC_le mode a x)
    (fun a _ x u h => cShape_of_hitC mode a x u h)
    (fun a => allQ_run_recImpl (safe_plantStage (cShape_blake2b mode) (safePtC_of_clsC mode)
      mode A a) [])
    (PWinC mode) fun y hy z hz hw => ?_
  obtain ⟨A', X, hA, hnot, hq⟩ := hw
  have hst := mem_support_runO_of_recd hz
  obtain ⟨cv, u, -, hu, hy'⟩ := holdsF_stage2 _ _ mode A y.1.1 y.2 hst _ hq y.1.1 A' X _ rfl
  refine ⟨.blake2s ⟨cv, fBlock A' X, counter 106, true⟩, u, ?_, hu, rfl, rfl, A', X, hA, rfl,
    hy'.symm⟩
  by_contra hne
  obtain ⟨q, hqm, S', hqp⟩ := cache_plantFirstF mode hy cv A' X hne
  exact hnot q hqm S' hqp

end BonsaiProof.Compression
