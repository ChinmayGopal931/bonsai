import BonsaiProof.Compression.ChainColl
import BonsaiProof.Compression.EventAssembly

/-!
# The chain collisions of `game3` in the compression model: `Events.chain`

A chain collision of `game3` (`ChainCollEv`) is a forged call of F at the address of an honest
chain step on the path of the forgery, with another node and the same value. The address is a
chain step of a one-time key in the built slice (`PathCall.chain` carries `Live`), so it is a
live chain address. The trace of the first stage of the twin with the memo class `clsC mode`
holds the honest call and no other call of F at that address; the verification of the forgery
evaluates the forged call, with the value of the first evaluation of F at the address in that
trace: a win of the twin (`PWinC`). No reduction is used: the collision is taken from the event.

- `digit_hk`, `forgedCall_of_hk`: a forged call under the deterministic signer's family is a
  forged call under the hash family.
- `firstF_eq_of_evaluated`, `tvF_eq_of_evaluated`: the first evaluation of F at the address of an
  honest call that the trace of `allStructure` evaluates.
- `pWinC_of_chainColl`: **a chain collision on an outcome of `game3` is a win of the twin.**
- `prEvent_chainColl_le_twin`, `avg_chainColl_le_twin`, `avg_chainColl_le`: **`Events.chain`**,
  `2^-160` times the count of `udShape chainK` in `game3`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The forged calls under the deterministic signer's family -/

section Agree

variable (H : Hashes Id) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
  (J : UInt32) (indices : Vector ℕ 18) (σ : Signature)

/-- The digits of a layer are the same under the deterministic signer's family. -/
theorem digit_hk (ℓ : Fin 3) (i : Fin 53) :
    Forged.digit (hk H S sec sib) S (pathPos J ℓ)
        (Forged.signed (hk H S sec sib) S J indices σ ℓ) (sigLayer σ ℓ) i =
      Forged.digit H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) i := by
  have hf := agreeOn_hk_forged H S sec sib J indices σ
  have hg := agreeOn_hk_digit H S sec sib J indices σ
  unfold Forged.digit
  rw [digitHash_congr hg ℓ (signed_congr hf hg ℓ)]

/-- **A forged call under the deterministic signer's family is a forged call under the hash
family.** -/
theorem forgedCall_of_hk {c : Call} (h : ForgedCall (hk H S sec sib) S J indices σ c) :
    ForgedCall H S J indices σ c := by
  have hf := agreeOn_hk_forged H S sec sib J indices σ
  have hg := agreeOn_hk_digit H S sec sib J indices σ
  cases h with
  | tree ℓ j =>
    rw [treeChildren_hk]
    exact .tree ℓ j
  | otsKey ℓ =>
    rw [chainEnds_congr hf hg ℓ (signed_congr hf hg ℓ)]
    exact .otsKey ℓ
  | chain ℓ i s ge lt =>
    rw [chainValue_congr hf hg ℓ (signed_congr hf hg ℓ) i s lt.le]
    exact .chain ℓ i s (by rwa [digit_hk] at ge) lt
  | forsTree t j =>
    rw [forsChildren_hk]
    exact .forsTree t j
  | forsLeaf t => exact .forsLeaf t
  | forsRoots =>
    have hr : Forged.forsRoots (hk H S sec sib) S (pathPos J 0) indices σ.fors =
        Forged.forsRoots H S (pathPos J 0) indices σ.fors := by
      unfold Forged.forsRoots
      exact congrArg Vector.ofFn (funext fun t => forsNode_congr hf t forsHeight le_rfl)
    rw [hr]
    exact .forsRoots

end Agree

/-! ## The first evaluation of F at an honest address -/

section Honest

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- The first evaluation of F at the address of an honest call that the trace of `allStructure`
evaluates. -/
theorem firstF_eq_of_evaluated {A : Address} {X : Node}
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.F S A X))
    (hev : Evaluated (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) (.F S A X)) :
    firstF (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A = some X := by
  obtain ⟨q₀, hq₀, hp₀⟩ := hev
  have hsome : (firstF (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A).isSome := by
    unfold firstF
    rw [List.findSome?_isSome_iff]
    exact ⟨q₀, Array.mem_toList_iff.mpr hq₀, by rw [fArg_of_point S hp₀]; rfl⟩
  obtain ⟨X', hX'⟩ := Option.isSome_iff_exists.mp hsome
  have hX'' := hX'
  unfold firstF at hX''
  obtain ⟨q, hq, hv⟩ := List.exists_of_findSome?_eq_some hX''
  obtain ⟨-, eX⟩ := fEntry_eq H mode S sec sib hc (Array.mem_toList_iff.mp hq)
    (point_of_fArg S hv)
  rw [hX', eX]

/-- The value of the first evaluation of F at the address of an honest call that the trace of
`allStructure` evaluates, at an address where the deterministic signer's family is the hash
family. -/
theorem tvF_eq_of_evaluated {A : Address} {X : Node}
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.F S A X))
    (hev : Evaluated (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) (.F S A X))
    (hF : ((hk H S sec sib).F S A X).run = (H.F S A X).run) :
    tvF (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A = (H.F S A X).run := by
  unfold tvF
  rw [firstF_eq_of_evaluated H mode S sec sib hc hev]
  have e := ofTrace_query (trace_correct (natural_allStructure (seeds0 mode S)) (hk H S sec sib))
    hev
  change (pure ((lookup _ (Call.F S A X).point).getD default) : Id Node) =
    (hk H S sec sib).F S A X at e
  exact (congrArg Id.run e).trans hF

end Honest

/-! ## A chain collision is a win of the twin -/

/-- **A chain collision on an outcome of `game3`** is a win of the twin with the trace of
`allStructure` under the deterministic signer's family. -/
theorem pWinC_of_chainColl (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M sig : Bytes) (signed : QueryLog signSpec)
    (cache : prfSpec.QueryCache)
    (h : ChainCollEv H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩) :
    ∃ (A : Address) (X : Node), LiveChain mode A ∧
      (∀ q ∈ trace (allStructure (hk H S sec sib).logging (seeds0 mode S)), ∀ S',
        q.point ≠ (Call.F S' A X).point) ∧
      (⟨(Call.F S A X).point,
        tvF (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A⟩ :
          Scheme.Query) ∈
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 := by
  obtain ⟨hwin, σ, hσ, honest, forged, hcol, hpath, hforged, S₀, A₀, X₀, rfl, hty⟩ := h
  have hv : (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run = true := by
    change ((verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M) =
      true at hwin
    simp only [Bool.and_eq_true] at hwin
    exact hwin.1
  have hσ' : Signature.decode sig = some σ := hσ
  obtain ⟨pk', σ', hpk, hσ'', hver⟩ := verifyMsg_run_true H _ _ _ hv
  rw [SpecLemmas.PublicKey.decode_encode] at hpk
  obtain rfl := Option.some.inj hpk
  rw [hσ'] at hσ''
  obtain rfl := Option.some.inj hσ''
  have htr : ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 =
      trace (verifySignature H.logging ⟨S, root⟩ M σ) := by
    unfold verifyMsg trace
    rw [SpecLemmas.PublicKey.decode_encode, hσ']
  have hcor : ∀ q ∈ ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2,
      Correct H q :=
    trace_correct (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig)
      ⟨fun F H => map_verifyMsg F H _ M sig⟩ H
  cases hpath with
  | forsLeaf x hx => exact absurd hty (by simp [Position.forsNode, Position.address])
  | chain ℓ i s hs live =>
    cases hcol with
    | F _ _ _ X' ne eq =>
      have hhon : HonestCall (hk H S sec sib) (seeds0 mode S)
          (.F S ((pathPos (positionJ (messageDigest H σ.R ⟨S, root⟩ M).run) ℓ).chainStep i s)
            (Honest.chainValue (hk H S sec sib) (seeds0 mode S)
              (pathPos (positionJ (messageDigest H σ.R ⟨S, root⟩ M).run) ℓ) i s)) :=
        .chainStep _ i s i.isLt hs
      have hev := chain_evaluated (hk H S sec sib) (seeds0 mode S) _ i.isLt hs live
      have hfH := forgedCall_of_hk H S sec sib _ _ σ hforged
      obtain ⟨q, hq, hpt⟩ := forged_evaluated H ⟨S, root⟩ M σ hver hfH
      rw [← htr] at hq
      refine ⟨_, X', ⟨_, i, s, rfl, live⟩, fun q' hq' S' hp' => ?_, ?_⟩
      · obtain ⟨-, eX⟩ := fEntry_eq H mode S sec sib hhon hq' hp'
        exact ne eX
      · have hc := hcor q hq
        obtain ⟨pt, out⟩ := q
        dsimp only at hpt
        subst hpt
        have hout : out = tvF (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S
            ((pathPos (positionJ (messageDigest H σ.R ⟨S, root⟩ M).run) ℓ).chainStep i s) := by
          rw [tvF_eq_of_evaluated H mode S sec sib hhon hev (Wots.hk_chainStep H S sec sib _ _ _ _)]
          refine hc.trans ?_
          refine (Wots.hk_chainStep H S sec sib _ _ _ _).symm.trans ?_
          exact (congrArg Id.run eq).trans (Wots.hk_chainStep H S sec sib _ _ _ _)
        rw [hout] at hq
        exact hq

/-! ## Under a table -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- **Under a table, a chain collision of `game3` is at most a win of the twin.** -/
theorem prEvent_chainColl_le_twin :
    Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[ChainCollEv (hashesAt g) mode o ∧
        ¬ AnyExhaustedEv (hashesAt g) mode o] ≤
      Pr{let w ← simulateQ (evalAt g) (plantTwin (clsC mode) mode A)}[PWinC mode w.1 w.2] := by
  have hR : Pr{let w ← simulateQ (evalAt g) (plantTwin (clsC mode) mode A)}[PWinC mode w.1 w.2] =
      Pr{let x ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S))}[PWinC mode x.1 (x.2, [])] := by
    have hd : (fun w : PFirst × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
        simulateQ (evalAt g) (plantTwin (clsC mode) mode A) = (do
          let S ← ($ᵗ Node : ProbComp Node)
          let sec ← ($ᵗ (Address → Node) : ProbComp _)
          let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
          (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
            simulateQ (evalAt g) (g3Stage mode A sec sib S)) := by
      rw [simulateQ_evalAt_plantTwin_at g mode A (memoOkAt_clsC mode)]
      simp only [map_bind, Functor.map_map]
      refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
      conv_rhs => rw [← fst_recd (g3Stage mode A sec sib S), simulateQ_map, Functor.map_map]
    rw [← hd, prEvent_map]
    rfl
  rw [hR, game3_eq_x3, prEvent_map]
  have hX : (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S)) =
      (fun x => (((x.1, x.2.1, x.2.2.1, trOf g mode x.1 x.2.1 x.2.2.1) : PFirst),
        ((root3 g mode x.1 x.2.1 x.2.2.1, x.2.2.2,
        ((verifyMsg (hashesAt g).logging (PublicKey.encode ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩)
          x.2.2.2.1.1.1 x.2.2.2.1.1.2).run #[]).run) : Stage2Out))) <$> x3 g mode A := by
    unfold x3
    simp only [simulateQ_evalAt_g3Stage, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind]
  rw [hX, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun x _ h => ?_
  obtain ⟨a, X, hA, h1, h2⟩ :=
    pWinC_of_chainColl (hashesAt g) mode x.1 x.2.1 x.2.2.1 _ _ _ _ _ h.1
  exact ⟨a, X, hA, h1, h2⟩

end Table

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- The average probability of a chain collision of `game3` is at most `2^-160` times the class
count of the twin. -/
theorem avg_chainColl_le_twin :
    avgEv mode A (fun H mode o => ChainCollEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
      1 / 2 ^ 160 * classCount (cShape mode) (plantTwin (clsC mode) mode A) := by
  refine (avg_mono fun g => prEvent_chainColl_le_twin g mode A).trans ?_
  rw [avg_evalAt, run'_implR_eq, prEvent_map]
  exact prEvent_pWinC_le mode A

/-- **`Events.chain`: the chain collisions of `game3` in the compression model**, with the
recorded count of `game3` of the final compressions of F at a chain address. -/
theorem avg_chainColl_le {q qs : ℕ} (hA : A.QueryBound q qs) :
    avgEv mode A (fun H mode o => ChainCollEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if udShape chainK x = true then 1 else 0) :=
  (avg_chainColl_le_twin mode A).trans (mul_le_mul_right
    ((classCount_plantTwin_le mode A (clsC mode) (cShape mode)).trans
      ((plantCountW_le_at mode A (memoOkAt_clsC mode) hA (W := 1) fun x => by split <;> simp).trans
        (g3CountW_mono mode A fun x => by
          by_cases hx : cShape mode x = true
          · simp [hx, udShape_of_cShape mode x hx]
          · simp [hx]))) _)

end BonsaiProof.Compression
