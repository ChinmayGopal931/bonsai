import BonsaiProof.Compression.EventAssembly
import BonsaiProof.Compression.ExhaustBound
import BonsaiProof.Compression.LeafWin
import BonsaiProof.Compression.PlantCount
import BonsaiProof.Compression.SibTwin
import BonsaiProof.Compression.TLog

/-!
# The events of `game3` that are bounded by a count of `game3`

Five events of `game3` are bounded through a notion of T6-B whose twin counts its class in
`game3` itself: the collisions of H, of T over 18 and over 53 nodes and of F at the FORS leaves,
and the preimages of the derived siblings. Each is a fresh answer of a compression query that
hits one honest value. This file states their bounds as bounds of the events, the form of the
fields of `Events` (`BonsaiProof/Compression/EventAssembly.lean`), with the bound of the
exhausted counter searches.

- `avg_treeColl_le`, `avg_sibling_le`, `avg_rootsColl_le`, `avg_otsKeyColl_le`,
  `avg_leafColl_le`: the five events, each at most `2^-160` times the count of its class in
  `game3`, plus the term of the 512-bit chaining values for T.
- `avg_anyExhausted_le`: the exhausted counter searches, at most `2^-173`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel

variable (mode : Mode) (A : Security.Compression.Adversary) {q qs : ℕ}

/-- The collisions of H at the honest nodes, by the count of the finals of H in `game3`. -/
theorem avg_treeColl_le (hA : A.QueryBound q qs) :
    avgEv mode A TreeCollEv ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if hShape x = true then 1 else 0) :=
  (avg_mono fun g => prEvent_treeColl_le (hashesAt g) mode (stdAdv g A)).trans
    (hop_tree mode A hA)

/-- The preimages of the derived siblings, by the count of their class in `game3`. -/
theorem avg_sibling_le :
    avgEv mode A SiblingEv ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if sibShape mode x = true then 1 else 0) :=
  (avg_mono fun g => prEvent_sibling_le (hashesAt g) mode (stdAdv g A)).trans
    (hop_sibling mode A)

/-- The collisions of T at the FORS public keys, by the count of the finals of T over 18 nodes
in `game3` and the term of the 512-bit chaining values. -/
theorem avg_rootsColl_le (hA : A.QueryBound q qs) :
    avgEv mode A RootsCollEv ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if tShape 18 x = true then 1 else 0) +
        ((nT q qs * nT q qs : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * nT q qs +
          (nT q qs * nT q qs : ℕ) * (1 / 2 ^ 512))) :=
  (avg_mono fun g => prEvent_rootsColl_le (hashesAt g) mode (stdAdv g A)).trans
    (hop_roots_closed mode A hA)

/-- The collisions of T at the one-time public keys, by the count of the finals of T over 53
nodes in `game3` and the term of the 512-bit chaining values. -/
theorem avg_otsKeyColl_le (hA : A.QueryBound q qs) :
    avgEv mode A OtsKeyCollEv ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if tShape 53 x = true then 1 else 0) +
        ((nT q qs * nT q qs : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * nT q qs +
          (nT q qs * nT q qs : ℕ) * (1 / 2 ^ 512))) :=
  (avg_mono fun g => prEvent_otsKeyColl_le (hashesAt g) mode (stdAdv g A)).trans
    (hop_otsKey_closed mode A hA)

/-- The collisions of F at the FORS leaves, by the count of their class in `game3`. -/
theorem avg_leafColl_le (hA : A.QueryBound q qs) :
    avgEv mode A LeafCollEv ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if fShape x = true then 1 else 0) :=
  (avg_mono fun g => prEvent_leafColl_le (hashesAt g) mode (stdAdv g A)).trans
    (hop_leaf mode A hA)

/-- The exhausted counter searches. -/
theorem avg_anyExhausted_le : avgEv mode A AnyExhaustedEv ≤ 1 / 2 ^ 173 := by
  rw [avgEv, avg_congr fun g => prEvent_anyExhausted (hashesAt g) mode (stdAdv g A)]
  exact hop_exhaustion mode

end BonsaiProof.Compression
