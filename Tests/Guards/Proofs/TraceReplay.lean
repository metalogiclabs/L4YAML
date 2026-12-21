import Tests.TraceEnum
import Tests.AdversarialInstantiation

/- A mirror can suggest events. Only a proof at the same input and event
   list can certify them. None means no certificate, never nonmembership. -/
namespace Tests.TraceEnum.Replay
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open Tests.AdversarialInstantiation

abbrev Reading (s : String) := {ev : List Event // TraceOf s ev}

/-- Fail the entire batch on an empty search or even one unmatched reading.
    The list is returned unchanged, so no bad row can be silently filtered. -/
def checkBatch (s : String) (pool : List (Reading s)) (raw : List (List Event)) :
    Option {xs : List (List Event) // xs = raw ∧ xs ≠ [] ∧ ∀ ev ∈ xs, TraceOf s ev} :=
  if hn : raw = [] then none
  else if h : ∀ e ∈ raw, e ∈ pool.map Subtype.val then
    some ⟨raw, rfl, hn, by
      intro ev he
      obtain ⟨r, _, hr⟩ := List.mem_map.mp (h ev he)
      exact hr ▸ r.property⟩
  else none

def certified (s : String) (pool : List (Reading s)) :=
  checkBatch s pool (traces s)

/-- Independent of the mirror's correctness or completeness. -/
lemma sound {s pool} (h : (certified s pool).isSome = true) :
    (traces s).isEmpty = false ∧ ∀ ev ∈ traces s, TraceOf s ev := by
  obtain ⟨result, _⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨eq, ne, valid⟩ := result.property
  rw [← eq]
  exact ⟨by cases hxs : result.val <;> simp_all, valid⟩

structure Refutation where
  input : String
  code : Nat
  reading : Reading input
  well : TraceWellFormed input
  refused : P260.refusedAs input code = true

lemma Refutation.consequence (r : Refutation) :
    ¬ P260.ScansAt r.code ∧ ¬ P265.IffAt r.input ∧ ¬ IffGap r.input := by
  have hm : ExactSurfaceLanguage r.input := ⟨_, r.reading.property⟩
  have hr : P265.refused r.input = true := by
    have h := r.refused
    unfold P260.refusedAs at h
    cases hs : scan r.input with
    | ok _ => simp [hs] at h
    | error _ => simp [P265.refused, parseYaml, parseYamlRaw, scanFiltered, hs]
  exact ⟨P260.not_scansAt _ _ r.refused hm r.well, P265.not_iffAt _ hr hm r.well,
    fun g => P260.gap_forces _ _ r.refused hm g r.well⟩

open P794
set_option maxHeartbeats 80000000
set_option maxRecDepth 32000

/-- #681 changes a refusal into agreement. Check the event list, including the
    empty second document, against the original, unchanged derivation. -/
def marker : Reading " -\n---" := ⟨[.beginDocument], traceOf_seqDashes⟩

lemma marker_agrees :
    (scan " -\n---").toOption.map L4YAML.Proofs.Serialization.TokenEvents.tokenEvents =
      some marker.val := by decide +kernel

#guard (certified " -\n---" [marker]).isSome && traces " -\n---" == [marker.val]

/-- The two remaining refusals, checked by kernel reduction. -/
def remaining : List Refutation :=
  [⟨"[a\n:]", 35, ⟨[], 2, streamOf fNode (by decide)⟩, member_f.2, by decide +kernel⟩,
   ⟨"?\n :", 42, ⟨[], 2, streamOf qNode (by decide)⟩, member_q.2, by decide +kernel⟩]

def survivors : List (String × Nat) :=
  (P794.members.zip P794.refuted).filter fun p => [35, 42].contains p.2

lemma retained {s k} (h : (s,k) ∈ survivors) :
    ¬ P260.ScansAt k ∧ ¬ P265.IffAt s ∧ ¬ IffGap s := by
  have eq : remaining.map (fun r => (r.input, r.code)) = survivors := rfl
  rw [← eq] at h
  obtain ⟨r, _, he⟩ := List.mem_map.mp h
  cases he
  exact r.consequence

lemma scans_35 : ¬ P260.ScansAt 35 :=
  (retained (s := "[a\n:]") (k := 35) (by decide)).1
lemma scans_42 : ¬ P260.ScansAt 42 :=
  (retained (s := "?\n :") (k := 42) (by decide)).1

/-- Successful replay certifies every reported reading and the scanner mismatch
    on the same input. It makes no claim about traces the mirror missed. -/
lemma replay_sound (r : Refutation)
    (h : (certified r.input [r.reading]).isSome = true) :
    (traces r.input).isEmpty = false ∧
    (∀ ev ∈ traces r.input, TraceOf r.input ev) ∧
    ¬ P260.ScansAt r.code ∧ ¬ P265.IffAt r.input ∧ ¬ IffGap r.input :=
  ⟨(sound h).1, (sound h).2, r.consequence⟩

def replay (r : Refutation) : Bool :=
  let pool := [r.reading]
  let ev := r.reading.val
  (certified r.input pool).isSome &&
  (traces r.input == [ev]) &&
  (checkBatch r.input pool []).isNone &&
  (checkBatch r.input [] [ev]).isNone &&
  (checkBatch r.input pool [[.useAlias "unbound"]]).isNone &&
  (checkBatch r.input pool [ev, .useAlias "unbound" :: ev]).isNone

#guard (traces "- |\n\t").isEmpty
#guard P794.scanIdx "- |\n\t" == some 0
/-- The search lost the three old readings. This is a regression check only. -/
def retired : List String := ["|\n a\n\t", ">\n #\n-", "|\n \nx"]
#guard retired.all fun s => (traces s).isEmpty
#guard retired.map P794.scanIdx == [some 0, some 36, some 40]
#guard remaining.length == 2 && remaining.all replay
end Tests.TraceEnum.Replay
