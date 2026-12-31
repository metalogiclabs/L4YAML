import OwedSeedClosure
import TokenLines
import Tests.Guards.Proofs.OwedStart
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.OwedSeedClosure
open L4YAML.Tests.Guards.OwedStart
open L4YAML.Tests.Guards.PositionalStepFacts
namespace L4YAML.Tests.Guards.OwedRootClosure

def rootTok : PT := ⟨⟨0,0,0⟩,.streamStart,⟨0,0,0⟩⟩

/-- A root cursor before the first character, rather than after a possible BOM.
The prefix of the grammar reads the BOM itself in this case. -/
lemma root_cursor (i : String) (m : ∃ ev, TraceOf i ev) :
    Cursor i ((ScannerState.mk' i).emit .streamStart) := by
  obtain ⟨ev,col,hstream⟩ := m
  obtain ⟨a,b,e₁,e₂,hpre,hdoc,hrest⟩ := stream_split hstream
  refine ⟨⟨[],col⟩, e₁++e₂, ?_,rfl⟩
  have hsurf : surf i ((ScannerState.mk' i).emit .streamStart) = ⟨i.toList,0⟩ := by
    unfold surf surfAt
    cases h : i.toList <;> rfl
  rw [hsurf]
  change TSeq (TSeq (Lift SLDocumentPrefix) (TOpt TLAnyDocument)) (TSeq Here Rest)
    ⟨i.toList,0⟩ _ (e₁++e₂)
  exact .mk _ _ _ _ _ (.mk _ _ _ [] e₁ ⟨hpre,rfl⟩ hdoc)
    (.mk _ _ _ [] e₂ ⟨rfl,rfl⟩ hrest)

lemma startAt_root_cursor (i : String) (m : ∃ ev, TraceOf i ev) (s : ScannerState)
    (hf : s.flowLevel = 0) (hs : s.flowStack = #[]) : Cursor i (startAt i s [rootTok] 0) := by
  have hr : core (startAt i s [rootTok] 0) = core ((ScannerState.mk' i).emit .streamStart) := by
    apply core_eq
    · rfl
    · rfl
    · simp [startAt, cursorOf, ScannerState.mk', ScannerState.emit]
    · rfl
    · exact hf
    · exact hs
  rw [cursor_of_head (head_core rfl), hr, ← cursor_of_head (head_core rfl)]
  exact root_cursor i m

/-- The root case of each content-arm pending-start obligation, even with a BOM. -/
lemma start_behind_root {a : Arm} (hm : a ∈ content) {i : String} {s p s' : ScannerState} {c : Char}
    (m : ∃ ev, TraceOf i ev) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (ha : a.At p c s') (htok : s.tokens.toList = [rootTok])
    (hfl : s.flowLevel = 0) (hfs : s.flowStack = #[]) : Field.start.Holds i s' := by
  intro hpend
  obtain ⟨N,T,ht,hr,hT,hl,hs⟩ := content_step hm hpre ha
  have hR : realToks s = [rootTok] := by simp [realToks, htok, rootTok, isReal]
  have hk : target s' = 1 := by
    rw [target_push hr hT,hR]
    rfl
  have hcut : cutAt s'.tokens.toList (target s') = [rootTok] := by
    rw [ht,htok,hk]
    simp [cutAt,rootTok,isReal]
  have hrw : rewind i s' = some (startAt i s' [rootTok] 0) := by
    have hp' : ¬target s' = (realToks s').length := hpend
    rw [rewind_eq]
    simp [hp',hcut,startOff,rootTok]
  exact ⟨_, hrw, startAt_root_cursor i m s' (hl.trans hfl) (hs.trans hfs)⟩

#print axioms root_cursor
#print axioms start_behind_root

open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.DirectiveRuns

lemma first_root {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    s.tokens[0]? = some rootTok := by
  induction path with
  | seed =>
    unfold scanSeed; split
    · rw [L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens]; rfl
    · rfl
  | step prev h ih =>
    rename_i s q
    obtain ⟨p,n,hP,hD⟩ := step_halves prev h
    have hs0 : 0 < s.tokens.size := by
      by_cases hn : 0 < s.tokens.size
      · exact hn
      · rw [Array.getElem?_eq_none (by omega)] at ih; cases ih
    have hp0 : 0 < p.tokens.size := by have := hP.size_le; omega
    have hq0 : 0 < q.tokens.size := by have := hD.size; omega
    rcases slot hP hD (keysOK_of_prefix prev) (j:=0) hq0 with
      ⟨_,he⟩ | ⟨_,k,hm,t,v,ht,hph,_,he,_⟩ | ⟨hnew,_⟩ | ⟨hnew,_⟩
    · exact he.trans ih
    · have e := Option.some.inj (ht.symm.trans ih)
      rw [e] at hph
      cases hph
    · omega
    · omega

lemma root_no_flow {s : ScannerState} (hO : FlowReplay s) (hr : realToks s = [rootTok]) :
    s.flowLevel = 0 ∧ s.flowStack = #[] := by
  have hplain : ∀ t ∈ vals s, isBracket t = false := by
    intro t ht
    obtain ⟨u,hu,huv⟩ := List.mem_map.mp ht
    by_cases hb : isBracket t = false
    · exact hb
    · have hreal : isReal u = true := by
        subst t
        cases h : u.val <;> simp [h,isReal] <;> simp [h,isBracket] at hb
      have hmem : u ∈ realToks s := List.mem_filter.2 ⟨by simpa using hu,hreal⟩
      rw [hr] at hmem
      have e := List.mem_singleton.mp hmem
      subst u
      subst t
      rfl
  have hfs : s.flowStack.toList = [] := by
    rw [hO.1,flowReplay_eq,replayL,foldl_plain _ _ hplain]
  have he : s.flowStack = #[] := Array.toList_inj.mp hfs
  exact ⟨by rw [hO.2,he]; rfl,he⟩

/-- All content-arm root starts on an actual member prefix. In particular a
reserved directive's placeholders after STREAM-START cannot hide the root. -/
lemma start_behind_root_prefix {a : Arm} (hm : a ∈ content) {i : String} {s p s' : ScannerState} {c : Char}
    (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (ha : a.At p c s') (hR : realToks s = [rootTok]) : Field.start.Holds i s' := by
  intro hpend
  obtain ⟨N,T,ht,hr,hT,hl,hs⟩ := content_step hm hpre ha
  have ⟨hfl,hfs⟩ := root_no_flow (flowReplay_of_prefix path) hR
  have hk : target s' = 1 := by rw [target_push hr hT,hR]; rfl
  have hfirst := first_root path
  have hcons : ∃ tail, s.tokens.toList = rootTok :: tail := by
    rw [←Array.getElem?_toList] at hfirst
    cases he : s.tokens.toList with
    | nil => simp [he] at hfirst
    | cons head tail =>
      rw [he] at hfirst
      exact ⟨tail,by have e : head = rootTok := Option.some.inj hfirst; rw [e]⟩
  obtain ⟨tail,htok⟩ := hcons
  have hcut : cutAt s'.tokens.toList (target s') = [rootTok] := by
    rw [ht,htok,hk]
    simp [cutAt,rootTok,isReal]
  have hrw : rewind i s' = some (startAt i s' [rootTok] 0) := by
    have hp' : ¬target s' = (realToks s').length := hpend
    rw [rewind_eq]
    simp [hp',hcut,startOff,rootTok]
  exact ⟨_,hrw,startAt_root_cursor i m s' (hl.trans hfl) (hs.trans hfs)⟩

#print axioms start_behind_root_prefix
end L4YAML.Tests.Guards.OwedRootClosure
