import GrammarDocumentEntry
import GrammarOwnedFlowUntil
import GrammarOwnedColonUntil
import GrammarOwnedQuestionUntil

open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRoleTape (Role Read Action Need)
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarOwnedColonTape (Tape)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarDocumentEndCut

lemma plain_one_strict {c : YamlContext} {q r : SurfPos}
    (h : SNsPlainOneLine c q r) : r.chars.length < q.chars.length := by
  cases h with
  | mk _ a hf hs =>
    have hle := (gstar_suffix (fun _ _ h => snbNsPlainInLineEntry_suffix h) hs).length_le
    cases hf <;> simp_all <;> omega

lemma plain_multi_strict {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SNsPlainMultiLine n c q r) : r.chars.length < q.chars.length := by
  cases h with
  | mk _ _ ho hs =>
    have hlt := plain_one_strict ho
    have hle := (gstar_suffix (fun _ _ h => ssNsPlainNextLine_suffix h) hs).length_le
    omega

lemma plain_strict_any {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SNsPlain n c q r) : r.chars.length < q.chars.length := by
  cases c <;> first | exact plain_multi_strict h | exact plain_one_strict h

/-- At a real in-flow source fragment there is a strict source advance.
Outside-only zero-width pieces cannot be selected inside flow. -/
lemma read_flow_progress {q r : SurfPos} {u : Role} {act : Action}
    (h : Read true q r act) (hn : Need true u act) (hs : act ≠ .trivia) :
    r.chars.length < q.chars.length := by
  cases h with
  | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact (hs rfl).elim
  | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ | dash _ =>
    simp [Need] at hn
  | plain h _ _ => exact plain_strict_any h
  | quotedSingle h _ _ =>
    cases h with
    | mk _ _ _ ho ht hc =>
      have h₁ := (snbSingleText_suffix ht).length_le
      have h₂ := (glit_suffix hc).length_le
      cases ho <;> simp_all <;> omega
  | quotedDouble h _ =>
    cases h with
    | mk _ _ _ ho ht hc =>
      have h₁ := (snbDoubleText_suffix ht).length_le
      have h₂ := (glit_suffix hc).length_le
      cases ho <;> simp_all <;> omega
  | tag h _ =>
    cases h with
    | verbatim _ _ _ _ _ hl hp hr _ =>
      have h₁ := (glit_suffix hl).length_le
      have h₂ := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
      have h₃ := (glit_suffix hr).length_le
      simp_all; omega
    | secondary _ _ _ hg _ _ =>
      have h₁ := (gstar_suffix (fun _ _ h => gchar_suffix h) hg).length_le
      simp_all; omega
    | named _ _ _ _ _ hp hl hg _ _ =>
      have h₁ := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
      have h₂ := (glit_suffix hl).length_le
      have h₃ := (gstar_suffix (fun _ _ h => gchar_suffix h) hg).length_le
      simp_all; omega
    | nonSpecific => simp
    | primary _ _ _ hg _ _ =>
      have h₁ := (gplus_suffix (fun _ _ h => gchar_suffix h) hg).length_le
      simp_all; omega
  | anchor h =>
    cases h with
    | mk _ _ _ hp _ =>
      have h₁ := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
      simp_all; omega
  | alias h _ =>
    cases h with
    | mk _ _ _ hp _ =>
      have h₁ := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
      simp_all; omega
  | question h _ | colon h _ | gluedColon h | comma h => cases h; simp

lemma significant_flow_progress {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Significant q r a b u v ps rs) (ha : a ≠ []) :
    r.chars.length < q.chars.length := by
  cases h with
  | neutral h hn _ hs _ =>
    have hm : (!a.isEmpty)=true := by cases a <;> simp_all
    rw [hm] at h hn
    exact read_flow_progress h hn hs
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h; simp

/-- A real source document cannot be exhausted while the source flow stack
is nonempty. This excludes an end-of-document as the next significant
indicator without assuming the desired native success. -/
theorem body_not_exhausted {q e : SurfPos} {a ps : List Bool} {u v : Role}
    {ls ex : List Origin} (h : Tape q e a [] u v ps [false] ls ex 0 true)
    (ha : a≠[]) : skipSep q ≠ skipSep e := by
  intro he
  rcases L4YAML.Tests.Guards.GrammarOwnedColonCut.next h with ⟨hz,_,_,_,_,_⟩ |
    ⟨r,k,x,y,rs,nextLive,nextEx,hrel,hn,hfrag,hrest,hdelta,hex,hquiet,hnotes,henotes,hown⟩
  · exact ha hz
  · have hlt := significant_flow_progress hfrag ha
    have hle := (tape_suffix hrest).length_le
    have hskip := (skip_suffix false e.chars e.col).length_le
    change (skipSep e).chars.length ≤ e.chars.length at hskip
    rw [he] at hlt
    omega

lemma owned_until_not_exhausted {i : String} {s : ScannerState} {e : SurfPos}
    (path : ScanPrefix i s) (h : OwnedUntil i s e) (hf : s.inFlow=true) :
    skipSep (surf i s) ≠ skipSep e := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,hq,_,ht,_,_,_,_,_⟩ := h
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hne : s.flowStack.toList.reverse ≠ [] := by
    intro hz
    have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [hz,hf] at hfa
  rw [←hq]
  exact body_not_exhausted ht hne

/-- Given the current original document tape, native EOF cannot leave a
flow collection open. The source endpoint can be before the stream's end;
no special case assumes that its suffix is empty. -/
theorem document_eof_closed {i : String} {s : ScannerState} {e : SurfPos}
    (path : ScanPrefix i s) (h : scanNextToken s=.ok none) (ht : OwnedUntil i s e) :
    s.flowLevel=0 := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,hq,_,hte,_,_,_,_,_⟩ := ht
  have hx := L4YAML.Tests.Guards.RefusalEndReceipt.exhausted_of_scan_none path h
  unfold L4YAML.Tests.Guards.RefusalFlowEnd.Exhausted at hx
  rw [←hq] at hx
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  rcases L4YAML.Tests.Guards.GrammarOwnedColonCut.next hte with ⟨hz,_,_,_,_,_⟩ |
    ⟨r,k,x,y,rs,nextLive,nextEx,hrel,hn,hfrag,hrest,hdelta,hex,hquiet,hnotes,henotes,hown⟩
  · exact L4YAML.Tests.Guards.GrammarBracketReplay.agreesSize hz hsync
  · exact (hn hx).elim

/-- The exact original leaf 33 is now reduced to preservation of the local
document ownership tape, rather than a whole-stream cursor guess. -/
theorem leaf33_from_document_cut
    (H : ∀ i s, L4YAML.Tests.Guards.RefusalLocal.Member i → ScanPrefix i s →
       scanNextToken s=.ok none → s.flowLevel≠0 → ∃ e, OwnedUntil i s e) :
    L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 := by
  intro i e hs he hm
  obtain ⟨s,path,h⟩ := L4YAML.Tests.Guards.RefusalLocal.refusal_local hs
  rcases h with h | ⟨h,hend⟩
  · exact L4YAML.Tests.Guards.FlowEofLeaf.step_no_flow_eof path h he
  · by_cases hf : s.flowLevel=0
    · exact L4YAML.Tests.Guards.FlowEofLeaf.end_no_flow_eof hend hf he
    · obtain ⟨e',ht⟩ := H i s hm path h hf
      exact hf (document_eof_closed path h ht)

#print axioms document_eof_closed
#print axioms leaf33_from_document_cut
#print axioms body_not_exhausted
#print axioms owned_until_not_exhausted
end L4YAML.Tests.Guards.GrammarDocumentEndCut
