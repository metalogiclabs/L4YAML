import GrammarOwnerLandingFrame
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.IndentStackMono L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule
open L4YAML.Tests.Guards.GrammarOwnerLandingFrame
open L4YAML.Tests.Guards.GrammarUnwindTrailing L4YAML.Tests.Guards.GrammarHashReady
open L4YAML.Tests.Guards.GrammarMapFrameGuard L4YAML.Tests.Guards.GrammarFrameRetention
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarCollectionLanding
open BareDocumentAtStep

/-- Every first map question, implicit key or empty colon is strictly to
the right of its actual native parent. The original source, rather than
a guessed stack kind, supplies this inequality. -/
theorem first_map_right {i : String} {s p : ScannerState} {A : Warrant} {o : Owner} {q : SurfPos} {c : Char}
    (hb : AtBoundary i s A q) (ha : A o) (hcu : Custody o q)
    (hc : ScannerSurfCorr p q) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    (adOf p).currentIndent<(adOf p).col := by
  have hf := (prepared_floor_at_custody (hb.env o ha) hcu hb.aligned hc hp).1
  have hcol := custody_ge hcu
  rw [adOf_preserves_col,←hc.col_eq]
  unfold NativeFloor at hf
  omega

/-- At a continuation, a retained mapping entry at its exact source
width rules out a sequence frame there, even after native unwind. -/
theorem later_map_landing {s p : ScannerState} {q : SurfPos} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hm : {column := (q.col:Int), isSequence := false} ∈ s.indents) :
    MapLanding (adOf p) ((adOf p).col:Int) := by
  right
  have hle : (q.col:Int)≤(p.col:Int) := by rw [←hc.col_eq]; omega
  have hmem := preprocess_keeps_frame hp hm hle
  refine ⟨{column := (q.col:Int), isSequence := false}, ?_, ?_,rfl⟩
  · unfold adOf; split <;> exact hmem
  · rw [adOf_preserves_col,←hc.col_eq]

theorem map_ready {i : String} {s p : ScannerState} {A : Warrant} {q : SurfPos} {c : Char}
    (hb : AtBoundary i s A q) (hsrc : MapOrigin A q)
    (hc : ScannerSurfCorr p q) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hcarry : ∀ _ : LaterColonOk q, {column := (q.col:Int), isSequence := false} ∈ s.indents) :
    MapLanding (adOf p) ((adOf p).col:Int) := by
  cases hsrc with
  | first ha hcu => exact .inl (first_map_right hb ha hcu hc hp)
  | later _ _ _ _ _ h _ => exact later_map_landing hp hc (hcarry h)

/-- First sequence entries can be one column left of the ordinary child
floor, but never left of the actual native parent's top. -/
theorem first_seq_landing {i : String} {s p : ScannerState} {A : Warrant} {o : Owner} {q : SurfPos} {c : Char}
    (hb : AtBoundary i s A q) (ha : A o) (h : OwnerLanding o q) (hcol : o.floor≤q.col+1)
    (hc : ScannerSurfCorr p q) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    (adOf p).currentIndent≤(adOf p).col := by
  have hf := (owner_landing_floor (hb.env o ha) h hb.aligned).1
  have hle : s.currentIndent≤(p.col:Int) := by
    unfold NativeFloor at hf
    rw [←hc.col_eq]
    omega
  rw [adOf_preserves_indent,adOf_preserves_col,preprocess_keeps_owner hp hle]
  exact hle

theorem first_seq_preprocess {i : String} {s : ScannerState} {A : Warrant} {q : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hh : HashReady s)
    (hsrc : SeqOrigin A q) (hstop : SepStop q)
    (hcarry : ∃ e∈s.indents, e.column=(q.col:Int)) :
    TrailingAtStep.Ok false (scanNextToken_preprocess s) := by
  cases hsrc with
  | first ha hs ht hcol _ => exact owner_landing_preprocess_safe path hb hh ha ⟨_,hs,ht⟩ hcol hstop
  | later =>
    apply prep_safe_of_frame (bundle_of_prefix path).mono (bundle_of_prefix path).base
    intro t hs hm
    obtain ⟨sp,hsp⟩ := corr_of_prefix path
    have hland := raw_landing hsp hh hs hm
    have hq : skipSep sp=q := by
      have he := hb.aligned
      rw [surf_of_corr (prefix_input path) hsp] at he
      rw [←he,skipSep_stop hstop]
    rw [hq] at hland
    right; left
    obtain ⟨e,he,hcol⟩ := hcarry
    exact ⟨e,by rw [skipToContent_preserves_indents s t hs]; exact he, by rw [←hland.col_eq]; exact hcol⟩

/-- A matching-width frame is enough to discharge the actual bare
document check, independently of the last-real-token or renewal flags. -/
theorem bare_of_frame {p : ScannerState} {e : IndentEntry}
    (hm : e∈p.indents) (hc : e.column=(p.col:Int)) :
    BareDocumentAtStep.Ok false (scanNextToken_checkBareDocument p) := by
  have ha : p.indents.any (fun e => e.column == (p.col:Int))=true :=
    by
      obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hm
      exact Array.any_eq_true.mpr ⟨j,hj,by simp [hc]⟩
  unfold scanNextToken_checkBareDocument
  simp [ha]
  exact BareDocumentAtStep.ok_ok _

lemma away_from_mapping {s : ScannerState} (h : s.currentIndent<(s.col:Int)) :
    atMappingIndent s=false := by
  unfold atMappingIndent
  split
  · rename_i t ht
    have htop : s.currentIndent=t.column := by simp [ScannerState.currentIndent,ht]
    have hne : (s.col:Int)≠t.column := by omega
    simp [hne]
  · rfl

/-- Exact local dash condition, with no assertion that the scan succeeds.
The remaining proof is exclusively the original source ownership journal. -/
theorem dash_validate {p : ScannerState}
    (h : atMappingIndent p=false ∨ nodeSlotAwaited p.tokens=true ∨
      sameIndentSequenceOpen p.tokens (p.col:Int)=true) :
    BareDocumentAtStep.Ok false (scanBlockEntryValidate p) := by
  unfold scanBlockEntryValidate
  rcases h with h|h|h <;> simp [h] <;> exact BareDocumentAtStep.ok_ok _

theorem dash_scan {p : ScannerState}
    (h : atMappingIndent p=false ∨ nodeSlotAwaited p.tokens=true ∨
      sameIndentSequenceOpen p.tokens (p.col:Int)=true) :
    BareDocumentAtStep.Ok false (scanBlockEntry p) := by
  unfold scanBlockEntry
  bdokw
  exact dash_validate h

/-- Actual in-flow recursion cannot retire an enclosing block frame. -/
theorem flow_keeps_frame {s t : ScannerState} {e : IndentEntry}
    (hf : s.inFlow=true) (hs : scanNextToken s=.ok (some t)) (hm : e∈s.indents) :
    e∈t.indents := by
  rwa [L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow s t hf hs]

#print axioms bare_of_frame
#print axioms dash_scan
#print axioms flow_keeps_frame
#print axioms first_map_right
#print axioms map_ready
#print axioms first_seq_landing
#print axioms first_seq_preprocess
end L4YAML.Tests.Guards.GrammarCollectionLanding
